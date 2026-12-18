/-
  Aperanton/KampylePadicIntegrals.lean

  THE INTEGRALS OVER THE `p`-ADIC POINTS BEHIND THE STRATA OF FOUR, OF FIVE AND OF SIX LEGS.

  `KampyleAdelicAmplitudes` takes the sums over the trees as the definitions of the amplitudes at a
  finite place. This module puts the integrals behind the first three of them: for real
  `a, b, c > 0` with `a + b + c = 1`,

      ∫ ‖x‖ ^ (a - 1) * ‖1 - x‖ ^ (b - 1) dν(x) = amp4Finite p a b c,

  for five exponents whose ten channel exponents are positive,

      ∫ ∫ ‖x‖ ^ e₁₂ ‖y‖ ^ e₁₃ ‖1 - x‖ ^ e₂₄ ‖1 - y‖ ^ e₃₄ ‖x - y‖ ^ e₂₃ dν(y) dν(x) = amp5Finite p X,

  and for nine exponents whose 25 channel exponents are positive,

      ∫ ∫ ∫ ‖x‖ ^ e₁₂ ‖y‖ ^ e₁₃ ‖z‖ ^ e₁₄ ‖1 - x‖ ^ e₂₅ ‖1 - y‖ ^ e₃₅ ‖1 - z‖ ^ e₄₅
              ‖x - y‖ ^ e₂₃ ‖x - z‖ ^ e₂₄ ‖y - z‖ ^ e₃₄ dν(z) dν(y) dν(x) = amp6Finite p X,

  where `ν` is the Haar measure of the additive group `ℚ_p` with `ν(ℤ_p) = 1`.

  Serves: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Addendum III, row G6-e (staked at
  `f4308f21a4`, before this module existed), Addendum IV, row G6-f (staked at `526644ee0c`, before
  Parts 5 to 7 existed), Addendum V, row G6-g (staked at `166aba5fda`, before Parts 8 to 13
  existed), and Addendum VI, row G6-h (staked at `bb2ac75127`, before Part 14 existed).

  What it holds.
    1. G6-e1 (`haar_ball`, `haar_sphere`): `ν {x : ‖x - t‖ ≤ p ^ k} = p ^ k` for every centre `t`
       and every integer `k`, and `ν {x : ‖x - t‖ = p ^ k} = p ^ k - p ^ (k - 1)`. Nothing about the
       measure is assumed: it is `Measure.addHaarMeasure` of the closed unit ball, and the measure of
       a ball is derived from the invariance under translation and the `p` classes modulo `p`.
    2. G6-e2 (`lintegral_fourLeg`): the integral of four legs in `[0, ∞]`, the integrand `∞` at
       its poles.
    3. G6-e3 (`integrable_fourLeg`, `integral_fourLeg`, `integral_fourLeg_eq_gamma_prod`): the
       function is integrable, its Bochner integral is `amp4Finite p a b c`, and that is the product
       of the three local gamma factors.
    4. G6-f1 (`lintegral_threeCentres`, `lintegral_threeCentres_equilateral`): the integral over
       `ℚ_p` of three powers of the distances to three centres, seven pieces for an isosceles
       triple and five for an equilateral one. No condition on the exponents. With them the two
       centres (`lintegral_twoCentres_ball`, `lintegral_twoCentres_compl_ball`): the integral of
       two powers over a ball about the first centre and over the complement of one.
    5. G6-f2 (`lintegral_cluster_inner`, `lintegral_cluster_outer`): THE CLUSTER OF THREE POINTS.
       For `α + 1, β + 1, γ + 1 > 0` and `X = α + β + γ + 2 > 0` the iterated integral over
       `‖x - t‖ < 1`, `‖y - t‖ < 1` of `‖x - t‖ ^ α ‖y - t‖ ^ β ‖y - x‖ ^ γ` is
       `innerVal (X - 1) * ((1 - 2 / p) + innerVal α + innerVal β + innerVal γ)`, the vertex of
       degree four and the three vertices of degree three under the channel `X`; the same outside
       the closed unit ball with the channel exponents of the leg at infinity.
    6. G6-f3 (`lintegral_fiveLeg`, `lintegral_fiveLeg_half`): for five exponents whose ten channel
       exponents `kin5` are positive, the iterated integral over `ℚ_p` twice of
       `‖x‖ ^ e₁₂ ‖y‖ ^ e₁₃ ‖1 - x‖ ^ e₂₄ ‖1 - y‖ ^ e₃₄ ‖x - y‖ ^ e₂₃` is `amp5Finite p (kin5 …)`,
       the sum over the 26 strata; the domain is not empty.
    7. G6-g1 (`map_zpow_mul_haarQp`, `lintegral_zpow_mul`, `lintegral_dil`): THE SCALING. The image
       of `ν` under `x ↦ p ^ n * x` is `p ^ n` times `ν`, for every integer `n`; under the integral,
       and about any centre.
    8. G6-g2 (`box3_shells_inner`, `box3_shells_outer`, `box3_inner_cluster`,
       `box3_outer_cluster`): THE CLUSTER OF FOUR POINTS. A measurable function of three variables
       of degree `E` under the dilations about `t`: its iterated integral over the open unit ball
       three times is `1 / (p ^ (E + 3) - 1)` times its integral over the shell where the largest
       of the three distances to `t` is one (`E + 3 > 0`); over the complement of the closed unit
       ball three times it is `1 / (p ^ (-(E + 3)) - 1)` times its integral over the shell where
       the least is one (`E + 3 < 0`). For three powers of the distances to `t` and three of the
       distances between the variables the two values are `J3E` and `K3E`: the vertex of degree
       five, the six of degree four over three, the three pairs of vertices, the four triples.
    9. G6-g3 (`lintegral_sixLeg`, `lintegral_sixLeg_symm`, `lintegral_sixLeg_edge`): for nine
       exponents whose 25 channel exponents `kin6` are positive, the iterated integral over `ℚ_p`
       three times of the integrand of six legs is `amp6Finite p (kin6 …)`, the sum over the 236
       strata; the domain is not empty (every exponent `-2/5`); and the same for every symmetric
       matrix of edge exponents with zero diagonal and the six Möbius conditions, at
       `chan6OfEdge e`. On the way: `lintegral_sixLeg_boxes` (the 64 boxes) and `a6E_eq_amp6` (the
       64 boxes are the 236 strata).
   10. G6-g4 (`theorem_G_integral`, `theoremG_domain_witness`, `theoremG_domain_delta_neg`,
       `theoremF_not_in_domain`): THEOREM G AS AN INTEGRAL. On the family `G`, wherever its 25
       channel exponents are positive, the triple integral is the product of the nine local gamma
       factors of `theorem_G_finite`; the set is not empty; on it `δ < 0`, so the zero family `F`
       (`δ = 0`) is outside it.
   11. G6-h (`integrable_fiveLeg`, `integral_fiveLeg`, `integrable_sixLeg`, `integral_sixLeg`,
       `integral_theorem_G`): on their domains the real integrands of five and of six legs are
       integrable on `ℚ_p × ℚ_p` and on `ℚ_p × ℚ_p × ℚ_p` for the product of the Haar measures,
       their Bochner integrals are `amp5Finite p (kin5 …)` and `amp6Finite p (kin6 …)`, numbers
       that are not negative (`amp5Finite_nonneg`, `amp6Finite_nonneg`), and on the family `G` the
       Bochner integral is the product of the nine gamma factors.

  The proof of four legs. `ℚ_p` is cut into `‖x‖ > 1`, `‖x‖ < 1`, `‖x - 1‖ < 1` and the rest. On
  each of the first three the integrand is a power of one norm, constant on every sphere, and the
  sum over the spheres is a geometric series of ratio `p ^ (-c)`, `p ^ (-a)`, `p ^ (-b)`. On the rest
  the integrand is `1` on a set of measure `1 - 2 / p`. The four pieces are the four strata.

  The proof of five legs. The outer variable `x` lies near `0`, near `1`, outside `ℤ_p`, or in the
  rest (`region`). For `x` near a centre `t` the inner variable `y` lies in the unit ball about `t`,
  where the integrand is two powers of the distances to `t` and `x` (the cluster), or off it, where
  the integrand does not see `x` (`lintegral_inner_cluster`); outside `ℤ_p` the two cases exchange
  (`lintegral_outer_cluster`); in the rest the three points `0, 1, x` are equilateral
  (`lintegral_triPow_rest`). In a cluster the integral over `y` is a function of the sphere of `x`,
  and the finite sum of the spheres between the two points, under the sum over the spheres of `x`,
  is the Cauchy product of two geometric series (`hasSum_triangle`), of the ratios of the channel
  of two points and of the channel of three. No inversion `x ↦ 1 / x` is used. The integrands are
  constants on measurable sets; the one measurability used is that of a power of a distance.

  The proof of six legs. The three variables at once. Each lies outside the closed unit ball, in
  the class of `0`, in the class of `1`, or in one of the other `p - 2` classes: `4³ = 64` boxes,
  by three expansions in two classes (`box3_union_cube`). On a box the integrand is a product over
  the classes (`box3_factor_left`, `box3_factor_mid`, `box3_factor_right`): a variable outside is
  at its own norm from every point inside, and variables of two classes are at distance one. What
  is left in one class is a cluster of two points (a power, Part 2), of three (G6-f2), of four
  (G6-g2), or free variables in whole classes (`ClassSet`, `box2_classSet`, `box3_classSet`). The
  cluster of four points is not summed sphere by sphere. On the product space the cube about
  `(t, t, t)` is the disjoint union of the shells between consecutive cubes, up to the centre
  (`box3_antitone_tsum`: countable additivity, and Tonelli on the three boxes of each shell); the
  dilation by `p` carries each shell to the next with the factor `p ^ (-(E + 3))` (`box3_dil`), and
  the series is geometric. The equation `I = p ^ (-(E + 3)) I + M` is not used: in `[0, ∞]` it has
  the second solution `∞`. The 64 products are `p⁻³` times the sum over the 236 strata, an identity
  of polynomials in `p⁻¹` and the 25 weights (`a6E_eq_amp6`), read through `ℝ≥0`: every value is a
  sum of products of `ENNReal.ofReal` of numbers that are not negative, the measures `1 - 3 / p`
  and `1 - 4 / p` entering only under `1 - 2 / p`. No inversion `x ↦ 1 / x` is used.

  Its strength. The statements of the integrals are the classical ones of the `p`-adic string at
  four, five and six points (Freund and Olson 1987; Brekke, Freund, Olson and Witten 1988), and the
  sum over the strata is Denef's formula, `W = 0`. The earning: the kernel holds them on Mathlib's
  own Haar measure, with no measure of `ℚ_p` in Mathlib to lean on; and Theorem G, the product of
  nine gamma factors on a family of five parameters, is this library's own identity of the 236
  trees, here an identity of the integral.

  The Bochner integrals. The real integrand and the integrand in `[0, ∞]` differ where two of the
  points meet, on hyperplanes that are null for the product measure (a point has measure zero;
  Tonelli for the diagonals); Tonelli turns the integral over the product into the iterated one,
  whose value is finite; and the value is not negative, for six legs because `exists_nnreal_amp6`
  exhibits it as a number of `ℝ≥0`, for five legs from the coefficients of its strata.

  What it does not hold: the integral of seven legs (four variables, the 2,752 strata).
-/
import Aperanton.KampyleAdelicAmplitudes
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Aperanton.KampylePadicIntegrals

open Aperanton.KampyleAdelicAmplitudes

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

/-! ## Part 1. The Haar measure of `ℚ_p` and the measure of a ball -/

/-- The Borel sets of `ℚ_p`. Mathlib gives `ℚ_p` no measurable structure; this one is scoped to
this namespace. -/
scoped instance padicMeasurableSpace : MeasurableSpace ℚ_[p] := borel _

/-- The measurable structure of `ℚ_p` is the Borel one. -/
scoped instance padicBorelSpace : BorelSpace ℚ_[p] := ⟨rfl⟩

/-- The closed unit ball `ℤ_p` of `ℚ_p`, a compact set with nonempty interior. -/
def unitBall : TopologicalSpace.PositiveCompacts ℚ_[p] where
  carrier := Metric.closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  interior_nonempty' := ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball_self one_pos)⟩

/-- The Haar measure of the additive group `ℚ_p` with measure one on `ℤ_p`. -/
def haarQp : Measure ℚ_[p] := Measure.addHaarMeasure (unitBall p)

instance : (haarQp p).IsAddHaarMeasure := by unfold haarQp; infer_instance

/-- The ball of centre `t` and radius `p ^ k`. -/
def ball (t : ℚ_[p]) (k : ℤ) : Set ℚ_[p] := {x | ‖x - t‖ ≤ (p : ℝ) ^ k}

/-- The sphere of centre `t` and radius `p ^ k`. -/
def sphere (t : ℚ_[p]) (k : ℤ) : Set ℚ_[p] := {x | ‖x - t‖ = (p : ℝ) ^ k}

lemma one_lt_p : (1 : ℝ) < p := mod_cast hp.1.one_lt

lemma p_pos : (0 : ℝ) < p := mod_cast hp.1.pos

lemma measurableSet_ball (t : ℚ_[p]) (k : ℤ) : MeasurableSet (ball p t k) :=
  (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

lemma measurableSet_sphere (t : ℚ_[p]) (k : ℤ) : MeasurableSet (sphere p t k) :=
  (isClosed_eq (continuous_norm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

lemma ball_eq_preimage (t : ℚ_[p]) (k : ℤ) : ball p t k = (fun x ↦ -t + x) ⁻¹' ball p 0 k := by
  ext x
  simp [ball, neg_add_eq_sub]

lemma sphere_eq_preimage (t : ℚ_[p]) (k : ℤ) :
    sphere p t k = (fun x ↦ -t + x) ⁻¹' sphere p 0 k := by
  ext x
  simp [sphere, neg_add_eq_sub]

/-- The measure of a ball does not depend on its centre. -/
lemma haar_ball_centre (t : ℚ_[p]) (k : ℤ) : haarQp p (ball p t k) = haarQp p (ball p 0 k) := by
  rw [ball_eq_preimage, measure_preimage_add]

/-- The measure of a sphere does not depend on its centre. -/
lemma haar_sphere_centre (t : ℚ_[p]) (k : ℤ) :
    haarQp p (sphere p t k) = haarQp p (sphere p 0 k) := by
  rw [sphere_eq_preimage, measure_preimage_add]

/-- The unit ball has measure one. -/
lemma haar_ball_zero : haarQp p (ball p 0 0) = 1 := by
  have h : ball p 0 0 = Metric.closedBall (0 : ℚ_[p]) 1 := by
    ext x
    simp [ball]
  rw [h]
  exact Measure.addHaarMeasure_self (K₀ := unitBall p)

/-- The norm of a natural number below `p` and not zero is one. -/
lemma norm_sub_natCast_of_ne {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    ‖((i : ℚ_[p]) - (j : ℚ_[p]))‖ = 1 := by
  have h1 : ((i : ℚ_[p]) - (j : ℚ_[p])) = (((i : ℤ) - (j : ℤ) : ℤ) : ℚ_[p]) := by push_cast; ring
  rw [h1]
  refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun hlt ↦ ?_)
  rw [Padic.norm_intCast_lt_one_iff] at hlt
  have habs : ((i : ℤ) - j).natAbs < p := by omega
  have hne : ((i : ℤ) - j) ≠ 0 := by omega
  have := Int.natAbs_dvd_natAbs.mpr hlt
  simp only [Int.natAbs_natCast] at this
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this) (not_le.mpr habs)

/-- The centre of the `j`-th class of the ball of radius `p ^ (k + 1)`. -/
def classCentre (k : ℤ) (j : ℕ) : ℚ_[p] := (j : ℚ_[p]) * (p : ℚ_[p]) ^ (-(k + 1))

lemma norm_zpow_p (n : ℤ) : ‖(p : ℚ_[p]) ^ n‖ = (p : ℝ) ^ (-n) := Padic.norm_p_zpow n

/-- A ball of radius `p ^ (k + 1)` is the union of the `p` balls of radius `p ^ k` about the class
centres. -/
lemma ball_succ_eq_iUnion (k : ℤ) :
    ball p 0 (k + 1) = ⋃ j ∈ Finset.range p, ball p (classCentre p k j) k := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  have hpr : (0 : ℝ) < p := p_pos p
  ext x
  simp only [ball, sub_zero, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hx
    -- scale into the unit ball
    set y : ℚ_[p] := x * (p : ℚ_[p]) ^ (k + 1) with hy
    have hynorm : ‖y‖ ≤ 1 := by
      rw [hy, norm_mul, norm_zpow_p]
      calc ‖x‖ * (p : ℝ) ^ (-(k + 1)) ≤ (p : ℝ) ^ (k + 1) * (p : ℝ) ^ (-(k + 1)) :=
            mul_le_mul_of_nonneg_right hx (zpow_nonneg hpr.le _)
        _ = 1 := by rw [← zpow_add₀ hpr.ne']; simp
    let z : ℤ_[p] := ⟨y, hynorm⟩
    obtain ⟨n, ⟨hn, hmem⟩, -⟩ := PadicInt.existsUnique_mem_range z
    refine ⟨n, hn, ?_⟩
    have hlt : ‖y - (n : ℚ_[p])‖ < 1 := by
      have h1 : ‖z - (n : ℤ_[p])‖ < 1 :=
        (PadicInt.mem_nonunits).mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)
      rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h1
      exact h1
    have hle : ‖y - (n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
      have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (y - (n : ℚ_[p])) 0).mp (by simpa using hlt)
      simpa using this
    have hx' : x - classCentre p k n = (y - (n : ℚ_[p])) * (p : ℚ_[p]) ^ (-(k + 1)) := by
      rw [classCentre, hy, sub_mul, mul_assoc, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, mul_one]
    rw [hx', norm_mul, norm_zpow_p, neg_neg]
    calc ‖y - (n : ℚ_[p])‖ * (p : ℝ) ^ (k + 1) ≤ (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hle (zpow_nonneg hpr.le _)
      _ = (p : ℝ) ^ k := by rw [← zpow_add₀ hpr.ne']; congr 1; ring
  · rintro ⟨j, -, hj⟩
    have hc : ‖classCentre p k j‖ ≤ (p : ℝ) ^ (k + 1) := by
      rw [classCentre, norm_mul, norm_zpow_p, neg_neg]
      have h1 : ‖(j : ℚ_[p])‖ ≤ 1 := by
        have := Padic.norm_int_le_one (p := p) (j : ℤ)
        simpa using this
      calc ‖(j : ℚ_[p])‖ * (p : ℝ) ^ (k + 1) ≤ 1 * (p : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (zpow_nonneg hpr.le _)
        _ = (p : ℝ) ^ (k + 1) := one_mul _
    have hk : (p : ℝ) ^ k ≤ (p : ℝ) ^ (k + 1) :=
      zpow_le_zpow_right₀ (one_lt_p p).le (by omega)
    calc ‖x‖ = ‖(x - classCentre p k j) + classCentre p k j‖ := by rw [sub_add_cancel]
      _ ≤ max ‖x - classCentre p k j‖ ‖classCentre p k j‖ := Padic.nonarchimedean _ _
      _ ≤ (p : ℝ) ^ (k + 1) := max_le (hj.trans hk) hc

/-- The balls about two different class centres are disjoint. -/
lemma ball_classCentre_disjoint (k : ℤ) {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    Disjoint (ball p (classCentre p k i) k) (ball p (classCentre p k j) k) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [ball, mem_ofPred_eq] at hxi hxj
  have hd : ‖classCentre p k i - classCentre p k j‖ = (p : ℝ) ^ (k + 1) := by
    rw [classCentre, classCentre, ← sub_mul, norm_mul, norm_zpow_p, neg_neg,
      norm_sub_natCast_of_ne p hi hj hij, one_mul]
  have hle : ‖classCentre p k i - classCentre p k j‖ ≤ (p : ℝ) ^ k := by
    have h1 : classCentre p k i - classCentre p k j
        = (x - classCentre p k j) + -(x - classCentre p k i) := by ring
    rw [h1]
    calc ‖(x - classCentre p k j) + -(x - classCentre p k i)‖
        ≤ max ‖x - classCentre p k j‖ ‖-(x - classCentre p k i)‖ := Padic.nonarchimedean _ _
      _ ≤ (p : ℝ) ^ k := by rw [norm_neg]; exact max_le hxj hxi
  rw [hd] at hle
  have hlt : (p : ℝ) ^ k < (p : ℝ) ^ (k + 1) := zpow_lt_zpow_right₀ (one_lt_p p) (by omega)
  exact absurd hle (not_le.mpr hlt)

/-- The measure of the ball of radius `p ^ (k + 1)` is `p` times that of radius `p ^ k`. -/
lemma haar_ball_succ (k : ℤ) :
    haarQp p (ball p 0 (k + 1)) = (p : ℝ≥0∞) * haarQp p (ball p 0 k) := by
  rw [ball_succ_eq_iUnion, measure_biUnion_finset]
  · simp only [haar_ball_centre p (classCentre p k _) k, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  · intro i hi j hj hij
    exact ball_classCentre_disjoint p k (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro j _
    exact measurableSet_ball p _ k

/-- **G6-e1.** The ball of radius `p ^ k` about `0` has measure `p ^ k`. -/
lemma haar_ball_origin (k : ℤ) : haarQp p (ball p 0 k) = ENNReal.ofReal ((p : ℝ) ^ k) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hpe : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by simp
  have step : ∀ k : ℤ, ENNReal.ofReal ((p : ℝ) ^ (k + 1))
      = (p : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) ^ k) := by
    intro k
    rw [hpe, ← ENNReal.ofReal_mul hpr.le, zpow_add_one₀ hpr.ne', mul_comm]
  induction k using Int.induction_on with
  | zero => simpa using haar_ball_zero p
  | succ n ih => rw [haar_ball_succ, ih, step]
  | pred n ih =>
    have h1 := haar_ball_succ p (-(n : ℤ) - 1)
    have hs := step (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h1 hs
    rw [ih] at h1
    have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    exact (ENNReal.mul_right_inj hp0 (ENNReal.natCast_ne_top p)).mp (h1.symm.trans hs)

/-- **G6-e1.** Every ball of radius `p ^ k` has measure `p ^ k`. -/
theorem haar_ball (t : ℚ_[p]) (k : ℤ) : haarQp p (ball p t k) = ENNReal.ofReal ((p : ℝ) ^ k) := by
  rw [haar_ball_centre, haar_ball_origin]

/-- A sphere is a ball less the ball of the next radius below. -/
lemma sphere_eq_diff (t : ℚ_[p]) (k : ℤ) : sphere p t k = ball p t k \ ball p t (k - 1) := by
  ext x
  simp only [sphere, ball, mem_ofPred_eq, Set.mem_sdiff]
  have h := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x - t) k
  constructor
  · intro hx
    exact ⟨hx.le, fun hle ↦ absurd (h.mpr hle) (by rw [hx]; exact lt_irrefl _)⟩
  · rintro ⟨hle, hn⟩
    exact le_antisymm hle (not_lt.mp fun hlt ↦ hn (h.mp hlt))

/-- **G6-e1.** Every sphere of radius `p ^ k` has measure `p ^ k - p ^ (k - 1)`. -/
theorem haar_sphere (t : ℚ_[p]) (k : ℤ) :
    haarQp p (sphere p t k) = ENNReal.ofReal ((p : ℝ) ^ k - (p : ℝ) ^ (k - 1)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hsub : ball p t (k - 1) ⊆ ball p t k := fun x hx ↦
    le_trans hx (zpow_le_zpow_right₀ (one_lt_p p).le (by omega))
  rw [sphere_eq_diff, measure_sdiff hsub (measurableSet_ball p t _).nullMeasurableSet
    (by rw [haar_ball]; exact ENNReal.ofReal_ne_top), haar_ball, haar_ball,
    ENNReal.ofReal_sub _ (zpow_nonneg hpr.le _)]

/-! ## Part 2. A power of the distance to a point, inside and outside the unit ball -/

/-- A point has measure zero: it lies in balls of every radius. -/
lemma haar_singleton (t : ℚ_[p]) : haarQp p {t} = 0 := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hle : ∀ n : ℕ, haarQp p {t} ≤ ENNReal.ofReal (((p : ℝ)⁻¹) ^ n) := by
    intro n
    have hsub : ({t} : Set ℚ_[p]) ⊆ ball p t (-(n : ℤ)) := by
      intro x hx
      rw [mem_singleton_iff] at hx
      simp only [ball, mem_ofPred_eq, hx, sub_self, norm_zero]
      exact zpow_nonneg hpr.le _
    calc haarQp p {t} ≤ haarQp p (ball p t (-(n : ℤ))) := measure_mono hsub
      _ = ENNReal.ofReal (((p : ℝ)⁻¹) ^ n) := by
        rw [haar_ball, zpow_neg, zpow_natCast, inv_pow]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((p : ℝ)⁻¹) ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpr.le) (inv_lt_one_of_one_lt₀ (one_lt_p p))
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  exact le_antisymm (ge_of_tendsto' hlim hle) zero_le

/-- The term of the sphere of radius `p ^ k` in the integral of the `s`-th power of the distance
to its centre. -/
def shellTerm (s : ℝ) (k : ℤ) : ℝ := ((p : ℝ) ^ k) ^ s * ((p : ℝ) ^ k - (p : ℝ) ^ (k - 1))

lemma shellTerm_eq (s : ℝ) (k : ℤ) :
    shellTerm p s k = (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ ((k : ℝ) * (s + 1)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  unfold shellTerm
  rw [zpow_sub_one₀ hpr.ne', ← Real.rpow_intCast, ← Real.rpow_mul hpr.le, mul_add, mul_one,
    Real.rpow_add hpr]
  ring

lemma shellTerm_nonneg (s : ℝ) (k : ℤ) : 0 ≤ shellTerm p s k := by
  have hpr : (0 : ℝ) < p := p_pos p
  rw [shellTerm_eq]
  have h1 : (p : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (one_lt_p p)).le
  exact mul_nonneg (by linarith) (Real.rpow_nonneg hpr.le _)

/-- The integral of the `s`-th power of the distance to `t` over the sphere of radius `p ^ k`. -/
lemma lintegral_sphere (t : ℚ_[p]) (s : ℝ) (k : ℤ) :
    ∫⁻ x in sphere p t k, ‖x - t‖ₑ ^ s ∂(haarQp p) = ENNReal.ofReal (shellTerm p s k) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hk : (0 : ℝ) < (p : ℝ) ^ k := zpow_pos hpr k
  have hconst : ∀ x ∈ sphere p t k, ‖x - t‖ₑ ^ s = ENNReal.ofReal (((p : ℝ) ^ k) ^ s) := by
    intro x hx
    have hx' : ‖x - t‖ = (p : ℝ) ^ k := hx
    rw [← ofReal_norm, hx', ENNReal.ofReal_rpow_of_pos hk]
  rw [setLIntegral_congr_fun (measurableSet_sphere p t k) hconst, setLIntegral_const, haar_sphere,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le s), shellTerm]

/-- The points at distance less than one from `t`. -/
def innerSet (t : ℚ_[p]) : Set ℚ_[p] := {x | ‖x - t‖ < 1}

/-- The points at distance more than one from `t`. -/
def outerSet (t : ℚ_[p]) : Set ℚ_[p] := {x | 1 < ‖x - t‖}

lemma innerSet_eq_ball (t : ℚ_[p]) : innerSet p t = ball p t (-1) := by
  ext x
  have h := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x - t) 0
  simp only [zpow_zero, zero_sub] at h
  exact h

lemma measurableSet_innerSet (t : ℚ_[p]) : MeasurableSet (innerSet p t) := by
  rw [innerSet_eq_ball]; exact measurableSet_ball p t _

lemma measurableSet_outerSet (t : ℚ_[p]) : MeasurableSet (outerSet p t) :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet

lemma sphere_disjoint (t : ℚ_[p]) {j k : ℤ} (hjk : j ≠ k) :
    Disjoint (sphere p t j) (sphere p t k) := by
  rw [Set.disjoint_left]
  intro x hj hk
  have hj' : ‖x - t‖ = (p : ℝ) ^ j := hj
  have hk' : ‖x - t‖ = (p : ℝ) ^ k := hk
  exact hjk (zpow_right_injective₀ (p_pos p) (one_lt_p p).ne' (hj'.symm.trans hk'))

/-- A ball is its centre and the spheres of radius `p ^ k`, `p ^ (k - 1)`, …. -/
lemma ball_eq_iUnion_sphere (t : ℚ_[p]) (k : ℤ) :
    ball p t k = {t} ∪ ⋃ n : ℕ, sphere p t (k - n) := by
  ext x
  simp only [ball, sphere, mem_ofPred_eq, mem_union, mem_singleton_iff, mem_iUnion]
  constructor
  · intro hx
    by_cases hxt : x = t
    · exact Or.inl hxt
    · right
      have hne : x - t ≠ 0 := sub_ne_zero.mpr hxt
      have hn := Padic.norm_eq_zpow_neg_valuation hne
      rw [hn, zpow_le_zpow_iff_right₀ (one_lt_p p)] at hx
      refine ⟨(k + (x - t).valuation).toNat, ?_⟩
      rw [hn]
      congr 1
      have : ((k + (x - t).valuation).toNat : ℤ) = k + (x - t).valuation :=
        Int.toNat_of_nonneg (by omega)
      omega
  · rintro (rfl | ⟨n, hn⟩)
    · rw [sub_self, norm_zero]
      exact zpow_nonneg (p_pos p).le _
    · rw [hn]
      exact zpow_le_zpow_right₀ (one_lt_p p).le (by omega)

/-- The complement of a ball is the spheres of radius `p ^ (k + 1)`, `p ^ (k + 2)`, …. -/
lemma compl_ball_eq_iUnion_sphere (t : ℚ_[p]) (k : ℤ) :
    (ball p t k)ᶜ = ⋃ n : ℕ, sphere p t (k + 1 + n) := by
  ext x
  simp only [ball, sphere, mem_compl_iff, mem_ofPred_eq, not_le, mem_iUnion]
  constructor
  · intro hx
    have hne : x - t ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      exact absurd hx (not_lt.mpr (zpow_nonneg (p_pos p).le _))
    have hn := Padic.norm_eq_zpow_neg_valuation hne
    rw [hn, zpow_lt_zpow_iff_right₀ (one_lt_p p)] at hx
    refine ⟨(-(x - t).valuation - k - 1).toNat, ?_⟩
    rw [hn]
    congr 1
    have : ((-(x - t).valuation - k - 1).toNat : ℤ) = -(x - t).valuation - k - 1 :=
      Int.toNat_of_nonneg (by omega)
    omega
  · rintro ⟨n, hn⟩
    rw [hn]
    exact zpow_lt_zpow_right₀ (one_lt_p p) (by omega)

/-- An integral over a ball is the sum of the integrals over its spheres. -/
lemma lintegral_ball_eq_tsum (t : ℚ_[p]) (k : ℤ) (H : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x in ball p t k, H x ∂(haarQp p)
      = ∑' n : ℕ, ∫⁻ x in sphere p t (k - n), H x ∂(haarQp p) := by
  have hdisj : Disjoint ({t} : Set ℚ_[p]) (⋃ n : ℕ, sphere p t (k - n)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [mem_singleton_iff] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx'
    have hn' : ‖x - t‖ = (p : ℝ) ^ (k - n) := hn
    rw [hx, sub_self, norm_zero] at hn'
    exact (zpow_pos (p_pos p) _).ne hn'
  have hpair : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ sphere p t (k - n)) := by
    intro m n hmn
    exact sphere_disjoint p t (by omega)
  rw [ball_eq_iUnion_sphere, lintegral_union (MeasurableSet.iUnion fun n ↦ measurableSet_sphere p t _) hdisj,
    setLIntegral_measure_zero _ _ (haar_singleton p t), zero_add,
    lintegral_iUnion (fun n ↦ measurableSet_sphere p t _) hpair]

/-- An integral over the complement of a ball is the sum of the integrals over its spheres. -/
lemma lintegral_compl_ball_eq_tsum (t : ℚ_[p]) (k : ℤ) (H : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x in (ball p t k)ᶜ, H x ∂(haarQp p)
      = ∑' n : ℕ, ∫⁻ x in sphere p t (k + 1 + n), H x ∂(haarQp p) := by
  have hpair : Pairwise (Function.onFun Disjoint fun n : ℕ ↦ sphere p t (k + 1 + n)) := by
    intro m n hmn
    exact sphere_disjoint p t (by omega)
  rw [compl_ball_eq_iUnion_sphere, lintegral_iUnion (fun n ↦ measurableSet_sphere p t _) hpair]

/-- The integral of the `s`-th power of the distance to `t` over a ball about `t`, as the sum over
its spheres. No condition on `s`: both sides are `∞` together. -/
lemma lintegral_ball_pow (t : ℚ_[p]) (s : ℝ) (k : ℤ) :
    ∫⁻ x in ball p t k, ‖x - t‖ₑ ^ s ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (k - n)) := by
  rw [lintegral_ball_eq_tsum]
  simp_rw [lintegral_sphere]

/-- The integral of the `s`-th power of the distance to `t` over the complement of a ball about
`t`, as the sum over its spheres. -/
lemma lintegral_compl_ball_pow (t : ℚ_[p]) (s : ℝ) (k : ℤ) :
    ∫⁻ x in (ball p t k)ᶜ, ‖x - t‖ₑ ^ s ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (k + 1 + n)) := by
  rw [lintegral_compl_ball_eq_tsum]
  simp_rw [lintegral_sphere]

/-- The geometric series of the spheres. -/
lemma tsum_ofReal_geometric {C ρ : ℝ} (hC : 0 ≤ C) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑' n : ℕ, ENNReal.ofReal (C * ρ ^ (n + 1)) = ENNReal.ofReal (C * ρ / (1 - ρ)) := by
  have hsum : HasSum (fun n : ℕ ↦ C * ρ ^ (n + 1)) (C * ρ / (1 - ρ)) := by
    have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (C * ρ)
    have hfun : (fun n : ℕ ↦ C * ρ * ρ ^ n) = fun n : ℕ ↦ C * ρ ^ (n + 1) := by
      funext n; ring
    rw [hfun] at h
    simpa [div_eq_mul_inv] using h
  rw [← hsum.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC (pow_nonneg h0 _)) hsum.summable).symm

/-- The integral of the `s`-th power of the distance over the open unit ball, `s + 1 > 0`. -/
def innerVal (s : ℝ) : ℝ := (1 - (p : ℝ)⁻¹) / ((p : ℝ) ^ (s + 1) - 1)

/-- The integral of the `s`-th power of the distance over the complement of the closed unit ball,
`s + 1 < 0`. -/
def outerVal (s : ℝ) : ℝ := (1 - (p : ℝ)⁻¹) / ((p : ℝ) ^ (-(s + 1)) - 1)

lemma one_sub_inv_nonneg : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
  have := (inv_lt_one_of_one_lt₀ (one_lt_p p)).le
  linarith

lemma innerVal_nonneg {s : ℝ} (hs : 0 < s + 1) : 0 ≤ innerVal p s :=
  div_nonneg (one_sub_inv_nonneg p) (sub_nonneg.mpr (Real.one_lt_rpow (one_lt_p p) hs).le)

lemma outerVal_nonneg {s : ℝ} (hs : s + 1 < 0) : 0 ≤ outerVal p s :=
  div_nonneg (one_sub_inv_nonneg p)
    (sub_nonneg.mpr (Real.one_lt_rpow (one_lt_p p) (by linarith)).le)

/-- The sum over the spheres of a ball: a geometric series of ratio `p ^ (-(s + 1))`. -/
lemma tsum_ball (s : ℝ) (k : ℤ) (hs : 0 < s + 1) :
    ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (k - n))
      = ENNReal.ofReal (((p : ℝ) ^ (k + 1)) ^ (s + 1) * innerVal p s) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hP : 1 < (p : ℝ) ^ (s + 1) := Real.one_lt_rpow (one_lt_p p) hs
  have hterm : ∀ n : ℕ, shellTerm p s (k - n)
      = ((1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (k + 1)) ^ (s + 1)) * (((p : ℝ) ^ (s + 1))⁻¹) ^ (n + 1) := by
    intro n
    rw [shellTerm_eq, ← Real.rpow_neg hpr.le, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le, mul_assoc,
      ← Real.rpow_intCast, ← Real.rpow_mul hpr.le, ← Real.rpow_add hpr]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_ofReal_geometric (mul_nonneg (one_sub_inv_nonneg p)
      (Real.rpow_nonneg (zpow_nonneg hpr.le _) _))
    (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hP)]
  congr 1
  have hP0 : (p : ℝ) ^ (s + 1) ≠ 0 := by linarith
  have hP1 : (p : ℝ) ^ (s + 1) - 1 ≠ 0 := by linarith
  unfold innerVal
  field_simp

/-- The sum over the spheres outside a ball: a geometric series of ratio `p ^ (s + 1)`. -/
lemma tsum_compl_ball (s : ℝ) (k : ℤ) (hs : s + 1 < 0) :
    ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (k + 1 + n))
      = ENNReal.ofReal (((p : ℝ) ^ k) ^ (s + 1) * outerVal p s) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hP : 1 < (p : ℝ) ^ (-(s + 1)) := Real.one_lt_rpow (one_lt_p p) (by linarith)
  have hterm : ∀ n : ℕ, shellTerm p s (k + 1 + n)
      = ((1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (s + 1)) * (((p : ℝ) ^ (-(s + 1)))⁻¹) ^ (n + 1) := by
    intro n
    rw [shellTerm_eq, ← Real.rpow_neg hpr.le, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le, mul_assoc,
      ← Real.rpow_intCast, ← Real.rpow_mul hpr.le, ← Real.rpow_add hpr]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_ofReal_geometric (mul_nonneg (one_sub_inv_nonneg p)
      (Real.rpow_nonneg (zpow_nonneg hpr.le _) _))
    (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hP)]
  congr 1
  have hP0 : (p : ℝ) ^ (-(s + 1)) ≠ 0 := by linarith
  have hP1 : (p : ℝ) ^ (-(s + 1)) - 1 ≠ 0 := by linarith
  unfold outerVal
  field_simp

lemma outerSet_eq_compl_ball (t : ℚ_[p]) : outerSet p t = (ball p t 0)ᶜ := by
  ext x
  simp [outerSet, ball]

/-- The integral over the open unit ball about `t`. -/
lemma lintegral_innerSet (t : ℚ_[p]) (s : ℝ) (hs : 0 < s + 1) :
    ∫⁻ x in innerSet p t, ‖x - t‖ₑ ^ s ∂(haarQp p) = ENNReal.ofReal (innerVal p s) := by
  rw [innerSet_eq_ball, lintegral_ball_pow, tsum_ball p s (-1) hs]
  congr 1
  simp

/-- The integral over the complement of the closed unit ball about `t`. -/
lemma lintegral_outerSet (t : ℚ_[p]) (s : ℝ) (hs : s + 1 < 0) :
    ∫⁻ x in outerSet p t, ‖x - t‖ₑ ^ s ∂(haarQp p) = ENNReal.ofReal (outerVal p s) := by
  rw [outerSet_eq_compl_ball, lintegral_compl_ball_pow, tsum_compl_ball p s 0 hs]
  congr 1
  simp

/-! ## Part 3. The four regions and the integral in `[0, ∞]` -/

/-- The integrand of four legs with values in `[0, ∞]`: it is `∞` at a pole. -/
def fourLeg (a b : ℝ) (x : ℚ_[p]) : ℝ≥0∞ := ‖x‖ₑ ^ (a - 1) * ‖1 - x‖ₑ ^ (b - 1)

/-- The points of norm one at distance one from `1`. -/
def restSet : Set ℚ_[p] := {x | ‖x - 0‖ = 1 ∧ ‖x - 1‖ = 1}

/-- The four regions: outside the unit ball, about `0`, about `1`, and the rest. -/
def region : Fin 4 → Set ℚ_[p]
  | 0 => outerSet p 0
  | 1 => innerSet p 0
  | 2 => innerSet p 1
  | 3 => restSet p

lemma norm_sub_one_of_outer {x : ℚ_[p]} (hx : 1 < ‖x‖) : ‖x - 1‖ = ‖x‖ := by
  have hne : ‖x‖ ≠ ‖(-1 : ℚ_[p])‖ := by rw [norm_neg, norm_one]; exact hx.ne'
  rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_neg, norm_one, max_eq_left hx.le]

lemma norm_sub_one_of_inner {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x - 1‖ = 1 := by
  have hne : ‖x‖ ≠ ‖(-1 : ℚ_[p])‖ := by rw [norm_neg, norm_one]; exact hx.ne
  rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_neg, norm_one, max_eq_right hx.le]

lemma norm_of_inner_one {x : ℚ_[p]} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have hne : ‖x - 1‖ ≠ ‖(1 : ℚ_[p])‖ := by rw [norm_one]; exact hx.ne
  have h := Padic.add_eq_max_of_ne hne
  rw [sub_add_cancel, norm_one, max_eq_right hx.le] at h
  exact h

lemma norm_sub_one_le_of_norm_eq_one {x : ℚ_[p]} (hx : ‖x‖ = 1) : ‖x - 1‖ ≤ 1 := by
  calc ‖x - 1‖ = ‖x + -1‖ := by rw [sub_eq_add_neg]
    _ ≤ max ‖x‖ ‖(-1 : ℚ_[p])‖ := Padic.nonarchimedean _ _
    _ = 1 := by rw [norm_neg, norm_one, hx, max_self]

lemma measurableSet_restSet : MeasurableSet (restSet p) :=
  ((isClosed_eq (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
    (isClosed_eq (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const)).measurableSet

lemma measurableSet_region (i : Fin 4) : MeasurableSet (region p i) := by
  fin_cases i
  · exact measurableSet_outerSet p 0
  · exact measurableSet_innerSet p 0
  · exact measurableSet_innerSet p 1
  · exact measurableSet_restSet p

/-- The four regions cover `ℚ_p`. -/
lemma iUnion_region : ⋃ i, region p i = univ := by
  rw [eq_univ_iff_forall]
  intro x
  rw [mem_iUnion]
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · exact ⟨1, show ‖x - 0‖ < 1 by rwa [sub_zero]⟩
  · by_cases h1 : ‖x - 1‖ < 1
    · exact ⟨2, h1⟩
    · exact ⟨3, by rwa [sub_zero], le_antisymm (norm_sub_one_le_of_norm_eq_one p h) (not_lt.mp h1)⟩
  · exact ⟨0, show 1 < ‖x - 0‖ by rwa [sub_zero]⟩

/-- A point lies in one region only. -/
lemma region_unique {x : ℚ_[p]} {i j : Fin 4} (hi : x ∈ region p i) (hj : x ∈ region p j) :
    i = j := by
  have key : ∀ k : Fin 4, x ∈ region p k →
      (k = 0 ∧ 1 < ‖x‖) ∨ (k = 1 ∧ ‖x‖ < 1) ∨ (k = 2 ∧ ‖x‖ = 1 ∧ ‖x - 1‖ < 1)
        ∨ (k = 3 ∧ ‖x‖ = 1 ∧ ‖x - 1‖ = 1) := by
    intro k hk
    fin_cases k
    · exact Or.inl ⟨rfl, by have h : 1 < ‖x - 0‖ := hk; rwa [sub_zero] at h⟩
    · exact Or.inr (Or.inl ⟨rfl, by have h : ‖x - 0‖ < 1 := hk; rwa [sub_zero] at h⟩)
    · have h : ‖x - 1‖ < 1 := hk
      exact Or.inr (Or.inr (Or.inl ⟨rfl, norm_of_inner_one p h, h⟩))
    · have h : ‖x - 0‖ = 1 ∧ ‖x - 1‖ = 1 := hk
      rw [sub_zero] at h
      exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
  rcases key i hi with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩ <;>
    rcases key j hj with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g, g'⟩ | ⟨rfl, g, g'⟩ <;>
    first | rfl | (exfalso; linarith)

lemma region_pairwise : Pairwise (Function.onFun Disjoint (region p)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  exact hij (region_unique p hi hj)

lemma fourLeg_outer {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ outerSet p 0) :
    fourLeg p a b x = ‖x - 0‖ₑ ^ ((a - 1) + (b - 1)) := by
  have hx' : 1 < ‖x‖ := by have h : 1 < ‖x - 0‖ := hx; rwa [sub_zero] at h
  have h1 : ‖1 - x‖ₑ = ‖x‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev, norm_sub_one_of_outer p hx']
  have hne : ‖x‖ₑ ≠ 0 := by
    rw [enorm_ne_zero]
    rintro rfl
    rw [norm_zero] at hx'
    linarith
  rw [fourLeg, h1, sub_zero, ENNReal.rpow_add _ _ hne enorm_ne_top]

lemma fourLeg_inner_zero {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ innerSet p 0) :
    fourLeg p a b x = ‖x - 0‖ₑ ^ (a - 1) := by
  have hx' : ‖x‖ < 1 := by have h : ‖x - 0‖ < 1 := hx; rwa [sub_zero] at h
  have h1 : ‖1 - x‖ₑ = 1 := by
    rw [← ofReal_norm, norm_sub_rev, norm_sub_one_of_inner p hx', ENNReal.ofReal_one]
  rw [fourLeg, h1, ENNReal.one_rpow, mul_one, sub_zero]

lemma fourLeg_inner_one {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ innerSet p 1) :
    fourLeg p a b x = ‖x - 1‖ₑ ^ (b - 1) := by
  have hx' : ‖x - 1‖ < 1 := hx
  have h1 : ‖x‖ₑ = 1 := by rw [← ofReal_norm, norm_of_inner_one p hx', ENNReal.ofReal_one]
  have h2 : ‖1 - x‖ₑ = ‖x - 1‖ₑ := by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
  rw [fourLeg, h1, h2, ENNReal.one_rpow, one_mul]

lemma fourLeg_rest {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ restSet p) : fourLeg p a b x = 1 := by
  obtain ⟨h0, h1⟩ := hx
  rw [sub_zero] at h0
  have e0 : ‖x‖ₑ = 1 := by rw [← ofReal_norm, h0, ENNReal.ofReal_one]
  have e1 : ‖1 - x‖ₑ = 1 := by rw [← ofReal_norm, norm_sub_rev, h1, ENNReal.ofReal_one]
  rw [fourLeg, e0, e1, ENNReal.one_rpow, ENNReal.one_rpow, mul_one]

/-- The rest has measure `1 - 2 / p`: the unit ball less the classes of `0` and of `1`. -/
lemma haar_restSet : haarQp p (restSet p) = ENNReal.ofReal (1 - 2 * (p : ℝ)⁻¹) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hA : ∀ x : ℚ_[p], ‖x - 0‖ < 1 ↔ ‖x - 0‖ ≤ (p : ℝ) ^ (-1 : ℤ) := fun x ↦ by
    have h := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x - 0) 0
    simpa only [zpow_zero, zero_sub] using h
  have hB : ∀ x : ℚ_[p], ‖x - 1‖ < 1 ↔ ‖x - 1‖ ≤ (p : ℝ) ^ (-1 : ℤ) := fun x ↦ by
    have h := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (x - 1) 0
    simpa only [zpow_zero, zero_sub] using h
  have hset : restSet p = ball p 0 0 \ (ball p 0 (-1) ∪ ball p 1 (-1)) := by
    ext x
    simp only [restSet, ball, mem_ofPred_eq, Set.mem_sdiff, mem_union, zpow_zero, not_or]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.le, fun hle ↦ ((hA x).mpr hle).ne h0, fun hle ↦ ((hB x).mpr hle).ne h1⟩
    · rintro ⟨hle, hn0, hn1⟩
      have h0 : ‖x - 0‖ = 1 := le_antisymm hle (not_lt.mp fun h ↦ hn0 ((hA x).mp h))
      refine ⟨h0, le_antisymm ?_ (not_lt.mp fun h ↦ hn1 ((hB x).mp h))⟩
      rw [sub_zero] at h0
      exact norm_sub_one_le_of_norm_eq_one p h0
  have hdisj : Disjoint (ball p 0 (-1)) (ball p 1 (-1)) := by
    rw [Set.disjoint_left]
    intro x h0 h1
    have h0' : ‖x - 0‖ < 1 := (hA x).mpr h0
    have h1' : ‖x - 1‖ < 1 := (hB x).mpr h1
    rw [sub_zero] at h0'
    rw [norm_sub_one_of_inner p h0'] at h1'
    exact lt_irrefl _ h1'
  have hsub : ball p 0 (-1) ∪ ball p 1 (-1) ⊆ ball p 0 0 := by
    rintro x (hx | hx)
    · have h0' : ‖x - 0‖ < 1 := (hA x).mpr hx
      simp only [ball, mem_ofPred_eq, zpow_zero]
      exact h0'.le
    · have h1' : ‖x - 1‖ < 1 := (hB x).mpr hx
      simp only [ball, mem_ofPred_eq, zpow_zero, sub_zero]
      exact (norm_of_inner_one p h1').le
  have hfin : haarQp p (ball p 0 (-1) ∪ ball p 1 (-1)) ≠ ∞ := by
    rw [measure_union hdisj (measurableSet_ball p 1 _), haar_ball, haar_ball]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hinv : (0 : ℝ) ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_nonneg hpr.le _
  rw [hset, measure_sdiff hsub
      ((measurableSet_ball p 0 _).union (measurableSet_ball p 1 _)).nullMeasurableSet hfin,
    measure_union hdisj (measurableSet_ball p 1 _), haar_ball, haar_ball, haar_ball,
    ← ENNReal.ofReal_add hinv hinv, ← ENNReal.ofReal_sub _ (add_nonneg hinv hinv)]
  congr 1
  rw [zpow_zero, zpow_neg_one]
  ring

/-- **G6-e2. THE FOUR-LEG AMPLITUDE IS THE INTEGRAL OVER `ℚ_p`.** For real `a, b, c > 0` with
`a + b + c = 1`, the integral of `‖x‖ ^ (a - 1) * ‖1 - x‖ ^ (b - 1)` against the Haar measure of
`ℚ_p` with measure one on `ℤ_p` is the sum over the four strata `amp4Finite p a b c`. -/
theorem lintegral_fourLeg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) :
    ∫⁻ x, fourLeg p a b x ∂(haarQp p) = ENNReal.ofReal (amp4Finite p a b c) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have h1p : (1 : ℝ) < p := one_lt_p p
  have hC : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    have := (inv_lt_one_of_one_lt₀ h1p).le
    linarith
  have hA : 0 < (p : ℝ) ^ a - 1 := sub_pos.mpr (Real.one_lt_rpow h1p ha)
  have hB : 0 < (p : ℝ) ^ b - 1 := sub_pos.mpr (Real.one_lt_rpow h1p hb)
  have hCc : 0 < (p : ℝ) ^ c - 1 := sub_pos.mpr (Real.one_lt_rpow h1p hc)
  have e0 : ∫⁻ x in region p 0, fourLeg p a b x ∂(haarQp p)
      = ENNReal.ofReal ((1 - (p : ℝ)⁻¹) / ((p : ℝ) ^ c - 1)) := by
    have hexp : -((a - 1) + (b - 1) + 1) = c := by linarith
    rw [show region p 0 = outerSet p 0 from rfl,
      setLIntegral_congr_fun (measurableSet_outerSet p 0) (fun x hx ↦ fourLeg_outer p hx),
      lintegral_outerSet p 0 _ (by linarith), outerVal, hexp]
  have e1 : ∫⁻ x in region p 1, fourLeg p a b x ∂(haarQp p)
      = ENNReal.ofReal ((1 - (p : ℝ)⁻¹) / ((p : ℝ) ^ a - 1)) := by
    rw [show region p 1 = innerSet p 0 from rfl,
      setLIntegral_congr_fun (measurableSet_innerSet p 0) (fun x hx ↦ fourLeg_inner_zero p hx),
      lintegral_innerSet p 0 _ (by linarith), innerVal, sub_add_cancel]
  have e2 : ∫⁻ x in region p 2, fourLeg p a b x ∂(haarQp p)
      = ENNReal.ofReal ((1 - (p : ℝ)⁻¹) / ((p : ℝ) ^ b - 1)) := by
    rw [show region p 2 = innerSet p 1 from rfl,
      setLIntegral_congr_fun (measurableSet_innerSet p 1) (fun x hx ↦ fourLeg_inner_one p hx),
      lintegral_innerSet p 1 _ (by linarith), innerVal, sub_add_cancel]
  have e3 : ∫⁻ x in region p 3, fourLeg p a b x ∂(haarQp p)
      = ENNReal.ofReal (1 - 2 * (p : ℝ)⁻¹) := by
    rw [show region p 3 = restSet p from rfl,
      setLIntegral_congr_fun (measurableSet_restSet p) (fun x hx ↦ fourLeg_rest p hx),
      setLIntegral_one, haar_restSet]
  have h2 : (0 : ℝ) ≤ 1 - 2 * (p : ℝ)⁻¹ := by
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
    have : 2 * (p : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpr]
      exact h2p
    linarith
  rw [← setLIntegral_univ, ← iUnion_region p,
    lintegral_iUnion (measurableSet_region p) (region_pairwise p), tsum_fintype,
    Fin.sum_univ_four, e0, e1, e2, e3,
    ← ENNReal.ofReal_add (div_nonneg hC hCc.le) (div_nonneg hC hA.le),
    ← ENNReal.ofReal_add (add_nonneg (div_nonneg hC hCc.le) (div_nonneg hC hA.le))
      (div_nonneg hC hB.le),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (div_nonneg hC hCc.le) (div_nonneg hC hA.le))
      (div_nonneg hC hB.le)) h2]
  congr 1
  unfold amp4Finite
  field_simp
  ring

/-! ## Part 4. The Bochner integral -/

/-- The integrand of four legs with real values. -/
def fourLegReal (a b : ℝ) (x : ℚ_[p]) : ℝ := ‖x‖ ^ (a - 1) * ‖1 - x‖ ^ (b - 1)

lemma measurable_fourLegReal (a b : ℝ) : Measurable (fourLegReal p a b) :=
  ((continuous_norm.measurable).pow_const _).mul
    (((continuous_norm.comp (continuous_const.sub continuous_id)).measurable).pow_const _)

lemma fourLegReal_nonneg (a b : ℝ) (x : ℚ_[p]) : 0 ≤ fourLegReal p a b x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Away from the two poles the real integrand is the integrand with values in `[0, ∞]`. -/
lemma ofReal_fourLegReal_ae (a b : ℝ) :
    (fun x ↦ ENNReal.ofReal (fourLegReal p a b x)) =ᵐ[haarQp p] fourLeg p a b := by
  have h0 : ∀ᵐ x ∂(haarQp p), x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact haar_singleton p 0
  have h1 : ∀ᵐ x ∂(haarQp p), x ≠ 1 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact haar_singleton p 1
  filter_upwards [h0, h1] with x hx0 hx1
  have n0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have n1 : 0 < ‖1 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx1))
  rw [fourLegReal, fourLeg, ENNReal.ofReal_mul (Real.rpow_nonneg n0.le _),
    ← ENNReal.ofReal_rpow_of_pos n0, ← ENNReal.ofReal_rpow_of_pos n1, ofReal_norm, ofReal_norm]

lemma amp4Finite_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ amp4Finite p a b c := by
  have hpr : (0 : ℝ) < p := p_pos p
  have h1p : (1 : ℝ) < p := one_lt_p p
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  have hA : 0 < (p : ℝ) ^ a - 1 := sub_pos.mpr (Real.one_lt_rpow h1p ha)
  have hB : 0 < (p : ℝ) ^ b - 1 := sub_pos.mpr (Real.one_lt_rpow h1p hb)
  have hCc : 0 < (p : ℝ) ^ c - 1 := sub_pos.mpr (Real.one_lt_rpow h1p hc)
  unfold amp4Finite
  have h3 : 0 ≤ 1 / ((p : ℝ) ^ a - 1) + 1 / ((p : ℝ) ^ b - 1) + 1 / ((p : ℝ) ^ c - 1) :=
    add_nonneg (add_nonneg (one_div_nonneg.mpr hA.le) (one_div_nonneg.mpr hB.le))
      (one_div_nonneg.mpr hCc.le)
  exact mul_nonneg (inv_nonneg.mpr hpr.le)
    (add_nonneg (by linarith) (mul_nonneg (by linarith) h3))

/-- **G6-e3.** The integrand of four legs is integrable. -/
theorem integrable_fourLeg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) : Integrable (fourLegReal p a b) (haarQp p) := by
  refine ⟨(measurable_fourLegReal p a b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fourLegReal_nonneg p a b)),
    lintegral_congr_ae (ofReal_fourLegReal_ae p a b), lintegral_fourLeg p ha hb hc habc]
  exact ENNReal.ofReal_lt_top

/-- **G6-e3.** The Bochner integral of the integrand of four legs is the sum over the four
strata. -/
theorem integral_fourLeg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) :
    ∫ x, fourLegReal p a b x ∂(haarQp p) = amp4Finite p a b c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fourLegReal_nonneg p a b))
      (measurable_fourLegReal p a b).aestronglyMeasurable,
    lintegral_congr_ae (ofReal_fourLegReal_ae p a b), lintegral_fourLeg p ha hb hc habc,
    ENNReal.toReal_ofReal (amp4Finite_nonneg p ha hb hc)]

/-- **G6-e3.** The integral of four legs is the product of the three local gamma factors. -/
theorem integral_fourLeg_eq_gamma_prod {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) :
    ∫ x, fourLegReal p a b x ∂(haarQp p)
      = gammaFinite p a * gammaFinite p b * gammaFinite p c := by
  have h1p : (1 : ℝ) < p := one_lt_p p
  rw [integral_fourLeg p ha hb hc habc]
  exact amp4Finite_eq_gamma_prod (p_pos p) (Real.one_lt_rpow h1p ha).ne'
    (Real.one_lt_rpow h1p hb).ne' (Real.one_lt_rpow h1p hc).ne' habc

/-! ## Part 5. Three powers of the distances to three centres

Three points of `ℚ_p` are isosceles with the two long sides equal, or equilateral. In each case the
integral over `ℚ_p` of the product of three powers of the distances is a sum of pieces, one for each
place of the variable on the tree of the three points and `∞`. No condition on the exponents: both
sides are `∞` together. -/

/-- The strict ultrametric rule: a term of strictly smaller norm does not change the norm. -/
lemma norm_add_of_lt {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [Padic.add_eq_max_of_ne h.ne', max_eq_left h.le]

/-- From a point farther from `u` than `u` is from `v`, the distance to `v` is the distance to `u`. -/
lemma norm_sub_of_far {y u v : ℚ_[p]} (h : ‖u - v‖ < ‖y - u‖) : ‖y - v‖ = ‖y - u‖ := by
  have e : y - v = (y - u) + (u - v) := by ring
  rw [e, norm_add_of_lt p h]

/-- From a point nearer to `u` than `u` is to `v`, the distance to `v` is the distance of `u` to
`v`. -/
lemma norm_sub_of_near {y u v : ℚ_[p]} (h : ‖y - u‖ < ‖u - v‖) : ‖y - v‖ = ‖u - v‖ := by
  have e : y - v = (u - v) + (y - u) := by ring
  rw [e, norm_add_of_lt p h]

lemma enorm_rpow_eq {x : ℚ_[p]} {c : ℝ} (hc : 0 < c) (h : ‖x‖ = c) (s : ℝ) :
    ‖x‖ₑ ^ s = ENNReal.ofReal (c ^ s) := by
  rw [← ofReal_norm, h, ENNReal.ofReal_rpow_of_pos hc]

lemma enorm_congr {x y : ℚ_[p]} (h : ‖x‖ = ‖y‖) : ‖x‖ₑ = ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, h]

lemma enorm_rpow_add {x : ℚ_[p]} (hx : 0 < ‖x‖) (s t : ℝ) :
    ‖x‖ₑ ^ (s + t) = ‖x‖ₑ ^ s * ‖x‖ₑ ^ t :=
  ENNReal.rpow_add _ _ (enorm_ne_zero.mpr (norm_pos_iff.mp hx)) enorm_ne_top

/-- The ball of radius `p ^ (k - 1)` about a point of the sphere of radius `p ^ k` lies on that
sphere. -/
lemma ball_subset_sphere {u x : ℚ_[p]} {k : ℤ} (hx : ‖u - x‖ = (p : ℝ) ^ k) :
    ball p x (k - 1) ⊆ sphere p u k := by
  intro y hy
  have hy' : ‖y - x‖ ≤ (p : ℝ) ^ (k - 1) := hy
  have hlt : ‖y - x‖ < ‖x - u‖ := by
    rw [norm_sub_rev x u, hx]
    exact lt_of_le_of_lt hy' (zpow_lt_zpow_right₀ (one_lt_p p) (by omega))
  change ‖y - u‖ = (p : ℝ) ^ k
  rw [norm_sub_of_near p hlt, norm_sub_rev, hx]

/-- On the sphere of `x` about `u`, outside the ball of `x`, the distance to `x` is the radius. -/
lemma norm_sub_of_sphere_diff {y u x : ℚ_[p]} {k : ℤ} (hx : ‖u - x‖ = (p : ℝ) ^ k)
    (hy : y ∈ sphere p u k \ ball p x (k - 1)) : ‖y - x‖ = (p : ℝ) ^ k := by
  obtain ⟨hy1, hy2⟩ := hy
  have hy1' : ‖y - u‖ = (p : ℝ) ^ k := hy1
  have hle : ‖y - x‖ ≤ (p : ℝ) ^ k := by
    have e : y - x = (y - u) + (u - x) := by ring
    rw [e]
    calc ‖(y - u) + (u - x)‖ ≤ max ‖y - u‖ ‖u - x‖ := Padic.nonarchimedean _ _
      _ = (p : ℝ) ^ k := by rw [hy1', hx, max_self]
  have h := Padic.norm_lt_pow_iff_norm_le_pow_sub_one (y - x) k
  exact le_antisymm hle (not_lt.mp fun hlt ↦ hy2 (h.mp hlt))

/-- The sphere less the ball of one of its points has measure `p ^ k - 2 p ^ (k - 1)`. -/
lemma haar_sphere_diff_ball {u x : ℚ_[p]} {k : ℤ} (hx : ‖u - x‖ = (p : ℝ) ^ k) :
    haarQp p (sphere p u k \ ball p x (k - 1))
      = ENNReal.ofReal ((p : ℝ) ^ k - 2 * (p : ℝ) ^ (k - 1)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hk1 : (0 : ℝ) ≤ (p : ℝ) ^ (k - 1) := zpow_nonneg hpr.le _
  rw [measure_sdiff (ball_subset_sphere p hx) (measurableSet_ball p x _).nullMeasurableSet
    (by rw [haar_ball]; exact ENNReal.ofReal_ne_top), haar_sphere, haar_ball,
    ← ENNReal.ofReal_sub _ hk1]
  congr 1
  ring

/-- A ball less a smaller ball about the same centre is the spheres between. -/
lemma ball_diff_ball (t : ℚ_[p]) (a c : ℤ) :
    ball p t c \ ball p t a = ⋃ m ∈ Finset.range (c - a).toNat, sphere p t (a + 1 + m) := by
  ext y
  simp only [ball, sphere, Set.mem_sdiff, mem_ofPred_eq, not_le, mem_iUnion, Finset.mem_range,
    exists_prop]
  constructor
  · rintro ⟨hc, ha⟩
    have hne : y - t ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at ha
      exact absurd ha (not_lt.mpr (zpow_nonneg (p_pos p).le _))
    have hn := Padic.norm_eq_zpow_neg_valuation hne
    rw [hn] at hc ha
    rw [zpow_le_zpow_iff_right₀ (one_lt_p p)] at hc
    rw [zpow_lt_zpow_iff_right₀ (one_lt_p p)] at ha
    refine ⟨(-(y - t).valuation - a - 1).toNat, by omega, ?_⟩
    rw [hn]
    congr 1
    have : ((-(y - t).valuation - a - 1).toNat : ℤ) = -(y - t).valuation - a - 1 :=
      Int.toNat_of_nonneg (by omega)
    omega
  · rintro ⟨m, hm, hj⟩
    rw [hj]
    exact ⟨zpow_le_zpow_right₀ (one_lt_p p).le (by omega),
      zpow_lt_zpow_right₀ (one_lt_p p) (by omega)⟩

/-- The integral of a power of the distance to `t` over the spheres between two balls. -/
lemma lintegral_ball_diff_ball (t : ℚ_[p]) (s : ℝ) (a c : ℤ) :
    ∫⁻ y in ball p t c \ ball p t a, ‖y - t‖ₑ ^ s ∂(haarQp p)
      = ∑ m ∈ Finset.range (c - a).toNat, ENNReal.ofReal (shellTerm p s (a + 1 + m)) := by
  rw [ball_diff_ball, lintegral_biUnion_finset
    (fun i _ j _ hij ↦ sphere_disjoint p t (by intro h; exact hij (by omega)))
    (fun j _ ↦ measurableSet_sphere p t _)]
  simp_rw [lintegral_sphere]

/-- An integral over a set is the integral over a measurable part plus the integral over the
rest. -/
lemma lintegral_split (f : ℚ_[p] → ℝ≥0∞) {A B : Set ℚ_[p]} (hBA : B ⊆ A) (hB : MeasurableSet B) :
    ∫⁻ x in A, f x ∂(haarQp p)
      = ∫⁻ x in B, f x ∂(haarQp p) + ∫⁻ x in A \ B, f x ∂(haarQp p) := by
  rw [← lintegral_inter_add_sdiff f A hB, inter_eq_self_of_subset_right hBA]

/-- The product of three powers of the distances to three centres. -/
def triPow (u v w : ℚ_[p]) (s t r : ℝ) (y : ℚ_[p]) : ℝ≥0∞ :=
  ‖y - u‖ₑ ^ s * ‖y - v‖ₑ ^ t * ‖y - w‖ₑ ^ r

/-- The product of two powers of the distances to two centres. -/
def duoPow (u v : ℚ_[p]) (s t : ℝ) (y : ℚ_[p]) : ℝ≥0∞ := ‖y - u‖ₑ ^ s * ‖y - v‖ₑ ^ t

/-- **THE TWO CENTRES, ON A BALL.** For `‖u - v‖ = p ^ a` and a ball about `u` of radius
`p ^ c ≥ p ^ a`: the spheres between; the sphere of `v` away from `v`; near `u`; near `v`. -/
theorem lintegral_twoCentres_ball {u v : ℚ_[p]} {a c : ℤ} (hac : a ≤ c)
    (huv : ‖u - v‖ = (p : ℝ) ^ a) (s t : ℝ) :
    ∫⁻ y in ball p u c, duoPow p u v s t y ∂(haarQp p)
      = (∑ m ∈ Finset.range (c - a).toNat, ENNReal.ofReal (shellTerm p (s + t) (a + 1 + m)))
        + ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ a) ^ t
            * ((p : ℝ) ^ a - 2 * (p : ℝ) ^ (a - 1)))
        + ENNReal.ofReal (((p : ℝ) ^ a) ^ t)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p s (a - 1 - n)))
        + ENNReal.ofReal (((p : ℝ) ^ a) ^ s)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p t (a - 1 - n))) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := zpow_pos hpr a
  have ha1 : (p : ℝ) ^ (a - 1) < (p : ℝ) ^ a := zpow_lt_zpow_right₀ (one_lt_p p) (by omega)
  have k3 : ∫⁻ y in ball p u c \ ball p u a, duoPow p u v s t y ∂(haarQp p)
      = ∑ m ∈ Finset.range (c - a).toNat, ENNReal.ofReal (shellTerm p (s + t) (a + 1 + m)) := by
    rw [← lintegral_ball_diff_ball p u (s + t) a c]
    refine setLIntegral_congr_fun ((measurableSet_ball p u _).diff (measurableSet_ball p u _))
      fun y hy ↦ ?_
    have hy2 : (p : ℝ) ^ a < ‖y - u‖ := not_le.mp hy.2
    have e1 : ‖y - v‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huv]; exact hy2)
    rw [duoPow, enorm_congr p e1, enorm_rpow_add p (hpa.trans hy2)]
  have k4 : ∫⁻ y in sphere p u a \ ball p v (a - 1), duoPow p u v s t y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ a) ^ t
          * ((p : ℝ) ^ a - 2 * (p : ℝ) ^ (a - 1))) := by
    have hconst : ∀ y ∈ sphere p u a \ ball p v (a - 1), duoPow p u v s t y
        = ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ a) ^ t) := by
      intro y hy
      have e0 : ‖y - u‖ = (p : ℝ) ^ a := hy.1
      have e1 : ‖y - v‖ = (p : ℝ) ^ a := norm_sub_of_sphere_diff p huv hy
      rw [duoPow, enorm_rpow_eq p hpa e0, enorm_rpow_eq p hpa e1,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hpa.le _)]
    rw [setLIntegral_congr_fun ((measurableSet_sphere p u a).diff (measurableSet_ball p v _)) hconst,
      setLIntegral_const, haar_sphere_diff_ball p huv,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hpa.le _) (Real.rpow_nonneg hpa.le _))]
  have k5 : ∫⁻ y in ball p u (a - 1), duoPow p u v s t y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ a) ^ t)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (a - 1 - n)) := by
    rw [← lintegral_ball_pow p u s (a - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p u _) fun y hy ↦ ?_
    have hy1 : ‖y - u‖ ≤ (p : ℝ) ^ (a - 1) := hy
    have e1 : ‖y - v‖ = (p : ℝ) ^ a := by
      rw [norm_sub_of_near p (by rw [huv]; exact lt_of_le_of_lt hy1 ha1), huv]
    rw [duoPow, enorm_rpow_eq p hpa e1, mul_comm]
  have k6 : ∫⁻ y in ball p v (a - 1), duoPow p u v s t y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ a) ^ s)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p t (a - 1 - n)) := by
    rw [← lintegral_ball_pow p v t (a - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p v _) fun y hy ↦ ?_
    have e0 : ‖y - u‖ = (p : ℝ) ^ a := ball_subset_sphere p huv hy
    rw [duoPow, enorm_rpow_eq p hpa e0]
  have hsub2 : ball p u a ⊆ ball p u c := fun y hy ↦
    le_trans hy (zpow_le_zpow_right₀ (one_lt_p p).le hac)
  have hsub3 : ball p u (a - 1) ⊆ ball p u a := fun y hy ↦ le_trans hy ha1.le
  rw [lintegral_split p _ hsub2 (measurableSet_ball p u _),
    lintegral_split p _ hsub3 (measurableSet_ball p u _), ← sphere_eq_diff,
    lintegral_split p _ (ball_subset_sphere p huv) (measurableSet_ball p v _), k3, k4, k5, k6]
  ring

/-- **THE TWO CENTRES, OFF A BALL.** For `‖u - w‖ = p ^ b` and the complement of a ball about `u`
of radius `p ^ a < p ^ b`: beyond `w`; the sphere of `w` away from `w`; near `w`; the spheres
between. -/
theorem lintegral_twoCentres_compl_ball {u w : ℚ_[p]} {a b : ℤ} (hab : a < b)
    (huw : ‖u - w‖ = (p : ℝ) ^ b) (s r : ℝ) :
    ∫⁻ y in (ball p u a)ᶜ, duoPow p u w s r y ∂(haarQp p)
      = (∑' n : ℕ, ENNReal.ofReal (shellTerm p (s + r) (b + 1 + n)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ r
            * ((p : ℝ) ^ b - 2 * (p : ℝ) ^ (b - 1)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p r (b - 1 - n)))
        + (∑ m ∈ Finset.range (b - 1 - a).toNat, ENNReal.ofReal (shellTerm p s (a + 1 + m)))
            * ENNReal.ofReal (((p : ℝ) ^ b) ^ r) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hpb : (0 : ℝ) < (p : ℝ) ^ b := zpow_pos hpr b
  have hb1 : (p : ℝ) ^ (b - 1) < (p : ℝ) ^ b := zpow_lt_zpow_right₀ (one_lt_p p) (by omega)
  have hab' : (p : ℝ) ^ a ≤ (p : ℝ) ^ (b - 1) := zpow_le_zpow_right₀ (one_lt_p p).le (by omega)
  have j0 : ∫⁻ y in (ball p u b)ᶜ, duoPow p u w s r y ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p (s + r) (b + 1 + n)) := by
    rw [← lintegral_compl_ball_pow p u (s + r) b]
    refine setLIntegral_congr_fun (measurableSet_ball p u b).compl fun y hy ↦ ?_
    have hy' : (p : ℝ) ^ b < ‖y - u‖ := not_le.mp hy
    have e2 : ‖y - w‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huw]; exact hy')
    rw [duoPow, enorm_congr p e2, enorm_rpow_add p (hpb.trans hy')]
  have j1 : ∫⁻ y in sphere p u b \ ball p w (b - 1), duoPow p u w s r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ r
          * ((p : ℝ) ^ b - 2 * (p : ℝ) ^ (b - 1))) := by
    have hconst : ∀ y ∈ sphere p u b \ ball p w (b - 1), duoPow p u w s r y
        = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ r) := by
      intro y hy
      have e0 : ‖y - u‖ = (p : ℝ) ^ b := hy.1
      have e2 : ‖y - w‖ = (p : ℝ) ^ b := norm_sub_of_sphere_diff p huw hy
      rw [duoPow, enorm_rpow_eq p hpb e0, enorm_rpow_eq p hpb e2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _)]
    rw [setLIntegral_congr_fun ((measurableSet_sphere p u b).diff (measurableSet_ball p w _)) hconst,
      setLIntegral_const, haar_sphere_diff_ball p huw,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hpb.le _) (Real.rpow_nonneg hpb.le _))]
  have j2 : ∫⁻ y in ball p w (b - 1), duoPow p u w s r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p r (b - 1 - n)) := by
    rw [← lintegral_ball_pow p w r (b - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p w _) fun y hy ↦ ?_
    have e0 : ‖y - u‖ = (p : ℝ) ^ b := ball_subset_sphere p huw hy
    rw [duoPow, enorm_rpow_eq p hpb e0]
  have j3 : ∫⁻ y in ball p u (b - 1) \ ball p u a, duoPow p u w s r y ∂(haarQp p)
      = (∑ m ∈ Finset.range (b - 1 - a).toNat, ENNReal.ofReal (shellTerm p s (a + 1 + m)))
          * ENNReal.ofReal (((p : ℝ) ^ b) ^ r) := by
    rw [← lintegral_ball_diff_ball p u s a (b - 1),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun ((measurableSet_ball p u _).diff (measurableSet_ball p u _))
      fun y hy ↦ ?_
    have hy1 : ‖y - u‖ ≤ (p : ℝ) ^ (b - 1) := hy.1
    have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [huw]; exact lt_of_le_of_lt hy1 hb1), huw]
    rw [duoPow, enorm_rpow_eq p hpb e2]
  -- the complement of the small ball: beyond the big ball, its sphere, and the spheres between
  have hset1 : (ball p u a)ᶜ = (ball p u b)ᶜ ∪ (sphere p u b ∪ (ball p u (b - 1) \ ball p u a)) := by
    ext y
    simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    have hsb : y ∈ sphere p u b ↔ y ∈ ball p u b ∧ y ∉ ball p u (b - 1) := by
      rw [sphere_eq_diff]
      rfl
    constructor
    · intro hya
      by_cases hyb : y ∈ ball p u b
      · right
        by_cases hyb1 : y ∈ ball p u (b - 1)
        · exact Or.inr ⟨hyb1, hya⟩
        · exact Or.inl (hsb.mpr ⟨hyb, hyb1⟩)
      · exact Or.inl hyb
    · rintro (hyb | hys | ⟨-, hya⟩)
      · exact fun hya ↦ hyb (le_trans hya (hab'.trans hb1.le))
      · exact fun hya ↦ (hsb.mp hys).2 (le_trans hya hab')
      · exact hya
  have hd1 : Disjoint ((ball p u b)ᶜ) (sphere p u b ∪ (ball p u (b - 1) \ ball p u a)) := by
    rw [Set.disjoint_left]
    rintro y hyb (hys | ⟨hyb1, -⟩)
    · exact hyb (le_of_eq hys)
    · exact hyb (le_trans hyb1 hb1.le)
  have hd2 : Disjoint (sphere p u b) (ball p u (b - 1) \ ball p u a) := by
    rw [Set.disjoint_left]
    rintro y hys ⟨hyb1, -⟩
    have hys' : ‖y - u‖ = (p : ℝ) ^ b := hys
    have hyb1' : ‖y - u‖ ≤ (p : ℝ) ^ (b - 1) := hyb1
    rw [hys'] at hyb1'
    exact absurd hyb1' (not_le.mpr hb1)
  rw [hset1, lintegral_union ((measurableSet_sphere p u b).union
      ((measurableSet_ball p u _).diff (measurableSet_ball p u _))) hd1,
    lintegral_union ((measurableSet_ball p u _).diff (measurableSet_ball p u _)) hd2,
    lintegral_split p _ (ball_subset_sphere p huw) (measurableSet_ball p w _), j0, j1, j2, j3]
  ring

/-- **G6-f1, THE ISOSCELES TRIPLE.** For `‖u - v‖ = p ^ a < ‖u - w‖ = p ^ b` the integral of the
product of three powers of the distances is the sum of seven pieces: beyond `w`; on the sphere of
`w` about `u` away from `w`; near `w`; between the pair and `w`; on the sphere of `v` about `u` away
from `v`; near `u`; near `v`. -/
theorem lintegral_threeCentres {u v w : ℚ_[p]} {a b : ℤ} (hab : a < b)
    (huv : ‖u - v‖ = (p : ℝ) ^ a) (huw : ‖u - w‖ = (p : ℝ) ^ b) (s t r : ℝ) :
    ∫⁻ y, triPow p u v w s t r y ∂(haarQp p)
      = (∑' n : ℕ, ENNReal.ofReal (shellTerm p (s + t + r) (b + 1 + n)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r
            * ((p : ℝ) ^ b - 2 * (p : ℝ) ^ (b - 1)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p r (b - 1 - n)))
        + (∑ m ∈ Finset.range (b - 1 - a).toNat, ENNReal.ofReal (shellTerm p (s + t) (a + 1 + m)))
            * ENNReal.ofReal (((p : ℝ) ^ b) ^ r)
        + ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ a) ^ t * ((p : ℝ) ^ b) ^ r
            * ((p : ℝ) ^ a - 2 * (p : ℝ) ^ (a - 1)))
        + ENNReal.ofReal (((p : ℝ) ^ a) ^ t * ((p : ℝ) ^ b) ^ r)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p s (a - 1 - n)))
        + ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ b) ^ r)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p t (a - 1 - n))) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hpa : (0 : ℝ) < (p : ℝ) ^ a := zpow_pos hpr a
  have hpb : (0 : ℝ) < (p : ℝ) ^ b := zpow_pos hpr b
  have hlt : (p : ℝ) ^ a < (p : ℝ) ^ b := zpow_lt_zpow_right₀ (one_lt_p p) hab
  have hb1 : (p : ℝ) ^ (b - 1) < (p : ℝ) ^ b := zpow_lt_zpow_right₀ (one_lt_p p) (by omega)
  have ha1 : (p : ℝ) ^ (a - 1) < (p : ℝ) ^ a := zpow_lt_zpow_right₀ (one_lt_p p) (by omega)
  have h0 : ∫⁻ y in (ball p u b)ᶜ, triPow p u v w s t r y ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p (s + t + r) (b + 1 + n)) := by
    rw [← lintegral_compl_ball_pow p u (s + t + r) b]
    refine setLIntegral_congr_fun (measurableSet_ball p u b).compl fun y hy ↦ ?_
    have hy' : (p : ℝ) ^ b < ‖y - u‖ := not_le.mp hy
    have e1 : ‖y - v‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huv]; exact hlt.trans hy')
    have e2 : ‖y - w‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huw]; exact hy')
    have hpos : 0 < ‖y - u‖ := hpb.trans hy'
    rw [triPow, enorm_congr p e1, enorm_congr p e2, enorm_rpow_add p hpos, enorm_rpow_add p hpos]
  have h1 : ∫⁻ y in sphere p u b \ ball p w (b - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r
          * ((p : ℝ) ^ b - 2 * (p : ℝ) ^ (b - 1))) := by
    have hconst : ∀ y ∈ sphere p u b \ ball p w (b - 1), triPow p u v w s t r y
        = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r) := by
      intro y hy
      have e0 : ‖y - u‖ = (p : ℝ) ^ b := hy.1
      have e1 : ‖y - v‖ = (p : ℝ) ^ b := by
        rw [norm_sub_of_far p (by rw [huv, e0]; exact hlt), e0]
      have e2 : ‖y - w‖ = (p : ℝ) ^ b := norm_sub_of_sphere_diff p huw hy
      rw [triPow, enorm_rpow_eq p hpb e0, enorm_rpow_eq p hpb e1, enorm_rpow_eq p hpb e2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hpb.le _) (Real.rpow_nonneg hpb.le _))]
    rw [setLIntegral_congr_fun ((measurableSet_sphere p u b).diff (measurableSet_ball p w _)) hconst,
      setLIntegral_const, haar_sphere_diff_ball p huw,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hpb.le _)
        (Real.rpow_nonneg hpb.le _)) (Real.rpow_nonneg hpb.le _))]
  have h2 : ∫⁻ y in ball p w (b - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p r (b - 1 - n)) := by
    rw [← lintegral_ball_pow p w r (b - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p w _) fun y hy ↦ ?_
    have e0 : ‖y - u‖ = (p : ℝ) ^ b := ball_subset_sphere p huw hy
    have e1 : ‖y - v‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_far p (by rw [huv, e0]; exact hlt), e0]
    rw [triPow, enorm_rpow_eq p hpb e0, enorm_rpow_eq p hpb e1,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _)]
  have h3 : ∫⁻ y in ball p u (b - 1) \ ball p u a, triPow p u v w s t r y ∂(haarQp p)
      = (∑ m ∈ Finset.range (b - 1 - a).toNat, ENNReal.ofReal (shellTerm p (s + t) (a + 1 + m)))
          * ENNReal.ofReal (((p : ℝ) ^ b) ^ r) := by
    rw [← lintegral_ball_diff_ball p u (s + t) a (b - 1),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun ((measurableSet_ball p u _).diff (measurableSet_ball p u _))
      fun y hy ↦ ?_
    have hy1 : ‖y - u‖ ≤ (p : ℝ) ^ (b - 1) := hy.1
    have hy2 : (p : ℝ) ^ a < ‖y - u‖ := not_le.mp hy.2
    have e1 : ‖y - v‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huv]; exact hy2)
    have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [huw]; exact lt_of_le_of_lt hy1 hb1), huw]
    rw [triPow, enorm_congr p e1, enorm_rpow_eq p hpb e2, enorm_rpow_add p (hpa.trans hy2)]
  have h4 : ∫⁻ y in sphere p u a \ ball p v (a - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ a) ^ t * ((p : ℝ) ^ b) ^ r
          * ((p : ℝ) ^ a - 2 * (p : ℝ) ^ (a - 1))) := by
    have hconst : ∀ y ∈ sphere p u a \ ball p v (a - 1), triPow p u v w s t r y
        = ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ a) ^ t * ((p : ℝ) ^ b) ^ r) := by
      intro y hy
      have e0 : ‖y - u‖ = (p : ℝ) ^ a := hy.1
      have e1 : ‖y - v‖ = (p : ℝ) ^ a := norm_sub_of_sphere_diff p huv hy
      have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
        rw [norm_sub_of_near p (by rw [huw, e0]; exact hlt), huw]
      rw [triPow, enorm_rpow_eq p hpa e0, enorm_rpow_eq p hpa e1, enorm_rpow_eq p hpb e2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hpa.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hpa.le _) (Real.rpow_nonneg hpa.le _))]
    rw [setLIntegral_congr_fun ((measurableSet_sphere p u a).diff (measurableSet_ball p v _)) hconst,
      setLIntegral_const, haar_sphere_diff_ball p huv,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hpa.le _)
        (Real.rpow_nonneg hpa.le _)) (Real.rpow_nonneg hpb.le _))]
  have h5 : ∫⁻ y in ball p u (a - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ a) ^ t * ((p : ℝ) ^ b) ^ r)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (a - 1 - n)) := by
    rw [← lintegral_ball_pow p u s (a - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p u _) fun y hy ↦ ?_
    have hy1 : ‖y - u‖ ≤ (p : ℝ) ^ (a - 1) := hy
    have e1 : ‖y - v‖ = (p : ℝ) ^ a := by
      rw [norm_sub_of_near p (by rw [huv]; exact lt_of_le_of_lt hy1 ha1), huv]
    have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [huw]; exact lt_of_le_of_lt hy1 (ha1.trans hlt)), huw]
    rw [triPow, enorm_rpow_eq p hpa e1, enorm_rpow_eq p hpb e2,
      ENNReal.ofReal_mul (Real.rpow_nonneg hpa.le _)]
    ring
  have h6 : ∫⁻ y in ball p v (a - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ a) ^ s * ((p : ℝ) ^ b) ^ r)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p t (a - 1 - n)) := by
    rw [← lintegral_ball_pow p v t (a - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p v _) fun y hy ↦ ?_
    have e0 : ‖y - u‖ = (p : ℝ) ^ a := ball_subset_sphere p huv hy
    have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [huw, e0]; exact hlt), huw]
    rw [triPow, enorm_rpow_eq p hpa e0, enorm_rpow_eq p hpb e2,
      ENNReal.ofReal_mul (Real.rpow_nonneg hpa.le _)]
    ring
  have hsub1 : ball p u (b - 1) ⊆ ball p u b := fun y hy ↦ le_trans hy hb1.le
  have hsub2 : ball p u a ⊆ ball p u (b - 1) := fun y hy ↦
    le_trans hy (zpow_le_zpow_right₀ (one_lt_p p).le (by omega))
  have hsub3 : ball p u (a - 1) ⊆ ball p u a := fun y hy ↦ le_trans hy ha1.le
  rw [← lintegral_add_compl _ (measurableSet_ball p u b),
    lintegral_split p _ hsub1 (measurableSet_ball p u _), ← sphere_eq_diff,
    lintegral_split p _ (ball_subset_sphere p huw) (measurableSet_ball p w _),
    lintegral_split p _ hsub2 (measurableSet_ball p u _),
    lintegral_split p _ hsub3 (measurableSet_ball p u _), ← sphere_eq_diff,
    lintegral_split p _ (ball_subset_sphere p huv) (measurableSet_ball p v _),
    h0, h1, h2, h3, h4, h5, h6]
  ring

/-- **G6-f1, THE EQUILATERAL TRIPLE.** For three points at mutual distance `p ^ b` the integral of
the product of three powers of the distances is the sum of five pieces: beyond the three; near
`u`; near `v`; near `w`; and the rest of their sphere, of measure `p ^ b - 3 p ^ (b - 1)`. -/
theorem lintegral_threeCentres_equilateral {u v w : ℚ_[p]} {b : ℤ}
    (huv : ‖u - v‖ = (p : ℝ) ^ b) (huw : ‖u - w‖ = (p : ℝ) ^ b) (hvw : ‖v - w‖ = (p : ℝ) ^ b)
    (s t r : ℝ) :
    ∫⁻ y, triPow p u v w s t r y ∂(haarQp p)
      = (∑' n : ℕ, ENNReal.ofReal (shellTerm p (s + t + r) (b + 1 + n)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p s (b - 1 - n)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ r)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p t (b - 1 - n)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t)
            * (∑' n : ℕ, ENNReal.ofReal (shellTerm p r (b - 1 - n)))
        + ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r
            * ((p : ℝ) ^ b - 3 * (p : ℝ) ^ (b - 1))) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hpb : (0 : ℝ) < (p : ℝ) ^ b := zpow_pos hpr b
  have hb1 : (p : ℝ) ^ (b - 1) < (p : ℝ) ^ b := zpow_lt_zpow_right₀ (one_lt_p p) (by omega)
  have hb0 : (0 : ℝ) ≤ (p : ℝ) ^ (b - 1) := zpow_nonneg hpr.le _
  have g0 : ∫⁻ y in (ball p u b)ᶜ, triPow p u v w s t r y ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p (s + t + r) (b + 1 + n)) := by
    rw [← lintegral_compl_ball_pow p u (s + t + r) b]
    refine setLIntegral_congr_fun (measurableSet_ball p u b).compl fun y hy ↦ ?_
    have hy' : (p : ℝ) ^ b < ‖y - u‖ := not_le.mp hy
    have e1 : ‖y - v‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huv]; exact hy')
    have e2 : ‖y - w‖ = ‖y - u‖ := norm_sub_of_far p (by rw [huw]; exact hy')
    have hpos : 0 < ‖y - u‖ := hpb.trans hy'
    rw [triPow, enorm_congr p e1, enorm_congr p e2, enorm_rpow_add p hpos, enorm_rpow_add p hpos]
  have g1 : ∫⁻ y in ball p u (b - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p s (b - 1 - n)) := by
    rw [← lintegral_ball_pow p u s (b - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p u _) fun y hy ↦ ?_
    have hy1 : ‖y - u‖ ≤ (p : ℝ) ^ (b - 1) := hy
    have e1 : ‖y - v‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [huv]; exact lt_of_le_of_lt hy1 hb1), huv]
    have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [huw]; exact lt_of_le_of_lt hy1 hb1), huw]
    rw [triPow, enorm_rpow_eq p hpb e1, enorm_rpow_eq p hpb e2,
      ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _)]
    ring
  have g2 : ∫⁻ y in ball p v (b - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ r)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p t (b - 1 - n)) := by
    rw [← lintegral_ball_pow p v t (b - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p v _) fun y hy ↦ ?_
    have hy1 : ‖y - v‖ ≤ (p : ℝ) ^ (b - 1) := hy
    have e0 : ‖y - u‖ = (p : ℝ) ^ b := ball_subset_sphere p huv hy
    have e2 : ‖y - w‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [hvw]; exact lt_of_le_of_lt hy1 hb1), hvw]
    rw [triPow, enorm_rpow_eq p hpb e0, enorm_rpow_eq p hpb e2,
      ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _)]
    ring
  have hwv : ‖w - v‖ = (p : ℝ) ^ b := by rw [norm_sub_rev, hvw]
  have g3 : ∫⁻ y in ball p w (b - 1), triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t)
          * ∑' n : ℕ, ENNReal.ofReal (shellTerm p r (b - 1 - n)) := by
    rw [← lintegral_ball_pow p w r (b - 1), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (measurableSet_ball p w _) fun y hy ↦ ?_
    have hy1 : ‖y - w‖ ≤ (p : ℝ) ^ (b - 1) := hy
    have e0 : ‖y - u‖ = (p : ℝ) ^ b := ball_subset_sphere p huw hy
    have e1 : ‖y - v‖ = (p : ℝ) ^ b := by
      rw [norm_sub_of_near p (by rw [hwv]; exact lt_of_le_of_lt hy1 hb1), hwv]
    rw [triPow, enorm_rpow_eq p hpb e0, enorm_rpow_eq p hpb e1,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _)]
  have hBw : ball p w (b - 1) ⊆ sphere p u b \ ball p v (b - 1) := by
    intro y hy
    refine ⟨ball_subset_sphere p huw hy, fun hyv ↦ ?_⟩
    have hy1 : ‖y - w‖ ≤ (p : ℝ) ^ (b - 1) := hy
    have hy2 : ‖y - v‖ ≤ (p : ℝ) ^ (b - 1) := hyv
    have e : v - w = (y - w) + -(y - v) := by ring
    have hle : ‖v - w‖ ≤ (p : ℝ) ^ (b - 1) := by
      rw [e]
      calc ‖(y - w) + -(y - v)‖ ≤ max ‖y - w‖ ‖-(y - v)‖ := Padic.nonarchimedean _ _
        _ ≤ (p : ℝ) ^ (b - 1) := by rw [norm_neg]; exact max_le hy1 hy2
    rw [hvw] at hle
    exact absurd hle (not_le.mpr hb1)
  have g4 : ∫⁻ y in (sphere p u b \ ball p v (b - 1)) \ ball p w (b - 1),
      triPow p u v w s t r y ∂(haarQp p)
      = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r
          * ((p : ℝ) ^ b - 3 * (p : ℝ) ^ (b - 1))) := by
    have hconst : ∀ y ∈ (sphere p u b \ ball p v (b - 1)) \ ball p w (b - 1),
        triPow p u v w s t r y
          = ENNReal.ofReal (((p : ℝ) ^ b) ^ s * ((p : ℝ) ^ b) ^ t * ((p : ℝ) ^ b) ^ r) := by
      intro y hy
      have e0 : ‖y - u‖ = (p : ℝ) ^ b := hy.1.1
      have e1 : ‖y - v‖ = (p : ℝ) ^ b := norm_sub_of_sphere_diff p huv hy.1
      have e2 : ‖y - w‖ = (p : ℝ) ^ b := norm_sub_of_sphere_diff p huw ⟨hy.1.1, hy.2⟩
      rw [triPow, enorm_rpow_eq p hpb e0, enorm_rpow_eq p hpb e1, enorm_rpow_eq p hpb e2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hpb.le _),
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hpb.le _) (Real.rpow_nonneg hpb.le _))]
    have hmeas : haarQp p ((sphere p u b \ ball p v (b - 1)) \ ball p w (b - 1))
        = ENNReal.ofReal ((p : ℝ) ^ b - 3 * (p : ℝ) ^ (b - 1)) := by
      rw [measure_sdiff hBw (measurableSet_ball p w _).nullMeasurableSet
        (by rw [haar_ball]; exact ENNReal.ofReal_ne_top), haar_sphere_diff_ball p huv, haar_ball,
        ← ENNReal.ofReal_sub _ hb0]
      congr 1
      ring
    rw [setLIntegral_congr_fun (((measurableSet_sphere p u b).diff (measurableSet_ball p v _)).diff
        (measurableSet_ball p w _)) hconst, setLIntegral_const, hmeas,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg hpb.le _)
        (Real.rpow_nonneg hpb.le _)) (Real.rpow_nonneg hpb.le _))]
  have hsub1 : ball p u (b - 1) ⊆ ball p u b := fun y hy ↦ le_trans hy hb1.le
  rw [← lintegral_add_compl _ (measurableSet_ball p u b),
    lintegral_split p _ hsub1 (measurableSet_ball p u _), ← sphere_eq_diff,
    lintegral_split p _ (ball_subset_sphere p huv) (measurableSet_ball p v _),
    lintegral_split p _ hBw (measurableSet_ball p w _),
    g0, g1, g2, g3, g4]
  ring

/-! ## Part 6. The cluster of three points

For `x` on a sphere about a centre `t` the three points `t, x, t'` are isosceles, and the inner
integral is a function of the sphere of `x`. Summed over the spheres of `x`, the finite sum of the
spheres between is a Cauchy product of two geometric series. -/

lemma one_sub_two_inv_nonneg : (0 : ℝ) ≤ 1 - 2 * (p : ℝ)⁻¹ := by
  have hpr : (0 : ℝ) < p := p_pos p
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  have : 2 * (p : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpr]
    exact h2p
  linarith

lemma hasSum_geometric_succ {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ ρ ^ (n + 1)) (ρ / (1 - ρ)) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left ρ
  simpa [pow_succ', div_eq_mul_inv] using h

lemma inv_div_one_sub_inv {P : ℝ} (hP : 1 < P) : P⁻¹ / (1 - P⁻¹) = 1 / (P - 1) := by
  have h0 : P ≠ 0 := by linarith
  have h1 : P - 1 ≠ 0 := by linarith
  field_simp

/-- The sum over the triangle `m < n` of `A ^ (n + 1) * R ^ (m + 1)`: the Cauchy product of the
geometric series of the ratios `A * R` and `A`. -/
lemma hasSum_triangle {A R : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1) (hR0 : 0 ≤ R) (hAR : A * R < 1) :
    HasSum (fun n : ℕ ↦ A ^ (n + 1) * ∑ m ∈ Finset.range n, R ^ (m + 1))
      (A / (1 - A) * (A * R / (1 - A * R))) := by
  have hAR0 : 0 ≤ A * R := mul_nonneg hA0 hR0
  have hf := hasSum_geometric_succ hAR0 hAR
  have hg := hasSum_geometric_succ hA0 hA1
  have hfn : Summable fun k : ℕ ↦ ‖(A * R) ^ (k + 1)‖ := summable_norm_iff.mpr hf.summable
  have hgn : Summable fun k : ℕ ↦ ‖A ^ (k + 1)‖ := summable_norm_iff.mpr hg.summable
  have hc := hasSum_sum_range_mul_of_summable_norm (f := fun k : ℕ ↦ (A * R) ^ (k + 1))
    (g := fun k : ℕ ↦ A ^ (k + 1)) hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at hc
  set T : ℕ → ℝ := fun n ↦ A ^ (n + 1) * ∑ m ∈ Finset.range n, R ^ (m + 1) with hT
  have hshift : (fun N : ℕ ↦ T (N + 1))
      = fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (A * R) ^ (k + 1) * A ^ (N - k + 1) := by
    funext N
    simp only [hT]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : N + 1 + 1 = (k + 1) + (N - k + 1) := by omega
    rw [e, pow_add, mul_pow]
    ring
  have hc' : HasSum (fun N : ℕ ↦ T (N + 1)) (A * R / (1 - A * R) * (A / (1 - A))) := by
    rw [hshift]
    exact hc
  have h1 := (hasSum_nat_add_iff 1).mp hc'
  have hz : ∑ i ∈ Finset.range 1, T i = 0 := by simp [hT]
  rw [hz, add_zero, mul_comm] at h1
  exact h1

lemma shellTerm_neg (s : ℝ) (n : ℕ) :
    shellTerm p s (-1 - n) = (1 - (p : ℝ)⁻¹) * (((p : ℝ) ^ (s + 1))⁻¹) ^ (n + 1) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rw [shellTerm_eq, ← Real.rpow_neg hpr.le, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le]
  congr 2
  push_cast
  ring

lemma shellTerm_pos (s : ℝ) (n : ℕ) :
    shellTerm p s (0 + 1 + n) = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ (s + 1)) ^ (n + 1) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rw [shellTerm_eq, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le]
  congr 2
  push_cast
  ring

lemma zpow_neg_rpow (e : ℝ) (n : ℕ) :
    ((p : ℝ) ^ (-1 - (n : ℤ))) ^ e = (((p : ℝ) ^ e)⁻¹) ^ (n + 1) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rw [← Real.rpow_intCast, ← Real.rpow_mul hpr.le, ← Real.rpow_neg hpr.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hpr.le]
  congr 1
  push_cast
  ring

lemma zpow_pos_rpow (e : ℝ) (n : ℕ) :
    ((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ e = ((p : ℝ) ^ e) ^ (n + 1) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rw [← Real.rpow_intCast, ← Real.rpow_mul hpr.le, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le]
  congr 1
  push_cast
  ring

/-- The value of the integral over the open unit ball about `t` of `‖y - t‖ ^ β ‖y - x‖ ^ γ`, for
`x` on the sphere of radius `p ^ (-1 - n)` about `t`. -/
def gPair (β γ : ℝ) (n : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) * ∑ m ∈ Finset.range n, (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (m + 1)
    + (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * (1 - 2 * (p : ℝ)⁻¹)
    + (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * innerVal p β
    + (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * innerVal p γ

lemma gPair_nonneg {β γ : ℝ} (hβ : 0 < β + 1) (hγ : 0 < γ + 1) (n : ℕ) : 0 ≤ gPair p β γ n := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hρ0 : (0 : ℝ) ≤ ((p : ℝ) ^ (β + γ + 1))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hpr.le _)
  have h5 : 0 ≤ (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) := pow_nonneg hρ0 _
  have t4 := mul_nonneg (one_sub_inv_nonneg p)
    (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) ↦ pow_nonneg hρ0 (m + 1))
  have t5 := mul_nonneg h5 (one_sub_two_inv_nonneg p)
  have t6 := mul_nonneg h5 (innerVal_nonneg p hβ)
  have t7 := mul_nonneg h5 (innerVal_nonneg p hγ)
  unfold gPair
  linarith

/-- The integral over the open unit ball about `t` against a second point `x` of it. -/
lemma lintegral_duoPow_inner {t x : ℚ_[p]} {n : ℕ} (hx : x ∈ sphere p t (-1 - n)) {β γ : ℝ}
    (hβ : 0 < β + 1) (hγ : 0 < γ + 1) :
    ∫⁻ y in innerSet p t, duoPow p t x β γ y ∂(haarQp p) = ENNReal.ofReal (gPair p β γ n) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have huv : ‖t - x‖ = (p : ℝ) ^ (-1 - (n : ℤ)) := by
    rw [norm_sub_rev]
    exact hx
  have hN : ((-1 : ℤ) - (-1 - (n : ℤ))).toNat = n := by omega
  have hρ0 : (0 : ℝ) ≤ ((p : ℝ) ^ (β + γ + 1))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hpr.le _)
  have hq1 : (p : ℝ) ^ (-1 - (n : ℤ)) = ((p : ℝ)⁻¹) ^ (n + 1) := by
    rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      inv_pow]
  have hρ : (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1)
      = (((p : ℝ) ^ β)⁻¹) ^ (n + 1) * (((p : ℝ) ^ γ)⁻¹) ^ (n + 1) * ((p : ℝ)⁻¹) ^ (n + 1) := by
    rw [Real.rpow_add hpr, Real.rpow_add hpr, Real.rpow_one, mul_inv, mul_inv, mul_pow, mul_pow]
  have r4 : ∑ m ∈ Finset.range n, ENNReal.ofReal (shellTerm p (β + γ) (-1 - (n : ℤ) + 1 + m))
      = ENNReal.ofReal ((1 - (p : ℝ)⁻¹)
          * ∑ m ∈ Finset.range n, (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (m + 1)) := by
    have hrefl := Finset.sum_range_reflect
      (fun j : ℕ ↦ (1 - (p : ℝ)⁻¹) * (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (j + 1)) n
    beta_reduce at hrefl
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ shellTerm_nonneg p _ _), Finset.mul_sum, ← hrefl]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < n := Finset.mem_range.mp hm
    have e : (-1 - (n : ℤ) + 1 + m) = -1 - ((n - 1 - m : ℕ) : ℤ) := by omega
    rw [e, shellTerm_neg]
  have r5 : ((p : ℝ) ^ (-1 - (n : ℤ))) ^ β * ((p : ℝ) ^ (-1 - (n : ℤ))) ^ γ
        * ((p : ℝ) ^ (-1 - (n : ℤ)) - 2 * (p : ℝ) ^ (-1 - (n : ℤ) - 1))
      = (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * (1 - 2 * (p : ℝ)⁻¹) := by
    rw [zpow_sub_one₀ hpr.ne', zpow_neg_rpow, zpow_neg_rpow, hq1, hρ]
    ring
  have r6 : ENNReal.ofReal (((p : ℝ) ^ (-1 - (n : ℤ))) ^ γ)
        * ENNReal.ofReal (((p : ℝ) ^ (-1 - (n : ℤ))) ^ (β + 1) * innerVal p β)
      = ENNReal.ofReal ((((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * innerVal p β) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg hpr.le _) _)]
    congr 1
    rw [zpow_neg_rpow, zpow_neg_rpow, hρ, Real.rpow_add hpr, Real.rpow_one, mul_inv, mul_pow]
    ring
  have r7 : ENNReal.ofReal (((p : ℝ) ^ (-1 - (n : ℤ))) ^ β)
        * ENNReal.ofReal (((p : ℝ) ^ (-1 - (n : ℤ))) ^ (γ + 1) * innerVal p γ)
      = ENNReal.ofReal ((((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * innerVal p γ) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg hpr.le _) _)]
    congr 1
    rw [zpow_neg_rpow, zpow_neg_rpow, hρ, Real.rpow_add hpr, Real.rpow_one, mul_inv, mul_pow]
    ring
  have n4 : 0 ≤ (1 - (p : ℝ)⁻¹) * ∑ m ∈ Finset.range n, (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (m + 1) :=
    mul_nonneg (one_sub_inv_nonneg p) (Finset.sum_nonneg fun m _ ↦ pow_nonneg hρ0 _)
  have n5 : 0 ≤ (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * (1 - 2 * (p : ℝ)⁻¹) :=
    mul_nonneg (pow_nonneg hρ0 _) (one_sub_two_inv_nonneg p)
  have n6 : 0 ≤ (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * innerVal p β :=
    mul_nonneg (pow_nonneg hρ0 _) (innerVal_nonneg p hβ)
  have n7 : 0 ≤ (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) * innerVal p γ :=
    mul_nonneg (pow_nonneg hρ0 _) (innerVal_nonneg p hγ)
  rw [innerSet_eq_ball, lintegral_twoCentres_ball p (by omega : (-1 - (n : ℤ)) ≤ -1) huv β γ, hN,
    tsum_ball p β (-1 - (n : ℤ) - 1) hβ, tsum_ball p γ (-1 - (n : ℤ) - 1) hγ]
  simp only [sub_add_cancel]
  rw [r4, r5, r6, r7, gPair, ENNReal.ofReal_add (add_nonneg (add_nonneg n4 n5) n6) n7,
    ENNReal.ofReal_add (add_nonneg n4 n5) n6, ENNReal.ofReal_add n4 n5]

/-- **G6-f2, THE CLUSTER OF THREE POINTS.** For exponents `α, β, γ` with `α + 1, β + 1, γ + 1 > 0`
and `X = α + β + γ + 2 > 0`, the iterated integral over `‖x - t‖ < 1`, `‖y - t‖ < 1` of
`‖x - t‖ ^ α ‖y - t‖ ^ β ‖y - x‖ ^ γ` is `innerVal (X - 1)` times
`(1 - 2 / p) + innerVal α + innerVal β + innerVal γ`: with `w_s = (p - 1) / (p ^ (s + 1) - 1)` and
`w_X = (p - 1) / (p ^ X - 1)` this is `(w_X / p ^ 2) (p - 2 + w_α + w_β + w_γ)`, the vertex of
degree four and the three vertices of degree three under the channel `X`. -/
theorem lintegral_cluster_inner (t : ℚ_[p]) {α β γ : ℝ} (hα : 0 < α + 1) (hβ : 0 < β + 1)
    (hγ : 0 < γ + 1) (hX : 0 < α + β + γ + 2) :
    ∫⁻ x in innerSet p t,
        ‖x - t‖ₑ ^ α * ∫⁻ y in innerSet p t, duoPow p t x β γ y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (innerVal p (α + β + γ + 1)
          * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p α + innerVal p β + innerVal p γ)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hPA : 1 < (p : ℝ) ^ (α + 1) := Real.one_lt_rpow (one_lt_p p) hα
  have hexp : (p : ℝ) ^ (α + β + γ + 1 + 1) = (p : ℝ) ^ (α + 1) * (p : ℝ) ^ (β + γ + 1) := by
    rw [← Real.rpow_add hpr]
    congr 1
    ring
  have hPX : 1 < (p : ℝ) ^ (α + 1) * (p : ℝ) ^ (β + γ + 1) := by
    rw [← hexp]
    exact Real.one_lt_rpow (one_lt_p p) (by linarith)
  have hA0 : (0 : ℝ) ≤ ((p : ℝ) ^ (α + 1))⁻¹ := inv_nonneg.mpr (by linarith)
  have hA1 : ((p : ℝ) ^ (α + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hPA
  have hρ0 : (0 : ℝ) ≤ ((p : ℝ) ^ (β + γ + 1))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hpr.le _)
  have hAρ : ((p : ℝ) ^ (α + 1))⁻¹ * ((p : ℝ) ^ (β + γ + 1))⁻¹
      = ((p : ℝ) ^ (α + 1) * (p : ℝ) ^ (β + γ + 1))⁻¹ := by rw [mul_inv]
  have hAρ1 : ((p : ℝ) ^ (α + 1))⁻¹ * ((p : ℝ) ^ (β + γ + 1))⁻¹ < 1 := by
    rw [hAρ]
    exact inv_lt_one_of_one_lt₀ hPX
  have hstep : ∫⁻ x in innerSet p t,
        ‖x - t‖ₑ ^ α * ∫⁻ y in innerSet p t, duoPow p t x β γ y ∂(haarQp p) ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p α (-1 - n) * gPair p β γ n) := by
    rw [innerSet_eq_ball p t, lintegral_ball_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    have hk : (0 : ℝ) < (p : ℝ) ^ (-1 - (n : ℤ)) := zpow_pos hpr _
    have hconst : ∀ x ∈ sphere p t (-1 - n),
        ‖x - t‖ₑ ^ α * ∫⁻ y in ball p t (-1), duoPow p t x β γ y ∂(haarQp p)
          = ENNReal.ofReal (((p : ℝ) ^ (-1 - (n : ℤ))) ^ α * gPair p β γ n) := by
      intro x hx
      have hx' : ‖x - t‖ = (p : ℝ) ^ (-1 - (n : ℤ)) := hx
      rw [← innerSet_eq_ball p t, lintegral_duoPow_inner p hx hβ hγ, enorm_rpow_eq p hk hx',
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _)]
    rw [setLIntegral_congr_fun (measurableSet_sphere p t _) hconst, setLIntegral_const, haar_sphere,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hk.le _) (gPair_nonneg p hβ hγ n))]
    congr 1
    rw [shellTerm]
    ring
  have hfun : (fun n : ℕ ↦ shellTerm p α (-1 - n) * gPair p β γ n)
      = fun n : ℕ ↦
          (1 - (p : ℝ)⁻¹) ^ 2 * ((((p : ℝ) ^ (α + 1))⁻¹) ^ (n + 1)
              * ∑ m ∈ Finset.range n, (((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (m + 1))
            + ((1 - (p : ℝ)⁻¹) * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p γ))
              * (((p : ℝ) ^ (α + 1))⁻¹ * ((p : ℝ) ^ (β + γ + 1))⁻¹) ^ (n + 1) := by
    funext n
    rw [shellTerm_neg, gPair]
    ring
  have hsum : HasSum (fun n : ℕ ↦ shellTerm p α (-1 - n) * gPair p β γ n)
      (innerVal p (α + β + γ + 1)
        * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p α + innerVal p β + innerVal p γ)) := by
    rw [hfun]
    have h2 := (hasSum_triangle hA0 hA1 hρ0 hAρ1).mul_left ((1 - (p : ℝ)⁻¹) ^ 2)
    have h3 := (hasSum_geometric_succ (mul_nonneg hA0 hρ0) hAρ1).mul_left
      ((1 - (p : ℝ)⁻¹) * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p γ))
    have h := h2.add h3
    convert h using 1
    rw [inv_div_one_sub_inv hPA, hAρ, inv_div_one_sub_inv hPX]
    simp only [innerVal]
    rw [hexp]
    ring
  rw [hstep, ← hsum.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (shellTerm_nonneg p _ _) (gPair_nonneg p hβ hγ n)) hsum.summable).symm

/-- The value of the integral outside the closed unit ball about `t` of `‖y - t‖ ^ b ‖y - x‖ ^ γ`,
for `x` on the sphere of radius `p ^ (1 + n)` about `t`. -/
def gPairOut (b γ : ℝ) (n : ℕ) : ℝ :=
  ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) * outerVal p (b + γ)
    + ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) * (1 - 2 * (p : ℝ)⁻¹)
    + ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) * innerVal p γ
    + (1 - (p : ℝ)⁻¹) * (∑ m ∈ Finset.range n, ((p : ℝ) ^ (b + 1)) ^ (m + 1))
        * ((p : ℝ) ^ γ) ^ (n + 1)

lemma gPairOut_nonneg {b γ : ℝ} (hγ : 0 < γ + 1) (hfar : b + γ + 1 < 0) (n : ℕ) :
    0 ≤ gPairOut p b γ n := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hQ : 0 ≤ ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg hpr.le _) _
  have hG : 0 ≤ ((p : ℝ) ^ γ) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg hpr.le _) _
  have t1 := mul_nonneg hQ (outerVal_nonneg p hfar)
  have t2 := mul_nonneg hQ (one_sub_two_inv_nonneg p)
  have t3 := mul_nonneg hQ (innerVal_nonneg p hγ)
  have t4 := mul_nonneg (mul_nonneg (one_sub_inv_nonneg p)
    (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) ↦
      pow_nonneg (Real.rpow_nonneg hpr.le (b + 1)) (m + 1))) hG
  unfold gPairOut
  linarith

/-- The integral outside the closed unit ball about `t` against a second point `x` outside it. -/
lemma lintegral_duoPow_outer {t x : ℚ_[p]} {n : ℕ} (hx : x ∈ sphere p t (0 + 1 + n)) {b γ : ℝ}
    (hγ : 0 < γ + 1) (hfar : b + γ + 1 < 0) :
    ∫⁻ y in outerSet p t, duoPow p t x b γ y ∂(haarQp p) = ENNReal.ofReal (gPairOut p b γ n) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have huw : ‖t - x‖ = (p : ℝ) ^ (0 + 1 + (n : ℤ)) := by
    rw [norm_sub_rev]
    exact hx
  have hN : ((0 : ℤ) + 1 + (n : ℤ) - 1 - 0).toNat = n := by omega
  have hk0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1 + (n : ℤ)) := zpow_nonneg hpr.le _
  have hk1 : (p : ℝ) ^ (0 + 1 + (n : ℤ)) = (p : ℝ) ^ (n + 1) := by
    rw [show (0 + 1 + (n : ℤ)) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hQ : ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1)
      = ((p : ℝ) ^ b) ^ (n + 1) * ((p : ℝ) ^ γ) ^ (n + 1) * (p : ℝ) ^ (n + 1) := by
    rw [Real.rpow_add hpr, Real.rpow_add hpr, Real.rpow_one, mul_pow, mul_pow]
  have hG0 : (0 : ℝ) ≤ ((p : ℝ) ^ γ) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg hpr.le _) _
  have hQ0 : (0 : ℝ) ≤ ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) :=
    pow_nonneg (Real.rpow_nonneg hpr.le _) _
  have s2 : ((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ b * ((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ γ
        * ((p : ℝ) ^ (0 + 1 + (n : ℤ)) - 2 * (p : ℝ) ^ (0 + 1 + (n : ℤ) - 1))
      = ((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) * (1 - 2 * (p : ℝ)⁻¹) := by
    rw [zpow_sub_one₀ hpr.ne', zpow_pos_rpow, zpow_pos_rpow, hk1, hQ]
    ring
  have s3 : ENNReal.ofReal (((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ b)
        * ENNReal.ofReal (((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ (γ + 1) * innerVal p γ)
      = ENNReal.ofReal (((p : ℝ) ^ (b + γ + 1)) ^ (n + 1) * innerVal p γ) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hk0 _)]
    congr 1
    rw [zpow_pos_rpow, zpow_pos_rpow, hQ, Real.rpow_add hpr, Real.rpow_one, mul_pow]
    ring
  have s4 : (∑ m ∈ Finset.range n, ENNReal.ofReal (shellTerm p b (0 + 1 + m)))
        * ENNReal.ofReal (((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ γ)
      = ENNReal.ofReal ((1 - (p : ℝ)⁻¹)
          * (∑ m ∈ Finset.range n, ((p : ℝ) ^ (b + 1)) ^ (m + 1)) * ((p : ℝ) ^ γ) ^ (n + 1)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ shellTerm_nonneg p _ _),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun m _ ↦ shellTerm_nonneg p _ _), zpow_pos_rpow,
      Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [shellTerm_pos]
  have n1 := mul_nonneg hQ0 (outerVal_nonneg p hfar)
  have n2 := mul_nonneg hQ0 (one_sub_two_inv_nonneg p)
  have n3 := mul_nonneg hQ0 (innerVal_nonneg p hγ)
  have n4 := mul_nonneg (mul_nonneg (one_sub_inv_nonneg p)
    (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) ↦
      pow_nonneg (Real.rpow_nonneg hpr.le (b + 1)) (m + 1))) hG0
  rw [outerSet_eq_compl_ball,
    lintegral_twoCentres_compl_ball p (by omega : (0 : ℤ) < 0 + 1 + (n : ℤ)) huw b γ, hN,
    tsum_compl_ball p _ (0 + 1 + (n : ℤ)) hfar, tsum_ball p γ (0 + 1 + (n : ℤ) - 1) hγ]
  simp only [sub_add_cancel]
  rw [zpow_pos_rpow, s2, s3, s4, gPairOut, ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n2) n3) n4,
    ENNReal.ofReal_add (add_nonneg n1 n2) n3, ENNReal.ofReal_add n1 n2]

/-- **G6-f2, THE CLUSTER OF THREE POINTS, AT INFINITY.** The same outside the closed unit ball,
with the channel exponents of the leg at infinity: `-(a + γ + 1)` for `x`, `-(b + γ + 1)` for `y`,
`γ + 1` for the pair, and `-(a + b + γ + 2)` for the three. -/
theorem lintegral_cluster_outer (t : ℚ_[p]) {a b γ : ℝ} (hγ : 0 < γ + 1) (ha : a + γ + 1 < 0)
    (hb : b + γ + 1 < 0) (hX : a + b + γ + 2 < 0) :
    ∫⁻ x in outerSet p t,
        ‖x - t‖ₑ ^ a * ∫⁻ y in outerSet p t, duoPow p t x b γ y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (outerVal p (a + b + γ + 1)
          * ((1 - 2 * (p : ℝ)⁻¹) + outerVal p (a + γ) + outerVal p (b + γ) + innerVal p γ)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hPB : 1 < (p : ℝ) ^ (-(a + γ + 1)) := Real.one_lt_rpow (one_lt_p p) (by linarith)
  have hPE : 1 < (p : ℝ) ^ (-(a + b + γ + 1 + 1)) := Real.one_lt_rpow (one_lt_p p) (by linarith)
  have hBv : (p : ℝ) ^ (a + 1) * (p : ℝ) ^ γ = ((p : ℝ) ^ (-(a + γ + 1)))⁻¹ := by
    rw [← Real.rpow_add hpr, ← Real.rpow_neg hpr.le]
    congr 1
    ring
  have hEv : (p : ℝ) ^ (a + 1) * (p : ℝ) ^ (b + γ + 1)
      = ((p : ℝ) ^ (-(a + b + γ + 1 + 1)))⁻¹ := by
    rw [← Real.rpow_add hpr, ← Real.rpow_neg hpr.le]
    congr 1
    ring
  have hBS : (p : ℝ) ^ (a + 1) * (p : ℝ) ^ γ * (p : ℝ) ^ (b + 1)
      = (p : ℝ) ^ (a + 1) * (p : ℝ) ^ (b + γ + 1) := by
    rw [mul_assoc, ← Real.rpow_add hpr]
    congr 2
    ring
  have hB0 : (0 : ℝ) ≤ (p : ℝ) ^ (a + 1) * (p : ℝ) ^ γ :=
    mul_nonneg (Real.rpow_nonneg hpr.le _) (Real.rpow_nonneg hpr.le _)
  have hB1 : (p : ℝ) ^ (a + 1) * (p : ℝ) ^ γ < 1 := by
    rw [hBv]
    exact inv_lt_one_of_one_lt₀ hPB
  have hE0 : (0 : ℝ) ≤ (p : ℝ) ^ (a + 1) * (p : ℝ) ^ (b + γ + 1) :=
    mul_nonneg (Real.rpow_nonneg hpr.le _) (Real.rpow_nonneg hpr.le _)
  have hE1 : (p : ℝ) ^ (a + 1) * (p : ℝ) ^ (b + γ + 1) < 1 := by
    rw [hEv]
    exact inv_lt_one_of_one_lt₀ hPE
  have hS0 : (0 : ℝ) ≤ (p : ℝ) ^ (b + 1) := Real.rpow_nonneg hpr.le _
  have hBS1 : (p : ℝ) ^ (a + 1) * (p : ℝ) ^ γ * (p : ℝ) ^ (b + 1) < 1 := by
    rw [hBS]
    exact hE1
  have hstep : ∫⁻ x in outerSet p t,
        ‖x - t‖ₑ ^ a * ∫⁻ y in outerSet p t, duoPow p t x b γ y ∂(haarQp p) ∂(haarQp p)
      = ∑' n : ℕ, ENNReal.ofReal (shellTerm p a (0 + 1 + n) * gPairOut p b γ n) := by
    rw [outerSet_eq_compl_ball p t, lintegral_compl_ball_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    have hk : (0 : ℝ) < (p : ℝ) ^ (0 + 1 + (n : ℤ)) := zpow_pos hpr _
    have hconst : ∀ x ∈ sphere p t (0 + 1 + n),
        ‖x - t‖ₑ ^ a * ∫⁻ y in (ball p t 0)ᶜ, duoPow p t x b γ y ∂(haarQp p)
          = ENNReal.ofReal (((p : ℝ) ^ (0 + 1 + (n : ℤ))) ^ a * gPairOut p b γ n) := by
      intro x hx
      have hx' : ‖x - t‖ = (p : ℝ) ^ (0 + 1 + (n : ℤ)) := hx
      rw [← outerSet_eq_compl_ball p t, lintegral_duoPow_outer p hx hγ hb, enorm_rpow_eq p hk hx',
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _)]
    rw [setLIntegral_congr_fun (measurableSet_sphere p t _) hconst, setLIntegral_const, haar_sphere,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hk.le _) (gPairOut_nonneg p hγ hb n))]
    congr 1
    rw [shellTerm]
    ring
  have hfun : (fun n : ℕ ↦ shellTerm p a (0 + 1 + n) * gPairOut p b γ n)
      = fun n : ℕ ↦
          ((1 - (p : ℝ)⁻¹) * (outerVal p (b + γ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p γ))
              * ((p : ℝ) ^ (a + 1) * (p : ℝ) ^ (b + γ + 1)) ^ (n + 1)
            + (1 - (p : ℝ)⁻¹) ^ 2 * (((p : ℝ) ^ (a + 1) * (p : ℝ) ^ γ) ^ (n + 1)
                * ∑ m ∈ Finset.range n, ((p : ℝ) ^ (b + 1)) ^ (m + 1)) := by
    funext n
    rw [shellTerm_pos, gPairOut]
    ring
  have hsum : HasSum (fun n : ℕ ↦ shellTerm p a (0 + 1 + n) * gPairOut p b γ n)
      (outerVal p (a + b + γ + 1)
        * ((1 - 2 * (p : ℝ)⁻¹) + outerVal p (a + γ) + outerVal p (b + γ) + innerVal p γ)) := by
    rw [hfun]
    have h1 := (hasSum_geometric_succ hE0 hE1).mul_left
      ((1 - (p : ℝ)⁻¹) * (outerVal p (b + γ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p γ))
    have h2 := (hasSum_triangle hB0 hB1 hS0 hBS1).mul_left ((1 - (p : ℝ)⁻¹) ^ 2)
    have h := h1.add h2
    convert h using 1
    rw [hBS, hEv, hBv, inv_div_one_sub_inv hPE, inv_div_one_sub_inv hPB]
    simp only [outerVal]
    ring
  rw [hstep, ← hsum.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (shellTerm_nonneg p _ _) (gPairOut_nonneg p hγ hb n)) hsum.summable).symm

/-- The integral off the open unit ball about `t` against a second centre at distance one: beyond
the two, their sphere, and near the second. -/
lemma lintegral_duoPow_far {t t' : ℚ_[p]} (htt : ‖t - t'‖ = 1) {s δ : ℝ} (hδ : 0 < δ + 1)
    (hfar : s + δ + 1 < 0) :
    ∫⁻ y in (innerSet p t)ᶜ, duoPow p t t' s δ y ∂(haarQp p)
      = ENNReal.ofReal (outerVal p (s + δ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p δ) := by
  have huw : ‖t - t'‖ = (p : ℝ) ^ (0 : ℤ) := by rw [htt, zpow_zero]
  have hN : ((0 : ℤ) - 1 - (-1)).toNat = 0 := by decide
  have n1 := outerVal_nonneg p hfar
  have n2 := one_sub_two_inv_nonneg p
  have n3 := innerVal_nonneg p hδ
  rw [innerSet_eq_ball, lintegral_twoCentres_compl_ball p (by decide : (-1 : ℤ) < 0) huw s δ, hN,
    tsum_compl_ball p _ 0 hfar, tsum_ball p δ (0 - 1) hδ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero, zpow_zero, Real.one_rpow,
    one_mul, sub_add_cancel, ENNReal.ofReal_one]
  rw [zero_sub, zpow_neg_one, ENNReal.ofReal_add (add_nonneg n1 n2) n3, ENNReal.ofReal_add n1 n2]

/-- The integral over the closed unit ball about `t` against a second centre at distance one. -/
lemma lintegral_duoPow_unitBall {t t' : ℚ_[p]} (htt : ‖t - t'‖ = 1) {β δ : ℝ} (hβ : 0 < β + 1)
    (hδ : 0 < δ + 1) :
    ∫⁻ y in (outerSet p t)ᶜ, duoPow p t t' β δ y ∂(haarQp p)
      = ENNReal.ofReal ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p δ) := by
  have huv : ‖t - t'‖ = (p : ℝ) ^ (0 : ℤ) := by rw [htt, zpow_zero]
  have hN : ((0 : ℤ) - 0).toNat = 0 := by decide
  have n2 := one_sub_two_inv_nonneg p
  have n3 := innerVal_nonneg p hβ
  have n4 := innerVal_nonneg p hδ
  rw [outerSet_eq_compl_ball, compl_compl, lintegral_twoCentres_ball p le_rfl huv β δ, hN,
    tsum_ball p β (0 - 1) hβ, tsum_ball p δ (0 - 1) hδ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, zpow_zero, Real.one_rpow, one_mul,
    sub_add_cancel, ENNReal.ofReal_one]
  rw [zero_sub, zpow_neg_one, ENNReal.ofReal_add (add_nonneg n2 n3) n4, ENNReal.ofReal_add n2 n3]

/-- **THE REGION NEAR A CENTRE.** The iterated integral over `x` near `t` of `‖x - t‖ ^ α` times
the integral over all `y` of `‖y - t‖ ^ β ‖y - x‖ ^ γ ‖y - t'‖ ^ δ`, for a second centre `t'` at
distance one: `y` away from the pair, and the cluster of the three points `t, x, y`. -/
theorem lintegral_inner_cluster {t t' : ℚ_[p]} (htt : ‖t - t'‖ = 1) {α β γ δ : ℝ}
    (hα : 0 < α + 1) (hβ : 0 < β + 1) (hγ : 0 < γ + 1) (hδ : 0 < δ + 1)
    (hfar : β + γ + δ + 1 < 0) (hX : 0 < α + β + γ + 2) :
    ∫⁻ x in innerSet p t, ‖x - t‖ₑ ^ α * ∫⁻ y, triPow p t x t' β γ δ y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal
          (innerVal p α * (outerVal p (β + γ + δ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p δ)
            + innerVal p (α + β + γ + 1)
              * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p α + innerVal p β + innerVal p γ)) := by
  have hK : 0 ≤ outerVal p (β + γ + δ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p δ := by
    have n1 := outerVal_nonneg p hfar
    have n2 := one_sub_two_inv_nonneg p
    have n3 := innerVal_nonneg p hδ
    linarith
  have hC : 0 ≤ innerVal p (α + β + γ + 1)
      * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p α + innerVal p β + innerVal p γ) := by
    have m0 : 0 ≤ innerVal p (α + β + γ + 1) := innerVal_nonneg p (by linarith)
    have m1 := one_sub_two_inv_nonneg p
    have m2 := innerVal_nonneg p hα
    have m3 := innerVal_nonneg p hβ
    have m4 := innerVal_nonneg p hγ
    exact mul_nonneg m0 (by linarith)
  have hpoint : ∀ x ∈ innerSet p t,
      ‖x - t‖ₑ ^ α * ∫⁻ y, triPow p t x t' β γ δ y ∂(haarQp p)
        = ‖x - t‖ₑ ^ α * ∫⁻ y in innerSet p t, duoPow p t x β γ y ∂(haarQp p)
          + ‖x - t‖ₑ ^ α
            * ENNReal.ofReal (outerVal p (β + γ + δ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p δ) := by
    intro x hx
    have hx' : ‖x - t‖ < 1 := hx
    rw [← mul_add, ← lintegral_duoPow_far p htt hδ hfar,
      ← lintegral_add_compl (fun y ↦ triPow p t x t' β γ δ y) (measurableSet_innerSet p t)]
    congr 2
    · refine setLIntegral_congr_fun (measurableSet_innerSet p t) fun y hy ↦ ?_
      have hy' : ‖y - t‖ < 1 := hy
      have e : ‖y - t'‖ = 1 := by rw [norm_sub_of_near p (by rw [htt]; exact hy'), htt]
      rw [triPow, duoPow, enorm_rpow_eq p one_pos e, Real.one_rpow, ENNReal.ofReal_one, mul_one]
    · refine setLIntegral_congr_fun (measurableSet_innerSet p t).compl fun y hy ↦ ?_
      have hy' : 1 ≤ ‖y - t‖ := not_lt.mp hy
      have e : ‖y - x‖ = ‖y - t‖ :=
        norm_sub_of_far p (by rw [norm_sub_rev]; exact lt_of_lt_of_le hx' hy')
      rw [triPow, duoPow, enorm_congr p e, enorm_rpow_add p (lt_of_lt_of_le one_pos hy')]
  have hmeas : Measurable fun x : ℚ_[p] ↦ ‖x - t‖ₑ ^ α
      * ENNReal.ofReal (outerVal p (β + γ + δ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p δ) :=
    ((continuous_enorm.comp (continuous_id.sub continuous_const)).measurable.pow_const α).mul_const _
  rw [setLIntegral_congr_fun (measurableSet_innerSet p t) hpoint, lintegral_add_right _ hmeas,
    lintegral_cluster_inner p t hα hβ hγ hX, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_innerSet p t α hα, ← ENNReal.ofReal_mul (innerVal_nonneg p hα),
    ← ENNReal.ofReal_add hC (mul_nonneg (innerVal_nonneg p hα) hK)]
  congr 1
  ring

/-- **THE REGION OUTSIDE THE UNIT BALL.** The iterated integral over `x` outside the closed unit
ball about `t` of `‖x - t‖ ^ a` times the integral over all `y` of
`‖y - t‖ ^ β ‖y - t'‖ ^ δ ‖y - x‖ ^ γ`: `y` inside the unit ball, and the cluster of `x`, `y` and
the point at infinity. -/
theorem lintegral_outer_cluster {t t' : ℚ_[p]} (htt : ‖t - t'‖ = 1) {a β δ γ : ℝ}
    (hβ : 0 < β + 1) (hδ : 0 < δ + 1) (hγ : 0 < γ + 1) (hfar : β + δ + γ + 1 < 0)
    (hB : a + γ + 1 < 0) (hE : a + β + δ + γ + 2 < 0) :
    ∫⁻ x in outerSet p t, ‖x - t‖ₑ ^ a * ∫⁻ y, triPow p t t' x β δ γ y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal
          (outerVal p (a + γ) * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p δ)
            + outerVal p (a + β + δ + γ + 1)
              * (outerVal p (β + δ + γ) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p γ
                  + outerVal p (a + γ))) := by
  have hKb : 0 ≤ (1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p δ := by
    have n2 := one_sub_two_inv_nonneg p
    have n3 := innerVal_nonneg p hβ
    have n4 := innerVal_nonneg p hδ
    linarith
  have hOa : 0 ≤ outerVal p (a + γ) := outerVal_nonneg p hB
  have hre : outerVal p (a + (β + δ) + γ + 1) = outerVal p (a + β + δ + γ + 1) := by
    congr 1
    ring
  have hC : 0 ≤ outerVal p (a + β + δ + γ + 1)
      * ((1 - 2 * (p : ℝ)⁻¹) + outerVal p (a + γ) + outerVal p (β + δ + γ) + innerVal p γ) := by
    have m0 : 0 ≤ outerVal p (a + β + δ + γ + 1) := outerVal_nonneg p (by linarith)
    have m1 := one_sub_two_inv_nonneg p
    have m3 : 0 ≤ outerVal p (β + δ + γ) := outerVal_nonneg p hfar
    have m4 := innerVal_nonneg p hγ
    exact mul_nonneg m0 (by linarith)
  have hpoint : ∀ x ∈ outerSet p t,
      ‖x - t‖ₑ ^ a * ∫⁻ y, triPow p t t' x β δ γ y ∂(haarQp p)
        = ‖x - t‖ₑ ^ a * ∫⁻ y in outerSet p t, duoPow p t x (β + δ) γ y ∂(haarQp p)
          + ‖x - t‖ₑ ^ (a + γ)
            * ENNReal.ofReal ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p δ) := by
    intro x hx
    have hx' : 1 < ‖x - t‖ := hx
    have hxpos : 0 < ‖x - t‖ := zero_lt_one.trans hx'
    have hfin : ‖x - t‖ₑ ^ γ ≠ ∞ := by
      rw [enorm_rpow_eq p hxpos rfl]
      exact ENNReal.ofReal_ne_top
    have hin : ∫⁻ y in (outerSet p t)ᶜ, triPow p t t' x β δ γ y ∂(haarQp p)
        = ENNReal.ofReal ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p δ) * ‖x - t‖ₑ ^ γ := by
      rw [← lintegral_duoPow_unitBall p htt hβ hδ, ← lintegral_mul_const' _ _ hfin]
      refine setLIntegral_congr_fun (measurableSet_outerSet p t).compl fun y hy ↦ ?_
      have hy' : ‖y - t‖ ≤ 1 := not_lt.mp hy
      have e : ‖y - x‖ = ‖x - t‖ := by
        rw [norm_sub_of_near p (by rw [norm_sub_rev t x]; exact lt_of_le_of_lt hy' hx'),
          norm_sub_rev]
      rw [triPow, duoPow, enorm_congr p e]
    have hout : ∫⁻ y in outerSet p t, triPow p t t' x β δ γ y ∂(haarQp p)
        = ∫⁻ y in outerSet p t, duoPow p t x (β + δ) γ y ∂(haarQp p) := by
      refine setLIntegral_congr_fun (measurableSet_outerSet p t) fun y hy ↦ ?_
      have hy' : 1 < ‖y - t‖ := hy
      have e : ‖y - t'‖ = ‖y - t‖ := norm_sub_of_far p (by rw [htt]; exact hy')
      rw [triPow, duoPow, enorm_congr p e, enorm_rpow_add p (zero_lt_one.trans hy')]
    rw [← lintegral_add_compl (fun y ↦ triPow p t t' x β δ γ y) (measurableSet_outerSet p t),
      hin, hout, enorm_rpow_add p hxpos]
    ring
  have hmeas : Measurable fun x : ℚ_[p] ↦ ‖x - t‖ₑ ^ (a + γ)
      * ENNReal.ofReal ((1 - 2 * (p : ℝ)⁻¹) + innerVal p β + innerVal p δ) :=
    ((continuous_enorm.comp (continuous_id.sub continuous_const)).measurable.pow_const
      (a + γ)).mul_const _
  rw [setLIntegral_congr_fun (measurableSet_outerSet p t) hpoint, lintegral_add_right _ hmeas,
    lintegral_cluster_outer p t hγ hB (by linarith) (by linarith),
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_outerSet p t (a + γ) hB, hre,
    ← ENNReal.ofReal_mul hOa, ← ENNReal.ofReal_add hC (mul_nonneg hOa hKb)]
  congr 1
  ring

/-- The inner integral for `x` of norm one at distance one from `1`: the three points `0, 1, x`
are equilateral. -/
lemma lintegral_triPow_rest {x : ℚ_[p]} (hx : x ∈ restSet p) {β δ γ : ℝ} (hβ : 0 < β + 1)
    (hδ : 0 < δ + 1) (hγ : 0 < γ + 1) (hfar : β + δ + γ + 1 < 0) :
    ∫⁻ y, triPow p 0 1 x β δ γ y ∂(haarQp p)
      = ENNReal.ofReal (outerVal p (β + δ + γ) + innerVal p β + innerVal p δ + innerVal p γ)
          + ENNReal.ofReal (1 - 3 * (p : ℝ)⁻¹) := by
  obtain ⟨hx0, hx1⟩ := hx
  have huv : ‖(0 : ℚ_[p]) - 1‖ = (p : ℝ) ^ (0 : ℤ) := by
    rw [zero_sub, norm_neg, norm_one, zpow_zero]
  have huw : ‖(0 : ℚ_[p]) - x‖ = (p : ℝ) ^ (0 : ℤ) := by rw [norm_sub_rev, hx0, zpow_zero]
  have hvw : ‖(1 : ℚ_[p]) - x‖ = (p : ℝ) ^ (0 : ℤ) := by rw [norm_sub_rev, hx1, zpow_zero]
  have n1 := outerVal_nonneg p hfar
  have n2 := innerVal_nonneg p hβ
  have n3 := innerVal_nonneg p hδ
  have n4 := innerVal_nonneg p hγ
  rw [lintegral_threeCentres_equilateral p huv huw hvw β δ γ]
  simp only [zpow_zero, Real.one_rpow, one_mul, mul_one, ENNReal.ofReal_one]
  rw [tsum_compl_ball p _ 0 hfar, tsum_ball p β (0 - 1) hβ, tsum_ball p δ (0 - 1) hδ,
    tsum_ball p γ (0 - 1) hγ]
  simp only [sub_add_cancel, zpow_zero, Real.one_rpow, one_mul]
  rw [zero_sub, zpow_neg_one, ENNReal.ofReal_add (add_nonneg (add_nonneg n1 n2) n3) n4,
    ENNReal.ofReal_add (add_nonneg n1 n2) n3, ENNReal.ofReal_add n1 n2]

/-! ## Part 7. Five legs

The legs `1, 2, 3, 4, 5` sit at `0, x, y, 1, ∞`. For `x` fixed the inner integral is the integral
of three powers of the distances to `0, 1, x`; the four regions of `x` are the two clusters about
`0` and about `1`, the cluster at infinity, and the rest. -/

/-- The integrand of five legs, with values in `[0, ∞]`. -/
def fiveLeg (e12 e13 e24 e34 e23 : ℝ) (x y : ℚ_[p]) : ℝ≥0∞ :=
  ‖x‖ₑ ^ e12 * ‖y‖ₑ ^ e13 * ‖1 - x‖ₑ ^ e24 * ‖1 - y‖ₑ ^ e34 * ‖x - y‖ₑ ^ e23

/-- The ten channel exponents of five legs in terms of the five exponents of the integrand. -/
def kin5 (e12 e13 e24 e34 e23 : ℝ) : Chan5 → ℝ
  | .c12 => e12 + 1
  | .c13 => e13 + 1
  | .c14 => -(e12 + e13 + e23 + e24 + e34) - 2
  | .c15 => e23 + e24 + e34 + 2
  | .c23 => e23 + 1
  | .c24 => e24 + 1
  | .c25 => -(e12 + e23 + e24) - 1
  | .c34 => e34 + 1
  | .c35 => -(e13 + e23 + e34) - 1
  | .c45 => e12 + e13 + e23 + 2

lemma fiveLeg_eq (e12 e13 e24 e34 e23 : ℝ) (x y : ℚ_[p]) :
    fiveLeg p e12 e13 e24 e34 e23 x y
      = (‖x‖ₑ ^ e12 * ‖1 - x‖ₑ ^ e24) * triPow p 0 1 x e13 e34 e23 y := by
  rw [fiveLeg, triPow, sub_zero, enorm_congr p (norm_sub_rev 1 y),
    enorm_congr p (norm_sub_rev x y)]
  ring

/-- For `x` other than `0` and `1` the powers of `x` leave the inner integral. -/
lemma lintegral_fiveLeg_right (e12 e13 e24 e34 e23 : ℝ) {x : ℚ_[p]} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) :
    ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p)
      = ‖x‖ₑ ^ e12 * ‖1 - x‖ₑ ^ e24 * ∫⁻ y, triPow p 0 1 x e13 e34 e23 y ∂(haarQp p) := by
  have h0 : ‖x‖ₑ ^ e12 ≠ ∞ := by
    rw [enorm_rpow_eq p (norm_pos_iff.mpr hx0) rfl]
    exact ENNReal.ofReal_ne_top
  have h1 : ‖1 - x‖ₑ ^ e24 ≠ ∞ := by
    rw [enorm_rpow_eq p (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx1))) rfl]
    exact ENNReal.ofReal_ne_top
  simp_rw [fiveLeg_eq]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top h0 h1)]

/-- **G6-f3. THE FIVE-LEG AMPLITUDE IS THE ITERATED INTEGRAL OVER `ℚ_p` TWICE.** For five real
exponents whose ten channel exponents `kin5` are positive, the iterated integral of
`‖x‖ ^ e₁₂ ‖y‖ ^ e₁₃ ‖1 - x‖ ^ e₂₄ ‖1 - y‖ ^ e₃₄ ‖x - y‖ ^ e₂₃` against the Haar measure of `ℚ_p`
with measure one on `ℤ_p` is the sum over the 26 strata `amp5Finite p (kin5 …)`. -/
theorem lintegral_fiveLeg {e12 e13 e24 e34 e23 : ℝ}
    (h : ∀ c : Chan5, 0 < kin5 e12 e13 e24 e34 e23 c) :
    ∫⁻ x, ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (amp5Finite p (kin5 e12 e13 e24 e34 e23)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have h12 : 0 < e12 + 1 := h .c12
  have h13 : 0 < e13 + 1 := h .c13
  have h24 : 0 < e24 + 1 := h .c24
  have h34 : 0 < e34 + 1 := h .c34
  have h23 : 0 < e23 + 1 := h .c23
  have h25 : 0 < -(e12 + e23 + e24) - 1 := h .c25
  have h35 : 0 < -(e13 + e23 + e34) - 1 := h .c35
  have h45 : 0 < e12 + e13 + e23 + 2 := h .c45
  have h15 : 0 < e23 + e24 + e34 + 2 := h .c15
  have h14 : 0 < -(e12 + e13 + e23 + e24 + e34) - 2 := h .c14
  have h0ae : ∀ᵐ x ∂(haarQp p), x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact haar_singleton p 0
  have h1ae : ∀ᵐ x ∂(haarQp p), x ≠ 1 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact haar_singleton p 1
  have htt01 : ‖(0 : ℚ_[p]) - 1‖ = 1 := by rw [zero_sub, norm_neg, norm_one]
  have htt10 : ‖(1 : ℚ_[p]) - 0‖ = 1 := by rw [sub_zero, norm_one]
  -- outside the unit ball: the cluster at infinity
  have R0 : ∫⁻ x in outerSet p 0, ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal
          (outerVal p (e12 + e24 + e23) * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p e13 + innerVal p e34)
            + outerVal p (e12 + e24 + e13 + e34 + e23 + 1)
              * (outerVal p (e13 + e34 + e23) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p e23
                  + outerVal p (e12 + e24 + e23))) := by
    rw [← lintegral_outer_cluster p htt01 (a := e12 + e24) h13 h34 h23 (by linarith) (by linarith)
      (by linarith)]
    refine setLIntegral_congr_fun (measurableSet_outerSet p 0) fun x hx ↦ ?_
    have hx' : 1 < ‖x‖ := by
      have hh : 1 < ‖x - 0‖ := hx
      rwa [sub_zero] at hh
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx'
      linarith
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [norm_one] at hx'
      exact lt_irrefl _ hx'
    have e1 : ‖1 - x‖ₑ = ‖x‖ₑ :=
      enorm_congr p (by rw [norm_sub_rev, norm_sub_one_of_outer p hx'])
    rw [lintegral_fiveLeg_right p _ _ _ _ _ hx0 hx1, e1, sub_zero,
      enorm_rpow_add p (zero_lt_one.trans hx')]
  -- near 0: the cluster about 0
  have R1 : ∫⁻ x in innerSet p 0, ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal
          (innerVal p e12 * (outerVal p (e13 + e23 + e34) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p e34)
            + innerVal p (e12 + e13 + e23 + 1)
              * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p e12 + innerVal p e13 + innerVal p e23)) := by
    rw [← lintegral_inner_cluster p htt01 h12 h13 h23 h34 (by linarith) (by linarith)]
    refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_innerSet p 0)).mpr ?_)
    filter_upwards [h0ae] with x hx0 hx
    have hx' : ‖x‖ < 1 := by
      have hh : ‖x - 0‖ < 1 := hx
      rwa [sub_zero] at hh
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [norm_one] at hx'
      exact lt_irrefl _ hx'
    have e1 : ‖1 - x‖ₑ = 1 := by
      rw [← ofReal_norm, norm_sub_rev, norm_sub_one_of_inner p hx', ENNReal.ofReal_one]
    rw [lintegral_fiveLeg_right p _ _ _ _ _ hx0 hx1, e1, ENNReal.one_rpow, mul_one, sub_zero]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    simp only [triPow]
    ring
  -- near 1: the cluster about 1
  have R2 : ∫⁻ x in innerSet p 1, ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal
          (innerVal p e24 * (outerVal p (e34 + e23 + e13) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p e13)
            + innerVal p (e24 + e34 + e23 + 1)
              * ((1 - 2 * (p : ℝ)⁻¹) + innerVal p e24 + innerVal p e34 + innerVal p e23)) := by
    rw [← lintegral_inner_cluster p htt10 h24 h34 h23 h13 (by linarith) (by linarith)]
    refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_innerSet p 1)).mpr ?_)
    filter_upwards [h1ae] with x hx1 hx
    have hx' : ‖x - 1‖ < 1 := hx
    have hxn : ‖x‖ = 1 := norm_of_inner_one p hx'
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hxn
      exact zero_ne_one hxn
    have e0 : ‖x‖ₑ = 1 := by rw [← ofReal_norm, hxn, ENNReal.ofReal_one]
    have e1 : ‖1 - x‖ₑ = ‖x - 1‖ₑ := enorm_congr p (norm_sub_rev 1 x)
    rw [lintegral_fiveLeg_right p _ _ _ _ _ hx0 hx1, e0, e1, ENNReal.one_rpow, one_mul]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    simp only [triPow]
    ring
  -- the rest: no cluster with a fixed leg
  have R3 : ∫⁻ x in restSet p, ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p) ∂(haarQp p)
      = (ENNReal.ofReal (outerVal p (e13 + e34 + e23) + innerVal p e13 + innerVal p e34
            + innerVal p e23) + ENNReal.ofReal (1 - 3 * (p : ℝ)⁻¹))
          * ENNReal.ofReal (1 - 2 * (p : ℝ)⁻¹) := by
    rw [← haar_restSet p, ← setLIntegral_const]
    refine setLIntegral_congr_fun (measurableSet_restSet p) fun x hx ↦ ?_
    have hxn : ‖x‖ = 1 := by
      have hh := hx.1
      rwa [sub_zero] at hh
    have hx1n : ‖x - 1‖ = 1 := hx.2
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hxn
      exact zero_ne_one hxn
    have hx1 : x ≠ 1 := by
      rintro rfl
      rw [sub_self, norm_zero] at hx1n
      exact zero_ne_one hx1n
    have e0 : ‖x‖ₑ = 1 := by rw [← ofReal_norm, hxn, ENNReal.ofReal_one]
    have e1 : ‖1 - x‖ₑ = 1 := by rw [← ofReal_norm, norm_sub_rev, hx1n, ENNReal.ofReal_one]
    rw [lintegral_fiveLeg_right p _ _ _ _ _ hx0 hx1, e0, e1, ENNReal.one_rpow, ENNReal.one_rpow,
      one_mul, one_mul, lintegral_triPow_rest p hx h13 h34 h23 (by linarith)]
  rw [← setLIntegral_univ, ← iUnion_region p,
    lintegral_iUnion (measurableSet_region p) (region_pairwise p), tsum_fintype, Fin.sum_univ_four,
    show region p 0 = outerSet p 0 from rfl, show region p 1 = innerSet p 0 from rfl,
    show region p 2 = innerSet p 1 from rfl, show region p 3 = restSet p from rfl, R0, R1, R2, R3]
  -- the four pieces are real numbers that are not negative
  have c2 : (0 : ℝ) ≤ 1 - 2 * (p : ℝ)⁻¹ := one_sub_two_inv_nonneg p
  have i12 := innerVal_nonneg p h12
  have i13 := innerVal_nonneg p h13
  have i24 := innerVal_nonneg p h24
  have i34 := innerVal_nonneg p h34
  have i23 := innerVal_nonneg p h23
  have i45 : 0 ≤ innerVal p (e12 + e13 + e23 + 1) := innerVal_nonneg p (by linarith)
  have i15 : 0 ≤ innerVal p (e24 + e34 + e23 + 1) := innerVal_nonneg p (by linarith)
  have o25 : 0 ≤ outerVal p (e12 + e24 + e23) := outerVal_nonneg p (by linarith)
  have o14 : 0 ≤ outerVal p (e12 + e24 + e13 + e34 + e23 + 1) := outerVal_nonneg p (by linarith)
  have o35 : 0 ≤ outerVal p (e13 + e34 + e23) := outerVal_nonneg p (by linarith)
  have o35a : outerVal p (e13 + e23 + e34) = outerVal p (e13 + e34 + e23) := by
    congr 1
    ring
  have o35b : outerVal p (e34 + e23 + e13) = outerVal p (e13 + e34 + e23) := by
    congr 1
    ring
  rw [o35a, o35b]
  have v0 : 0 ≤ outerVal p (e12 + e24 + e23)
        * (1 - 2 * (p : ℝ)⁻¹ + innerVal p e13 + innerVal p e34)
      + outerVal p (e12 + e24 + e13 + e34 + e23 + 1)
        * (outerVal p (e13 + e34 + e23) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p e23
            + outerVal p (e12 + e24 + e23)) :=
    add_nonneg (mul_nonneg o25 (by linarith)) (mul_nonneg o14 (by linarith))
  have v1 : 0 ≤ innerVal p e12
        * (outerVal p (e13 + e34 + e23) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p e34)
      + innerVal p (e12 + e13 + e23 + 1)
        * (1 - 2 * (p : ℝ)⁻¹ + innerVal p e12 + innerVal p e13 + innerVal p e23) :=
    add_nonneg (mul_nonneg i12 (by linarith)) (mul_nonneg i45 (by linarith))
  have v2 : 0 ≤ innerVal p e24
        * (outerVal p (e13 + e34 + e23) + (1 - 2 * (p : ℝ)⁻¹) + innerVal p e13)
      + innerVal p (e24 + e34 + e23 + 1)
        * (1 - 2 * (p : ℝ)⁻¹ + innerVal p e24 + innerVal p e34 + innerVal p e23) :=
    add_nonneg (mul_nonneg i24 (by linarith)) (mul_nonneg i15 (by linarith))
  have s3 : 0 ≤ outerVal p (e13 + e34 + e23) + innerVal p e13 + innerVal p e34 + innerVal p e23 := by
    linarith
  have c3 : (0 : ℝ) ≤ (1 - 3 * (p : ℝ)⁻¹) * (1 - 2 * (p : ℝ)⁻¹) := by
    rcases Nat.lt_or_ge p 3 with h3 | h3
    · have hp2 : p = 2 := by
        have := hp.1.two_le
        omega
      have hp2' : (p : ℝ) = 2 := by exact_mod_cast hp2
      rw [hp2']
      norm_num
    · have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
      have : 3 * (p : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpr]
        exact h3'
      exact mul_nonneg (by linarith) c2
  rw [add_mul, ← ENNReal.ofReal_mul s3, ← ENNReal.ofReal_mul' c2, ← ENNReal.ofReal_add v0 v1,
    ← ENNReal.ofReal_add (add_nonneg v0 v1) v2, ← ENNReal.ofReal_add (mul_nonneg s3 c2) c3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg v0 v1) v2) (add_nonneg (mul_nonneg s3 c2) c3)]
  congr 1
  -- the identity of real numbers: the 17 patterns are the 26 strata
  have key : ∀ {u v : ℝ}, u = v → (p : ℝ) ^ u = (p : ℝ) ^ v := fun hh ↦ by rw [hh]
  have h1p : (1 : ℝ) < p := one_lt_p p
  have d12 : (p : ℝ) ^ (e12 + 1) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow h1p h12)).ne'
  have d13 : (p : ℝ) ^ (e13 + 1) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow h1p h13)).ne'
  have d24 : (p : ℝ) ^ (e24 + 1) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow h1p h24)).ne'
  have d34 : (p : ℝ) ^ (e34 + 1) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow h1p h34)).ne'
  have d23 : (p : ℝ) ^ (e23 + 1) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow h1p h23)).ne'
  have d25 : (p : ℝ) ^ (-(e12 + e23 + e24) - 1) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow h1p h25)).ne'
  have d35 : (p : ℝ) ^ (-(e13 + e23 + e34) - 1) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow h1p h35)).ne'
  have d45 : (p : ℝ) ^ (e12 + e13 + e23 + 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow h1p h45)).ne'
  have d15 : (p : ℝ) ^ (e23 + e24 + e34 + 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow h1p h15)).ne'
  have d14 : (p : ℝ) ^ (-(e12 + e13 + e23 + e24 + e34) - 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow h1p h14)).ne'
  unfold amp5Finite
  simp only [allChan5, trees5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    kin5, innerVal, outerVal]
  rw [key (show (-(e12 + e24 + e23 + 1) : ℝ) = -(e12 + e23 + e24) - 1 by ring),
    key (show (-(e12 + e24 + e13 + e34 + e23 + 1 + 1) : ℝ)
      = -(e12 + e13 + e23 + e24 + e34) - 2 by ring),
    key (show (-(e13 + e34 + e23 + 1) : ℝ) = -(e13 + e23 + e34) - 1 by ring),
    key (show (e12 + e13 + e23 + 1 + 1 : ℝ) = e12 + e13 + e23 + 2 by ring),
    key (show (e24 + e34 + e23 + 1 + 1 : ℝ) = e23 + e24 + e34 + 2 by ring)]
  generalize (p : ℝ) ^ (e12 + 1) - 1 = D12 at d12 ⊢
  generalize (p : ℝ) ^ (e13 + 1) - 1 = D13 at d13 ⊢
  generalize (p : ℝ) ^ (e24 + 1) - 1 = D24 at d24 ⊢
  generalize (p : ℝ) ^ (e34 + 1) - 1 = D34 at d34 ⊢
  generalize (p : ℝ) ^ (e23 + 1) - 1 = D23 at d23 ⊢
  generalize (p : ℝ) ^ (-(e12 + e23 + e24) - 1) - 1 = D25 at d25 ⊢
  generalize (p : ℝ) ^ (-(e13 + e23 + e34) - 1) - 1 = D35 at d35 ⊢
  generalize (p : ℝ) ^ (e12 + e13 + e23 + 2) - 1 = D45 at d45 ⊢
  generalize (p : ℝ) ^ (e23 + e24 + e34 + 2) - 1 = D15 at d15 ⊢
  generalize (p : ℝ) ^ (-(e12 + e13 + e23 + e24 + e34) - 2) - 1 = D14 at d14 ⊢
  have hp0 : (p : ℝ) ≠ 0 := hpr.ne'
  field_simp
  ring

/-- The domain of `lintegral_fiveLeg` is not empty: at the five exponents `-1/2` every channel
exponent is `1/2`. -/
theorem lintegral_fiveLeg_half :
    ∫⁻ x, ∫⁻ y, fiveLeg p (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) x y ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (amp5Finite p (fun _ ↦ 1 / 2)) := by
  have hk : kin5 (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) = fun _ ↦ (1 / 2 : ℝ) := by
    funext c
    cases c <;> simp only [kin5] <;> norm_num
  have hpos : ∀ c : Chan5, 0 < kin5 (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) (-1 / 2) c := by
    intro c
    rw [hk]
    norm_num
  rw [lintegral_fiveLeg p hpos, hk]

/-! ## Part 8. The scaling of the measure -/

lemma p_zpow_ne_zero (n : ℤ) : (p : ℚ_[p]) ^ n ≠ 0 :=
  zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.1.ne_zero)

/-- Multiplication by a nonzero `c`, as an additive equivalence of `ℚ_p`. -/
def scaleEquiv (c : ℚ_[p]) (hc : c ≠ 0) : ℚ_[p] ≃+ ℚ_[p] where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ hc x
  right_inv x := mul_inv_cancel_left₀ hc x
  map_add' := mul_add c

/-- **G6-g1.** The image of the Haar measure under `x ↦ p ^ n * x` is `p ^ n` times it. -/
theorem map_zpow_mul_haarQp (n : ℤ) :
    (haarQp p).map (fun x ↦ (p : ℚ_[p]) ^ n * x) = ENNReal.ofReal ((p : ℝ) ^ n) • haarQp p := by
  have hc0 : (p : ℚ_[p]) ^ n ≠ 0 := p_zpow_ne_zero p n
  have hcont : Continuous (scaleEquiv p _ hc0) := continuous_const.mul continuous_id
  have hcont' : Continuous (scaleEquiv p _ hc0).symm := continuous_const.mul continuous_id
  have : ((haarQp p).map (scaleEquiv p _ hc0)).IsAddHaarMeasure :=
    (scaleEquiv p _ hc0).isAddHaarMeasure_map (haarQp p) hcont hcont'
  have huniq := Measure.addHaarMeasure_unique ((haarQp p).map (scaleEquiv p _ hc0)) (unitBall p)
  have hpre : (scaleEquiv p _ hc0) ⁻¹' (unitBall p : Set ℚ_[p]) = ball p 0 n := by
    ext x
    have hx : ‖(p : ℚ_[p]) ^ n * x‖ = (p : ℝ) ^ (-n) * ‖x‖ := by rw [norm_mul, norm_zpow_p]
    have hpos : (0 : ℝ) < (p : ℝ) ^ n := zpow_pos (p_pos p) n
    change (p : ℚ_[p]) ^ n * x ∈ Metric.closedBall (0 : ℚ_[p]) 1 ↔ x ∈ ball p 0 n
    rw [mem_closedBall_zero_iff, hx, zpow_neg, inv_mul_le_iff₀ hpos, mul_one]
    simp [ball]
  have hval : ((haarQp p).map (scaleEquiv p _ hc0)) (unitBall p) = ENNReal.ofReal ((p : ℝ) ^ n) := by
    rw [Measure.map_apply hcont.measurable (unitBall p).isCompact.measurableSet, hpre, haar_ball]
  rw [hval] at huniq
  exact huniq

/-- **G6-g1.** The scaling under the integral: `∫ f (p ^ n * x) = p ^ n * ∫ f`. -/
theorem lintegral_zpow_mul (n : ℤ) (f : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x, f ((p : ℚ_[p]) ^ n * x) ∂(haarQp p)
      = ENNReal.ofReal ((p : ℝ) ^ n) * ∫⁻ x, f x ∂(haarQp p) := by
  have h := lintegral_map_equiv f (Homeomorph.mulLeft₀ ((p : ℚ_[p]) ^ n) (p_zpow_ne_zero p n)).toMeasurableEquiv
    (μ := haarQp p)
  have hmap : (haarQp p).map (Homeomorph.mulLeft₀ ((p : ℚ_[p]) ^ n) (p_zpow_ne_zero p n)).toMeasurableEquiv
      = ENNReal.ofReal ((p : ℝ) ^ n) • haarQp p := map_zpow_mul_haarQp p n
  rw [hmap, lintegral_smul_measure] at h
  exact h.symm

/-! ## Part 9. Boxes of two and of three variables -/

/-- The iterated integral of a function of two variables over a box. -/
def box2 (A B : Set ℚ_[p]) (G : ℚ_[p] → ℚ_[p] → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in B, G x y ∂(haarQp p) ∂(haarQp p)

/-- The iterated integral of a function of three variables over a box. -/
def box3 (A B C : Set ℚ_[p]) (F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in B, ∫⁻ z in C, F x y z ∂(haarQp p) ∂(haarQp p) ∂(haarQp p)

/-- A function of two variables, measurable on the product. -/
abbrev Meas2 (G : ℚ_[p] → ℚ_[p] → ℝ≥0∞) : Prop := Measurable fun q : ℚ_[p] × ℚ_[p] ↦ G q.1 q.2

/-- A function of three variables, measurable on the product. -/
abbrev Meas3 (F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞) : Prop :=
  Measurable fun q : ℚ_[p] × ℚ_[p] × ℚ_[p] ↦ F q.1 q.2.1 q.2.2

lemma meas2_slice {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hG : Meas2 p G) (x : ℚ_[p]) : Measurable (G x) :=
  hG.comp measurable_prodMk_left

lemma meas2_inner {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hG : Meas2 p G) (B : Set ℚ_[p]) :
    Measurable fun x ↦ ∫⁻ y in B, G x y ∂(haarQp p) :=
  Measurable.lintegral_prod_right' (ν := (haarQp p).restrict B) hG

lemma meas3_slice {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) (x : ℚ_[p]) :
    Meas2 p (F x) :=
  hF.comp measurable_prodMk_left

lemma meas3_inner {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) (C : Set ℚ_[p]) :
    Meas2 p fun x y ↦ ∫⁻ z in C, F x y z ∂(haarQp p) := by
  have h : Measurable fun q : (ℚ_[p] × ℚ_[p]) × ℚ_[p] ↦ F q.1.1 q.1.2 q.2 :=
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact Measurable.lintegral_prod_right' (ν := (haarQp p).restrict C) h

lemma box2_congr {G G' : ℚ_[p] → ℚ_[p] → ℝ≥0∞} {A B : Set ℚ_[p]} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : ∀ x ∈ A, ∀ y ∈ B, G x y = G' x y) :
    box2 p A B G = box2 p A B G' :=
  setLIntegral_congr_fun hA fun x hx ↦ setLIntegral_congr_fun hB fun y hy ↦ h x hx y hy

lemma box3_congr {F F' : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} {A B C : Set ℚ_[p]}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, F x y z = F' x y z) :
    box3 p A B C F = box3 p A B C F' :=
  setLIntegral_congr_fun hA fun x hx ↦ setLIntegral_congr_fun hB fun y hy ↦
    setLIntegral_congr_fun hC fun z hz ↦ h x hx y hy z hz

lemma box2_union_left (G : ℚ_[p] → ℚ_[p] → ℝ≥0∞) {A₁ A₂ : Set ℚ_[p]} (hA₂ : MeasurableSet A₂)
    (hd : Disjoint A₁ A₂) (B : Set ℚ_[p]) :
    box2 p (A₁ ∪ A₂) B G = box2 p A₁ B G + box2 p A₂ B G :=
  lintegral_union hA₂ hd

lemma box2_union_right {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hG : Meas2 p G) (A : Set ℚ_[p])
    {B₁ B₂ : Set ℚ_[p]} (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    box2 p A (B₁ ∪ B₂) G = box2 p A B₁ G + box2 p A B₂ G := by
  unfold box2
  rw [← lintegral_add_left (meas2_inner p hG B₁)]
  exact lintegral_congr fun x ↦ lintegral_union hB₂ hd

lemma box3_union_left (F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞) {A₁ A₂ : Set ℚ_[p]}
    (hA₂ : MeasurableSet A₂) (hd : Disjoint A₁ A₂) (B C : Set ℚ_[p]) :
    box3 p (A₁ ∪ A₂) B C F = box3 p A₁ B C F + box3 p A₂ B C F :=
  lintegral_union hA₂ hd

lemma box3_union_mid {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) (A : Set ℚ_[p])
    {B₁ B₂ : Set ℚ_[p]} (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) (C : Set ℚ_[p]) :
    box3 p A (B₁ ∪ B₂) C F = box3 p A B₁ C F + box3 p A B₂ C F := by
  unfold box3
  rw [← lintegral_add_left (meas2_inner p (meas3_inner p hF C) B₁)]
  exact lintegral_congr fun x ↦ lintegral_union hB₂ hd

lemma box3_union_right {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) (A B : Set ℚ_[p])
    {C₁ C₂ : Set ℚ_[p]} (hC₂ : MeasurableSet C₂) (hd : Disjoint C₁ C₂) :
    box3 p A B (C₁ ∪ C₂) F = box3 p A B C₁ F + box3 p A B C₂ F := by
  unfold box3
  rw [← lintegral_add_left (meas2_inner p (meas3_inner p hF C₁) B)]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_add_left (meas2_slice p (meas3_inner p hF C₁) x)]
  exact lintegral_congr fun y ↦ lintegral_union hC₂ hd

/-- A box of two variables on which the function is a product. -/
lemma box2_factor {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} {g h : ℚ_[p] → ℝ≥0∞} {A B : Set ℚ_[p]}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hg : Measurable g) (hh : Measurable h)
    (hG : ∀ x ∈ A, ∀ y ∈ B, G x y = g x * h y) :
    box2 p A B G = (∫⁻ x in A, g x ∂(haarQp p)) * ∫⁻ y in B, h y ∂(haarQp p) := by
  rw [box2_congr p hA hB hG]
  unfold box2
  have h1 : ∀ x, ∫⁻ y in B, g x * h y ∂(haarQp p) = g x * ∫⁻ y in B, h y ∂(haarQp p) :=
    fun x ↦ lintegral_const_mul _ hh
  simp_rw [h1]
  exact lintegral_mul_const _ hg

/-- A box of three variables on which the first variable splits off. -/
lemma box3_factor_left {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} {g : ℚ_[p] → ℝ≥0∞}
    {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} {A B C : Set ℚ_[p]} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hg : Measurable g) (hG : Meas2 p G)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, F x y z = g x * G y z) :
    box3 p A B C F = (∫⁻ x in A, g x ∂(haarQp p)) * box2 p B C G := by
  rw [box3_congr p hA hB hC h]
  unfold box3 box2
  have h1 : ∀ x y, ∫⁻ z in C, g x * G y z ∂(haarQp p) = g x * ∫⁻ z in C, G y z ∂(haarQp p) :=
    fun x y ↦ lintegral_const_mul _ (meas2_slice p hG y)
  have h2 : ∀ x, ∫⁻ y in B, g x * ∫⁻ z in C, G y z ∂(haarQp p) ∂(haarQp p)
      = g x * ∫⁻ y in B, ∫⁻ z in C, G y z ∂(haarQp p) ∂(haarQp p) :=
    fun x ↦ lintegral_const_mul _ (meas2_inner p hG C)
  simp_rw [h1, h2]
  exact lintegral_mul_const _ hg

/-- A box of three variables on which the second variable splits off. -/
lemma box3_factor_mid {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} {g : ℚ_[p] → ℝ≥0∞}
    {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} {A B C : Set ℚ_[p]} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hg : Measurable g) (hG : Meas2 p G)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, F x y z = g y * G x z) :
    box3 p A B C F = (∫⁻ y in B, g y ∂(haarQp p)) * box2 p A C G := by
  rw [box3_congr p hA hB hC h]
  unfold box3 box2
  have h1 : ∀ x y, ∫⁻ z in C, g y * G x z ∂(haarQp p) = g y * ∫⁻ z in C, G x z ∂(haarQp p) :=
    fun x y ↦ lintegral_const_mul _ (meas2_slice p hG x)
  have h2 : ∀ x, ∫⁻ y in B, g y * ∫⁻ z in C, G x z ∂(haarQp p) ∂(haarQp p)
      = (∫⁻ y in B, g y ∂(haarQp p)) * ∫⁻ z in C, G x z ∂(haarQp p) :=
    fun x ↦ lintegral_mul_const _ hg
  simp_rw [h1, h2]
  exact lintegral_const_mul _ (meas2_inner p hG C)

/-- A box of three variables on which the third variable splits off. -/
lemma box3_factor_right {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} {g : ℚ_[p] → ℝ≥0∞}
    {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} {A B C : Set ℚ_[p]} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hg : Measurable g) (hG : Meas2 p G)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, F x y z = g z * G x y) :
    box3 p A B C F = (∫⁻ z in C, g z ∂(haarQp p)) * box2 p A B G := by
  rw [box3_congr p hA hB hC h]
  unfold box3 box2
  have h1 : ∀ x y, ∫⁻ z in C, g z * G x y ∂(haarQp p) = (∫⁻ z in C, g z ∂(haarQp p)) * G x y :=
    fun x y ↦ lintegral_mul_const _ hg
  have h2 : ∀ x, ∫⁻ y in B, (∫⁻ z in C, g z ∂(haarQp p)) * G x y ∂(haarQp p)
      = (∫⁻ z in C, g z ∂(haarQp p)) * ∫⁻ y in B, G x y ∂(haarQp p) :=
    fun x ↦ lintegral_const_mul _ (meas2_slice p hG x)
  simp_rw [h1, h2]
  exact lintegral_const_mul _ (meas2_inner p hG B)

/-- A finite constant leaves a box of three variables. -/
lemma box3_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (A B C : Set ℚ_[p])
    (F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞) :
    box3 p A B C (fun x y z ↦ c * F x y z) = c * box3 p A B C F := by
  unfold box3
  simp_rw [lintegral_const_mul' c _ hc]

/-- The product measure on triples of `p`-adic numbers. -/
abbrev haar3 : Measure (ℚ_[p] × ℚ_[p] × ℚ_[p]) := (haarQp p).prod ((haarQp p).prod (haarQp p))

/-- **Tonelli on a box**: the iterated integral is the integral over the product set. -/
lemma box3_eq_lintegral_prod {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F)
    (A B C : Set ℚ_[p]) :
    box3 p A B C F = ∫⁻ q in A ×ˢ B ×ˢ C, F q.1 q.2.1 q.2.2 ∂(haar3 p) := by
  unfold box3 haar3
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_prod _ (meas3_slice p hF x).aemeasurable]

/-- A decreasing sequence of sets with a null intersection: the integral over the first is the
sum of the integrals over the differences. -/
lemma lintegral_antitone_tsum {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞)
    (C : ℕ → Set α) (hC : ∀ n, MeasurableSet (C n)) (hanti : ∀ n, C (n + 1) ⊆ C n)
    (hnull : μ (⋂ n, C n) = 0) :
    ∫⁻ a in C 0, f a ∂μ = ∑' n, ∫⁻ a in C n \ C (n + 1), f a ∂μ := by
  have hanti' : Antitone C := antitone_nat_of_succ_le hanti
  have hset : C 0 = (⋃ n, C n \ C (n + 1)) ∪ ⋂ n, C n := by
    ext a
    constructor
    · intro ha
      by_cases hall : ∀ n, a ∈ C n
      · exact Or.inr (mem_iInter.mpr hall)
      · push Not at hall
        left
        classical
        have hn : a ∉ C (Nat.find hall) := Nat.find_spec hall
        have hn0 : Nat.find hall ≠ 0 := fun h0 ↦ hn (h0 ▸ ha)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hmem : a ∈ C m := by
          by_contra hcon
          exact Nat.find_min hall (by omega : m < Nat.find hall) hcon
        exact mem_iUnion.mpr ⟨m, hmem, by rw [← Nat.succ_eq_add_one, ← hm]; exact hn⟩
    · rintro (ha | ha)
      · obtain ⟨n, hn, -⟩ := mem_iUnion.mp ha
        exact hanti' (Nat.zero_le n) hn
      · exact mem_iInter.mp ha 0
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ C n \ C (n + 1)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun a hai haj ↦ hai.2 (hanti' (Nat.succ_le_of_lt hlt) haj.1)
  have hmeas : ∀ n, MeasurableSet (C n \ C (n + 1)) := fun n ↦ (hC n).diff (hC (n + 1))
  have hd2 : Disjoint (⋃ n, C n \ C (n + 1)) (⋂ n, C n) := by
    refine Set.disjoint_left.mpr fun a ha hb ↦ ?_
    obtain ⟨n, -, hn⟩ := mem_iUnion.mp ha
    exact hn (mem_iInter.mp hb (n + 1))
  calc ∫⁻ a in C 0, f a ∂μ
      = ∫⁻ a in (⋃ n, C n \ C (n + 1)) ∪ ⋂ n, C n, f a ∂μ := by rw [← hset]
    _ = ∑' n, ∫⁻ a in C n \ C (n + 1), f a ∂μ := by
      rw [lintegral_union (MeasurableSet.iInter hC) hd2, setLIntegral_measure_zero _ _ hnull,
        add_zero, lintegral_iUnion hmeas hdisj]

/-- A cube less a smaller cube is three boxes. -/
lemma cube_diff {α : Type*} {B B' : Set α} (h : B' ⊆ B) :
    B ×ˢ B ×ˢ B \ B' ×ˢ B' ×ˢ B'
      = (B \ B') ×ˢ B ×ˢ B ∪ B' ×ˢ (B \ B') ×ˢ B ∪ B' ×ˢ B' ×ˢ (B \ B') := by
  ext ⟨x, y, z⟩
  have hx := @h x
  have hy := @h y
  have hz := @h z
  simp only [Set.mem_sdiff, mem_prod, mem_union]
  tauto

/-- The integral over a cube less a smaller cube, as three boxes. -/
lemma lintegral_cube_diff {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) {B B' : Set ℚ_[p]}
    (hB : MeasurableSet B) (hB' : MeasurableSet B') (h : B' ⊆ B) :
    ∫⁻ q in B ×ˢ B ×ˢ B \ B' ×ˢ B' ×ˢ B', F q.1 q.2.1 q.2.2 ∂(haar3 p)
      = box3 p (B \ B') B B F + box3 p B' (B \ B') B F + box3 p B' B' (B \ B') F := by
  have hS : MeasurableSet (B \ B') := hB.diff hB'
  have hd1 : Disjoint ((B \ B') ×ˢ B ×ˢ B) (B' ×ˢ (B \ B') ×ˢ B) :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ h1.1.2 h2.1
  have hd2 : Disjoint ((B \ B') ×ˢ B ×ˢ B ∪ B' ×ˢ (B \ B') ×ˢ B) (B' ×ˢ B' ×ˢ (B \ B')) := by
    refine Set.disjoint_left.mpr fun q h1 h2 ↦ ?_
    rcases h1 with h1 | h1
    · exact h1.1.2 h2.1
    · exact h1.2.1.2 h2.2.1
  rw [cube_diff h, lintegral_union (hB'.prod (hB'.prod hS)) hd2,
    lintegral_union (hB'.prod (hS.prod hB)) hd1, box3_eq_lintegral_prod p hF,
    box3_eq_lintegral_prod p hF, box3_eq_lintegral_prod p hF]

/-- **The shells of a cube.** For a decreasing sequence of sets with a null intersection, the box
of the first is the sum over the shells, each shell three boxes. -/
lemma box3_antitone_tsum {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) (D : ℕ → Set ℚ_[p])
    (hD : ∀ n, MeasurableSet (D n)) (hanti : ∀ n, D (n + 1) ⊆ D n)
    (hnull : haarQp p (⋂ n, D n) = 0) :
    box3 p (D 0) (D 0) (D 0) F
      = ∑' n, (box3 p (D n \ D (n + 1)) (D n) (D n) F
          + box3 p (D (n + 1)) (D n \ D (n + 1)) (D n) F
          + box3 p (D (n + 1)) (D (n + 1)) (D n \ D (n + 1)) F) := by
  have hnull3 : haar3 p (⋂ n, D n ×ˢ D n ×ˢ D n) = 0 := by
    have hsub : (⋂ n, D n ×ˢ D n ×ˢ D n) ⊆ (⋂ n, D n) ×ˢ (univ : Set (ℚ_[p] × ℚ_[p])) := by
      intro q hq
      exact ⟨mem_iInter.mpr fun n ↦ (mem_iInter.mp hq n).1, mem_univ _⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hnull, zero_mul]
  rw [box3_eq_lintegral_prod p hF,
    lintegral_antitone_tsum (haar3 p) _ (fun n ↦ D n ×ˢ D n ×ˢ D n)
      (fun n ↦ (hD n).prod ((hD n).prod (hD n)))
      (fun n ↦ Set.prod_mono (hanti n) (Set.prod_mono (hanti n) (hanti n))) hnull3]
  exact tsum_congr fun n ↦ lintegral_cube_diff p hF (hD n) (hD (n + 1)) (hanti n)

/-- The dilation about `t` by `p ^ k`. -/
def dil (t : ℚ_[p]) (k : ℤ) (x : ℚ_[p]) : ℚ_[p] := t + (p : ℚ_[p]) ^ k * (x - t)

lemma continuous_dil (t : ℚ_[p]) (k : ℤ) : Continuous (dil p t k) := by
  unfold dil
  fun_prop

lemma dil_sub (t : ℚ_[p]) (k : ℤ) (x : ℚ_[p]) : dil p t k x - t = (p : ℚ_[p]) ^ k * (x - t) := by
  simp [dil]

lemma dil_sub_dil (t : ℚ_[p]) (k : ℤ) (x y : ℚ_[p]) :
    dil p t k x - dil p t k y = (p : ℚ_[p]) ^ k * (x - y) := by
  simp only [dil]
  ring

lemma norm_dil_sub (t : ℚ_[p]) (k : ℤ) (x : ℚ_[p]) :
    ‖dil p t k x - t‖ = (p : ℝ) ^ (-k) * ‖x - t‖ := by
  rw [dil_sub, norm_mul, norm_zpow_p]

lemma norm_le_zpow_iff (k m : ℤ) (a : ℝ) :
    (p : ℝ) ^ (-k) * a ≤ (p : ℝ) ^ m ↔ a ≤ (p : ℝ) ^ (m + k) := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := zpow_pos (p_pos p) k
  rw [zpow_neg, inv_mul_le_iff₀ hpos, zpow_add₀ (p_pos p).ne', mul_comm]

lemma dil_preimage_ball (t : ℚ_[p]) (k m : ℤ) : dil p t k ⁻¹' ball p t m = ball p t (m + k) := by
  ext x
  simp only [mem_preimage, ball, mem_ofPred_eq, norm_dil_sub]
  exact norm_le_zpow_iff p k m _

lemma dil_preimage_sphere (t : ℚ_[p]) (k m : ℤ) :
    dil p t k ⁻¹' sphere p t m = sphere p t (m + k) := by
  ext x
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := zpow_pos (p_pos p) k
  simp only [mem_preimage, sphere, mem_ofPred_eq, norm_dil_sub]
  rw [zpow_neg, inv_mul_eq_iff_eq_mul₀ hpos.ne', zpow_add₀ (p_pos p).ne', mul_comm]

/-- The scaling under the integral, about any centre. -/
lemma lintegral_dil (t : ℚ_[p]) (k : ℤ) (f : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x, f (dil p t k x) ∂(haarQp p) = ENNReal.ofReal ((p : ℝ) ^ k) * ∫⁻ x, f x ∂(haarQp p) := by
  have h1 := lintegral_add_left_eq_self (μ := haarQp p) (fun u ↦ f (t + (p : ℚ_[p]) ^ k * u)) (-t)
  have h2 := lintegral_zpow_mul p k (fun v ↦ f (t + v))
  have h3 := lintegral_add_left_eq_self (μ := haarQp p) f t
  calc ∫⁻ x, f (dil p t k x) ∂(haarQp p)
      = ∫⁻ x, f (t + (p : ℚ_[p]) ^ k * (-t + x)) ∂(haarQp p) := by
        refine lintegral_congr fun x ↦ ?_
        rw [dil, sub_eq_neg_add]
    _ = ∫⁻ u, f (t + (p : ℚ_[p]) ^ k * u) ∂(haarQp p) := h1
    _ = ENNReal.ofReal ((p : ℝ) ^ k) * ∫⁻ v, f (t + v) ∂(haarQp p) := h2
    _ = ENNReal.ofReal ((p : ℝ) ^ k) * ∫⁻ x, f x ∂(haarQp p) := by rw [h3]

/-- The scaling of an integral over a set. -/
lemma setLIntegral_dil (t : ℚ_[p]) (k : ℤ) {D : Set ℚ_[p]} (hD : MeasurableSet D)
    (f : ℚ_[p] → ℝ≥0∞) :
    ∫⁻ x in D, f x ∂(haarQp p)
      = ENNReal.ofReal ((p : ℝ) ^ (-k))
        * ∫⁻ x in dil p t k ⁻¹' D, f (dil p t k x) ∂(haarQp p) := by
  have hpre : MeasurableSet (dil p t k ⁻¹' D) := (continuous_dil p t k).measurable hD
  have hpos : (0 : ℝ) < (p : ℝ) ^ k := zpow_pos (p_pos p) k
  have hind : ∀ x, D.indicator f (dil p t k x)
      = (dil p t k ⁻¹' D).indicator (fun x ↦ f (dil p t k x)) x := fun x ↦ by
    by_cases hx : dil p t k x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ dil p t k ⁻¹' D from hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ dil p t k ⁻¹' D from hx)]
  have h := lintegral_dil p t k (D.indicator f)
  simp_rw [hind] at h
  rw [lintegral_indicator hpre, lintegral_indicator hD] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (zpow_nonneg (p_pos p).le _), zpow_neg,
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

/-- The scaling of a box of three variables. -/
lemma box3_dil (t : ℚ_[p]) (k : ℤ) {D₁ D₂ D₃ : Set ℚ_[p]} (h₁ : MeasurableSet D₁)
    (h₂ : MeasurableSet D₂) (h₃ : MeasurableSet D₃) (F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞) :
    box3 p D₁ D₂ D₃ F
      = ENNReal.ofReal ((p : ℝ) ^ (-k)) ^ 3
        * box3 p (dil p t k ⁻¹' D₁) (dil p t k ⁻¹' D₂) (dil p t k ⁻¹' D₃)
            (fun x y z ↦ F (dil p t k x) (dil p t k y) (dil p t k z)) := by
  have hc : ENNReal.ofReal ((p : ℝ) ^ (-k)) ≠ ∞ := ENNReal.ofReal_ne_top
  unfold box3
  have hz : ∀ x y, ∫⁻ z in D₃, F x y z ∂(haarQp p) = ENNReal.ofReal ((p : ℝ) ^ (-k))
      * ∫⁻ z in dil p t k ⁻¹' D₃, F x y (dil p t k z) ∂(haarQp p) :=
    fun x y ↦ setLIntegral_dil p t k h₃ _
  have hy : ∀ x, ∫⁻ y in D₂, ∫⁻ z in D₃, F x y z ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal ((p : ℝ) ^ (-k)) ^ 2 * ∫⁻ y in dil p t k ⁻¹' D₂,
          ∫⁻ z in dil p t k ⁻¹' D₃, F x (dil p t k y) (dil p t k z) ∂(haarQp p) ∂(haarQp p) := by
    intro x
    simp_rw [hz]
    rw [lintegral_const_mul' _ _ hc, setLIntegral_dil p t k h₂, ← mul_assoc, ← sq]
  simp_rw [hy]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc), setLIntegral_dil p t k h₁, ← mul_assoc,
    ← pow_succ]

/-- The factor of a shell: three variables and the degree `E`, at the dilation by `p ^ m`. -/
lemma zpow_rpow_shell (E : ℝ) (m : ℤ) :
    ((p : ℝ) ^ (-m)) ^ 3 * ((p : ℝ) ^ (-m)) ^ E = (p : ℝ) ^ (-(E + 3) * (m : ℝ)) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have h0 : (p : ℝ) ^ (-m) = (p : ℝ) ^ ((-m : ℤ) : ℝ) := (Real.rpow_intCast _ _).symm
  rw [h0, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le, ← Real.rpow_mul hpr.le,
    ← Real.rpow_add hpr]
  congr 1
  push_cast
  ring

/-- **The shells of a self-similar function.** For a function of degree `E` under the dilations
about `t`, and a decreasing sequence of sets that the dilations carry to one set, the box of the
first set is a series in the shell of the last. -/
lemma box3_shells_core (t : ℚ_[p]) {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) (E : ℝ)
    (hhom : ∀ (k : ℤ) (x y z : ℚ_[p]), F (dil p t k x) (dil p t k y) (dil p t k z)
        = ENNReal.ofReal (((p : ℝ) ^ (-k)) ^ E) * F x y z)
    (D : ℕ → Set ℚ_[p]) (hD : ∀ n, MeasurableSet (D n)) (hanti : ∀ n, D (n + 1) ⊆ D n)
    (hnull : haarQp p (⋂ n, D n) = 0) (κ : ℕ → ℤ) {X Y V : Set ℚ_[p]}
    (hX : ∀ n, dil p t (κ n) ⁻¹' D n = X) (hY : ∀ n, dil p t (κ n) ⁻¹' D (n + 1) = Y)
    (hV : ∀ n, dil p t (κ n) ⁻¹' (D n \ D (n + 1)) = V) :
    box3 p (D 0) (D 0) (D 0) F
      = ∑' n, ENNReal.ofReal ((p : ℝ) ^ (-(E + 3) * (κ n : ℝ)))
          * (box3 p V X X F + box3 p Y V X F + box3 p Y Y V F) := by
  rw [box3_antitone_tsum p hF D hD hanti hnull]
  refine tsum_congr fun n ↦ ?_
  have hS : MeasurableSet (D n \ D (n + 1)) := (hD n).diff (hD (n + 1))
  have key : ∀ {D₁ D₂ D₃ : Set ℚ_[p]}, MeasurableSet D₁ → MeasurableSet D₂ → MeasurableSet D₃ →
      box3 p D₁ D₂ D₃ F = ENNReal.ofReal ((p : ℝ) ^ (-(E + 3) * (κ n : ℝ)))
        * box3 p (dil p t (κ n) ⁻¹' D₁) (dil p t (κ n) ⁻¹' D₂) (dil p t (κ n) ⁻¹' D₃) F := by
    intro D₁ D₂ D₃ h₁ h₂ h₃
    have hfun : (fun x y z ↦ F (dil p t (κ n) x) (dil p t (κ n) y) (dil p t (κ n) z))
        = fun x y z ↦ ENNReal.ofReal (((p : ℝ) ^ (-(κ n))) ^ E) * F x y z := by
      funext x y z
      exact hhom (κ n) x y z
    rw [box3_dil p t (κ n) h₁ h₂ h₃, hfun, box3_const_mul p ENNReal.ofReal_ne_top, ← mul_assoc,
      ← zpow_rpow_shell, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  rw [key hS (hD n) (hD n), key (hD (n + 1)) hS (hD n), key (hD (n + 1)) (hD (n + 1)) hS, hX, hY,
    hV]
  ring

/-- A point at distance at most `p ^ (-1 - n)` from `t` for every `n` is `t`. -/
lemma eq_of_forall_norm_le {t x : ℚ_[p]} (h : ∀ n : ℕ, ‖x - t‖ ≤ (p : ℝ) ^ (-1 - (n : ℤ))) :
    x = t := by
  by_contra hne
  have hpos : 0 < ‖x - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpr : (0 : ℝ) < p := p_pos p
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ (one_lt_p p))
  have h1 : (p : ℝ) ^ (-1 - (n : ℤ)) ≤ ((p : ℝ)⁻¹) ^ n := by
    rw [show (-1 - (n : ℤ)) = -(n : ℤ) + (-1) by ring, zpow_add₀ hpr.ne', zpow_neg, zpow_natCast,
      inv_pow, zpow_neg_one]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_lt_p p).le)
  exact absurd (lt_of_le_of_lt ((h n).trans h1) hn) (lt_irrefl _)

/-- **G6-g2, the shells inside the unit ball.** A function of degree `E > -3` under the dilations
about `t`: its box over the open unit ball is `1 / (p ^ (E + 3) - 1)` times the shell where the
largest of the three distances is one. -/
theorem box3_shells_inner (t : ℚ_[p]) {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F)
    {E : ℝ} (hE : 0 < E + 3)
    (hhom : ∀ (k : ℤ) (x y z : ℚ_[p]), F (dil p t k x) (dil p t k y) (dil p t k z)
        = ENNReal.ofReal (((p : ℝ) ^ (-k)) ^ E) * F x y z) :
    box3 p (ball p t (-1)) (ball p t (-1)) (ball p t (-1)) F
      = ENNReal.ofReal (1 / ((p : ℝ) ^ (E + 3) - 1))
        * (box3 p (sphere p t 0) (ball p t 0) (ball p t 0) F
          + box3 p (ball p t (-1)) (sphere p t 0) (ball p t 0) F
          + box3 p (ball p t (-1)) (ball p t (-1)) (sphere p t 0) F) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hanti : ∀ n : ℕ, ball p t (-1 - ((n + 1 : ℕ) : ℤ)) ⊆ ball p t (-1 - (n : ℤ)) := fun n x hx ↦
    le_trans hx (zpow_le_zpow_right₀ (one_lt_p p).le (by push_cast; omega))
  have hnull : haarQp p (⋂ n : ℕ, ball p t (-1 - (n : ℤ))) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (haar_singleton p t)
    exact eq_of_forall_norm_le p fun n ↦ mem_iInter.mp hx n
  have h := box3_shells_core p t hF E hhom (fun n : ℕ ↦ ball p t (-1 - (n : ℤ)))
    (fun n ↦ measurableSet_ball p t _) hanti hnull (fun n : ℕ ↦ (n : ℤ) + 1)
    (X := ball p t 0) (Y := ball p t (-1)) (V := sphere p t 0)
    (fun n ↦ by rw [dil_preimage_ball]; congr 1; ring)
    (fun n ↦ by rw [dil_preimage_ball]; congr 1; push_cast; ring)
    (fun n ↦ by
      rw [preimage_sdiff, dil_preimage_ball, dil_preimage_ball, sphere_eq_diff]
      congr 2 <;> (push_cast; ring))
  simp only [Nat.cast_zero, sub_zero] at h
  rw [h, ENNReal.tsum_mul_right]
  congr 1
  have hP : 1 < (p : ℝ) ^ (E + 3) := Real.one_lt_rpow (one_lt_p p) hE
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((p : ℝ) ^ (-(E + 3) * (((n : ℤ) + 1 : ℤ) : ℝ)))
      = ENNReal.ofReal (1 * (((p : ℝ) ^ (E + 3))⁻¹) ^ (n + 1)) := by
    intro n
    congr 1
    rw [one_mul, ← Real.rpow_neg hpr.le, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le]
    congr 1
  simp_rw [hterm]
  rw [tsum_ofReal_geometric zero_le_one (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hP),
    one_mul, inv_div_one_sub_inv hP]

/-- **G6-g2, the shells outside the unit ball.** A function of degree `E < -3`: its box over the
complement of the closed unit ball is `1 / (p ^ (-(E + 3)) - 1)` times the shell where the least of
the three distances is one. -/
theorem box3_shells_outer (t : ℚ_[p]) {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F)
    {E : ℝ} (hE : E + 3 < 0)
    (hhom : ∀ (k : ℤ) (x y z : ℚ_[p]), F (dil p t k x) (dil p t k y) (dil p t k z)
        = ENNReal.ofReal (((p : ℝ) ^ (-k)) ^ E) * F x y z) :
    box3 p (ball p t 0)ᶜ (ball p t 0)ᶜ (ball p t 0)ᶜ F
      = ENNReal.ofReal (1 / ((p : ℝ) ^ (-(E + 3)) - 1))
        * (box3 p (sphere p t 0) (ball p t (-1))ᶜ (ball p t (-1))ᶜ F
          + box3 p (ball p t 0)ᶜ (sphere p t 0) (ball p t (-1))ᶜ F
          + box3 p (ball p t 0)ᶜ (ball p t 0)ᶜ (sphere p t 0) F) := by
  have hpr : (0 : ℝ) < p := p_pos p
  have hanti : ∀ n : ℕ, (ball p t ((n + 1 : ℕ) : ℤ))ᶜ ⊆ (ball p t (n : ℤ))ᶜ := fun n ↦
    compl_subset_compl.mpr fun x hx ↦
      le_trans hx (zpow_le_zpow_right₀ (one_lt_p p).le (by push_cast; omega))
  have hnull : haarQp p (⋂ n : ℕ, (ball p t (n : ℤ))ᶜ) = 0 := by
    have hempty : (⋂ n : ℕ, (ball p t (n : ℤ))ᶜ) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x - t‖ (one_lt_p p)
      refine mem_iInter.mp hx n ?_
      simp only [ball, mem_ofPred_eq, zpow_natCast]
      exact hn.le
    rw [hempty, measure_empty]
  have h := box3_shells_core p t hF E hhom (fun n : ℕ ↦ (ball p t (n : ℤ))ᶜ)
    (fun n ↦ (measurableSet_ball p t _).compl) hanti hnull (fun n : ℕ ↦ -((n : ℤ) + 1))
    (X := (ball p t (-1))ᶜ) (Y := (ball p t 0)ᶜ) (V := sphere p t 0)
    (fun n ↦ by rw [preimage_compl, dil_preimage_ball]; congr 2; ring)
    (fun n ↦ by rw [preimage_compl, dil_preimage_ball]; congr 2; push_cast; ring)
    (fun n ↦ by
      rw [preimage_sdiff, preimage_compl, preimage_compl, dil_preimage_ball, dil_preimage_ball,
        sphere_eq_diff]
      ext x
      simp only [Set.mem_sdiff, mem_compl_iff, not_not]
      rw [show ((n : ℤ) + -((n : ℤ) + 1)) = 0 - 1 by ring,
        show (((n + 1 : ℕ) : ℤ) + -((n : ℤ) + 1)) = 0 by push_cast; ring]
      tauto)
  simp only [Nat.cast_zero] at h
  rw [h, ENNReal.tsum_mul_right]
  congr 1
  have hP : 1 < (p : ℝ) ^ (-(E + 3)) := Real.one_lt_rpow (one_lt_p p) (by linarith)
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((p : ℝ) ^ (-(E + 3) * ((-((n : ℤ) + 1) : ℤ) : ℝ)))
      = ENNReal.ofReal (1 * (((p : ℝ) ^ (-(E + 3)))⁻¹) ^ (n + 1)) := by
    intro n
    congr 1
    rw [one_mul, ← Real.rpow_neg hpr.le, ← Real.rpow_natCast, ← Real.rpow_mul hpr.le]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_ofReal_geometric zero_le_one (inv_nonneg.mpr (by positivity)) (inv_lt_one_of_one_lt₀ hP),
    one_mul, inv_div_one_sub_inv hP]

/-! ## Part 10. Powers of distances, the classes modulo `p`, and the free variables -/

/-- A power of the distance to a centre. -/
def pw (t : ℚ_[p]) (α : ℝ) (x : ℚ_[p]) : ℝ≥0∞ := ‖x - t‖ₑ ^ α

/-- Two factors of one variable each, and the power of the distance between the two. -/
def duoF (f g : ℚ_[p] → ℝ≥0∞) (β : ℝ) (x y : ℚ_[p]) : ℝ≥0∞ := f x * g y * ‖x - y‖ₑ ^ β

/-- Three factors of one variable each, and the powers of the three distances between them. -/
def triF (f₁ f₂ f₃ : ℚ_[p] → ℝ≥0∞) (β₁₂ β₁₃ β₂₃ : ℝ) (x y z : ℚ_[p]) : ℝ≥0∞ :=
  f₁ x * f₂ y * f₃ z * ‖x - y‖ₑ ^ β₁₂ * ‖x - z‖ₑ ^ β₁₃ * ‖y - z‖ₑ ^ β₂₃

lemma measurable_pw (t : ℚ_[p]) (α : ℝ) : Measurable (pw p t α) := by
  unfold pw
  fun_prop

lemma meas2_duoF {f g : ℚ_[p] → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (β : ℝ) :
    Meas2 p (duoF p f g β) := by
  unfold Meas2 duoF
  fun_prop

lemma meas3_triF {f₁ f₂ f₃ : ℚ_[p] → ℝ≥0∞} (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (β₁₂ β₁₃ β₂₃ : ℝ) : Meas3 p (triF p f₁ f₂ f₃ β₁₂ β₁₃ β₂₃) := by
  unfold Meas3 triF
  fun_prop

/-- `innerVal` in `[0, ∞]`. -/
def ivE (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (innerVal p s)

/-- `outerVal` in `[0, ∞]`. -/
def ovE (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (outerVal p s)

/-- The measure of the unit ball less `k` of its classes modulo `p`, in `[0, ∞]`. -/
def frE (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 - (k : ℝ) * (p : ℝ)⁻¹)

/-- The unit ball less two classes, then less a third: `(1 - 2 / p)(1 - 3 / p)`, in `[0, ∞]`. -/
def f23E : ℝ≥0∞ := ENNReal.ofReal ((1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹))

/-- The unit ball less two classes, a third and a fourth: `(1 - 2 / p)(1 - 3 / p)(1 - 4 / p)`,
in `[0, ∞]`. -/
def f234E : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹) * (1 - 4 * (p : ℝ)⁻¹))

/-- The cluster of three points inside the unit ball, in `[0, ∞]`. -/
def J2E (α β γ : ℝ) : ℝ≥0∞ := ivE p (α + β + γ + 1) * (frE p 2 + ivE p α + ivE p β + ivE p γ)

/-- The cluster of three points outside the unit ball, in `[0, ∞]`. -/
def K2E (a b γ : ℝ) : ℝ≥0∞ :=
  ovE p (a + b + γ + 1) * (frE p 2 + ovE p (a + γ) + ovE p (b + γ) + ivE p γ)

/-- The cluster of four points inside the unit ball, in `[0, ∞]`. -/
def J3E (α₁ α₂ α₃ β₁₂ β₁₃ β₂₃ : ℝ) : ℝ≥0∞ :=
  ivE p (α₁ + α₂ + α₃ + β₁₂ + β₁₃ + β₂₃ + 2)
    * (f23E p + frE p 2 * (ivE p β₁₂ + ivE p β₁₃ + ivE p β₂₃)
      + ivE p α₁ * (frE p 2 + ivE p β₂₃) + ivE p α₂ * (frE p 2 + ivE p β₁₃)
      + ivE p α₃ * (frE p 2 + ivE p β₁₂)
      + J2E p α₂ α₃ β₂₃ + J2E p α₁ α₃ β₁₃ + J2E p α₁ α₂ β₁₂ + J2E p β₁₂ β₁₃ β₂₃)

/-- The cluster of four points outside the unit ball, in `[0, ∞]`. -/
def K3E (a₁ a₂ a₃ β₁₂ β₁₃ β₂₃ : ℝ) : ℝ≥0∞ :=
  ovE p (a₁ + a₂ + a₃ + β₁₂ + β₁₃ + β₂₃ + 2)
    * (f23E p + frE p 2 * (ivE p β₁₂ + ivE p β₁₃ + ivE p β₂₃)
      + ovE p (a₁ + β₁₂ + β₁₃) * (frE p 2 + ivE p β₂₃)
      + ovE p (a₂ + β₁₂ + β₂₃) * (frE p 2 + ivE p β₁₃)
      + ovE p (a₃ + β₁₃ + β₂₃) * (frE p 2 + ivE p β₁₂)
      + K2E p (a₂ + β₁₂) (a₃ + β₁₃) β₂₃ + K2E p (a₁ + β₁₂) (a₃ + β₂₃) β₁₃
      + K2E p (a₁ + β₁₃) (a₂ + β₂₃) β₁₂ + J2E p β₁₂ β₁₃ β₂₃)

omit hp in
lemma frE_two : frE p 2 = ENNReal.ofReal (1 - 2 * (p : ℝ)⁻¹) := by
  simp [frE]

/-- `(1 - 2 / p)(1 - 3 / p) ≥ 0` at every prime: the first factor is zero at `p = 2`. -/
lemma f23_nonneg : (0 : ℝ) ≤ (1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · have hp2 : p = 2 := by
      have := hp.1.two_le
      omega
    have hp2' : (p : ℝ) = 2 := by exact_mod_cast hp2
    rw [hp2']
    norm_num
  · have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
    have h1 : 3 * (p : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpr]
      exact h3'
    exact mul_nonneg (one_sub_two_inv_nonneg p) (by linarith)

/-- `(1 - 2 / p)(1 - 3 / p)(1 - 4 / p) ≥ 0` at every prime: zero at `p = 2` and at `p = 3`. -/
lemma f234_nonneg :
    (0 : ℝ) ≤ (1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹) * (1 - 4 * (p : ℝ)⁻¹) := by
  have hpr : (0 : ℝ) < p := p_pos p
  rcases Nat.lt_or_ge p 4 with h4 | h4
  · have h23 : p = 2 ∨ p = 3 := by
      have := hp.1.two_le
      omega
    rcases h23 with h | h
    · have h' : (p : ℝ) = 2 := by exact_mod_cast h
      rw [h']
      norm_num
    · have h' : (p : ℝ) = 3 := by exact_mod_cast h
      rw [h']
      norm_num
  · have h4' : (4 : ℝ) ≤ p := by exact_mod_cast h4
    have h1 : 4 * (p : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpr]
      exact h4'
    exact mul_nonneg (f23_nonneg p) (by linarith)

lemma frE_two_three : frE p 2 * frE p 3 = f23E p := by
  rw [frE, frE, f23E, ← ENNReal.ofReal_mul (by
    have := one_sub_two_inv_nonneg p
    push_cast
    linarith)]
  push_cast
  rfl

lemma frE_two_three_four : frE p 2 * frE p 3 * frE p 4 = f234E p := by
  rw [frE_two_three, f23E, frE, f234E, ← ENNReal.ofReal_mul (f23_nonneg p)]
  push_cast
  rfl

lemma lintegral_pw_inner (t : ℚ_[p]) {s : ℝ} (hs : 0 < s + 1) :
    ∫⁻ x in innerSet p t, pw p t s x ∂(haarQp p) = ivE p s :=
  lintegral_innerSet p t s hs

lemma lintegral_pw_outer (t : ℚ_[p]) {s : ℝ} (hs : s + 1 < 0) :
    ∫⁻ x in outerSet p t, pw p t s x ∂(haarQp p) = ovE p s :=
  lintegral_outerSet p t s hs

/-- The cluster of three points inside the unit ball, as a box. -/
lemma box2_inner_cluster (t : ℚ_[p]) {α β γ : ℝ} (hα : 0 < α + 1) (hβ : 0 < β + 1)
    (hγ : 0 < γ + 1) (hX : 0 < α + β + γ + 2) :
    box2 p (innerSet p t) (innerSet p t) (duoF p (pw p t α) (pw p t β) γ) = J2E p α β γ := by
  have h := lintegral_cluster_inner p t hα hβ hγ hX
  have hin : ∀ x, ∫⁻ y in innerSet p t, duoF p (pw p t α) (pw p t β) γ x y ∂(haarQp p)
      = ‖x - t‖ₑ ^ α * ∫⁻ y in innerSet p t, duoPow p t x β γ y ∂(haarQp p) := by
    intro x
    rw [← lintegral_const_mul _ (by unfold duoPow; fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    simp only [duoF, pw, duoPow]
    rw [enorm_sub_rev x y, mul_assoc]
  unfold box2
  simp_rw [hin]
  rw [h, J2E, ivE, ivE, ivE, ivE, frE_two,
    ENNReal.ofReal_mul (innerVal_nonneg p (by linarith)),
    ENNReal.ofReal_add (by
      have := one_sub_two_inv_nonneg p
      have := innerVal_nonneg p hα
      have := innerVal_nonneg p hβ
      linarith) (innerVal_nonneg p hγ),
    ENNReal.ofReal_add (by
      have := one_sub_two_inv_nonneg p
      have := innerVal_nonneg p hα
      linarith) (innerVal_nonneg p hβ),
    ENNReal.ofReal_add (one_sub_two_inv_nonneg p) (innerVal_nonneg p hα)]

/-- The cluster of three points outside the unit ball, as a box. -/
lemma box2_outer_cluster (t : ℚ_[p]) {a b γ : ℝ} (hγ : 0 < γ + 1) (ha : a + γ + 1 < 0)
    (hb : b + γ + 1 < 0) (hX : a + b + γ + 2 < 0) :
    box2 p (outerSet p t) (outerSet p t) (duoF p (pw p t a) (pw p t b) γ) = K2E p a b γ := by
  have h := lintegral_cluster_outer p t hγ ha hb hX
  have hin : ∀ x, ∫⁻ y in outerSet p t, duoF p (pw p t a) (pw p t b) γ x y ∂(haarQp p)
      = ‖x - t‖ₑ ^ a * ∫⁻ y in outerSet p t, duoPow p t x b γ y ∂(haarQp p) := by
    intro x
    rw [← lintegral_const_mul _ (by unfold duoPow; fun_prop)]
    refine lintegral_congr fun y ↦ ?_
    simp only [duoF, pw, duoPow]
    rw [enorm_sub_rev x y, mul_assoc]
  unfold box2
  simp_rw [hin]
  rw [h, K2E, ovE, ovE, ovE, ivE, frE_two,
    ENNReal.ofReal_mul (outerVal_nonneg p (by linarith)),
    ENNReal.ofReal_add (by
      have := one_sub_two_inv_nonneg p
      have := outerVal_nonneg p (s := a + γ) (by linarith)
      have := outerVal_nonneg p (s := b + γ) (by linarith)
      linarith) (innerVal_nonneg p hγ),
    ENNReal.ofReal_add (by
      have := one_sub_two_inv_nonneg p
      have := outerVal_nonneg p (s := a + γ) (by linarith)
      linarith) (outerVal_nonneg p (by linarith)),
    ENNReal.ofReal_add (one_sub_two_inv_nonneg p) (outerVal_nonneg p (by linarith))]

/-- A power of a norm equal to one. -/
lemma enorm_rpow_of_norm_one {x : ℚ_[p]} (h : ‖x‖ = 1) (s : ℝ) : ‖x‖ₑ ^ s = 1 := by
  rw [enorm_rpow_eq p one_pos h, Real.one_rpow, ENNReal.ofReal_one]

lemma haar_innerSet (t : ℚ_[p]) : haarQp p (innerSet p t) = ENNReal.ofReal ((p : ℝ)⁻¹) := by
  rw [innerSet_eq_ball, haar_ball, zpow_neg_one]

/-- A measurable union of classes modulo `p` inside one unit ball, of measure `1 - k / p`:
the unit ball less `k` of its `p` classes. -/
structure ClassSet (k : ℕ) (W : Set ℚ_[p]) : Prop where
  /-- The set is measurable. -/
  meas : MeasurableSet W
  /-- The set holds the class of each of its points. -/
  closed : ∀ x ∈ W, innerSet p x ⊆ W
  /-- The set lies in one unit ball. -/
  diam : ∀ x ∈ W, ∀ y ∈ W, ‖x - y‖ ≤ 1
  /-- The set has measure `1 - k / p`. -/
  vol : haarQp p W = frE p k

lemma ClassSet.norm_eq_one {k : ℕ} {W : Set ℚ_[p]} (h : ClassSet p k W) {x y : ℚ_[p]}
    (hx : x ∈ W) (hy : y ∈ W \ innerSet p x) : ‖y - x‖ = 1 :=
  le_antisymm (h.diam y hy.1 x hx) (not_lt.mp hy.2)

/-- A set of classes less the class of one of its points. -/
lemma ClassSet.diff {k : ℕ} {W : Set ℚ_[p]} (h : ClassSet p k W) {x : ℚ_[p]} (hx : x ∈ W) :
    ClassSet p (k + 1) (W \ innerSet p x) where
  meas := h.meas.diff (measurableSet_innerSet p x)
  closed := by
    intro y hy z hz
    refine ⟨h.closed y hy.1 hz, fun hzx ↦ hy.2 ?_⟩
    have hz' : ‖z - y‖ < 1 := hz
    have hzx' : ‖z - x‖ < 1 := hzx
    have h1 : ‖y - x‖ ≤ max ‖y - z‖ ‖z - x‖ := by
      have h2 := Padic.nonarchimedean (y - z) (z - x)
      rwa [sub_add_sub_cancel] at h2
    rw [norm_sub_rev y z] at h1
    exact lt_of_le_of_lt h1 (max_lt hz' hzx')
  diam := fun y hy z hz ↦ h.diam y hy.1 z hz.1
  vol := by
    rw [measure_sdiff (h.closed x hx) (measurableSet_innerSet p x).nullMeasurableSet
      (by rw [haar_innerSet]; exact ENNReal.ofReal_ne_top), h.vol, haar_innerSet, frE, frE,
      ← ENNReal.ofReal_sub _ (inv_nonneg.mpr (p_pos p).le)]
    congr 1
    push_cast
    ring

/-- The unit sphere about `t` is the unit ball less one class. -/
lemma classSet_sphere (t : ℚ_[p]) : ClassSet p 1 (sphere p t 0) where
  meas := measurableSet_sphere p t 0
  closed := by
    intro x hx y hy
    have hx' : ‖x - t‖ = 1 := by simpa [sphere] using hx
    have hy' : ‖y - x‖ < 1 := hy
    have h1 : ‖y - t‖ = ‖x - t‖ := norm_sub_of_near p (by rw [hx']; exact hy')
    simp only [sphere, mem_ofPred_eq, zpow_zero]
    rw [h1, hx']
  diam := by
    intro x hx y hy
    have hx' : ‖x - t‖ = 1 := by simpa [sphere] using hx
    have hy' : ‖y - t‖ = 1 := by simpa [sphere] using hy
    have h2 := Padic.nonarchimedean (x - t) (t - y)
    rw [sub_add_sub_cancel, norm_sub_rev t y, hx', hy', max_self] at h2
    exact h2
  vol := by
    rw [haar_sphere, frE]
    congr 1
    simp

/-- The rest of the unit ball, off the classes of `0` and `1`, is the unit ball less two
classes. -/
lemma classSet_restSet : ClassSet p 2 (restSet p) where
  meas := measurableSet_restSet p
  closed := by
    intro x hx y hy
    have hy' : ‖y - x‖ < 1 := hy
    have hx0 : ‖x - 0‖ = 1 := hx.1
    have hx1 : ‖x - 1‖ = 1 := hx.2
    exact ⟨by rw [norm_sub_of_near p (by rw [hx0]; exact hy'), hx0],
      by rw [norm_sub_of_near p (by rw [hx1]; exact hy'), hx1]⟩
  diam := by
    intro x hx y hy
    have hx0 : ‖x - 0‖ = 1 := hx.1
    have hy0 : ‖y - 0‖ = 1 := hy.1
    have h2 := Padic.nonarchimedean (x - 0) (0 - y)
    rw [sub_add_sub_cancel, norm_sub_rev 0 y, hx0, hy0, max_self] at h2
    exact h2
  vol := by rw [haar_restSet, frE_two]

/-- One free variable in a set of classes. -/
lemma lintegral_one_classSet {k : ℕ} {W : Set ℚ_[p]} (h : ClassSet p k W) {f : ℚ_[p] → ℝ≥0∞}
    (hf : ∀ x ∈ W, f x = 1) : ∫⁻ x in W, f x ∂(haarQp p) = frE p k := by
  rw [setLIntegral_congr_fun (g := fun _ ↦ (1 : ℝ≥0∞)) h.meas fun x hx ↦ hf x hx,
    setLIntegral_const, one_mul, h.vol]

/-- A power of the distance to a point of a set of classes, over the set. -/
lemma lintegral_pair_classSet {k : ℕ} {W : Set ℚ_[p]} (h : ClassSet p k W) {y : ℚ_[p]}
    (hy : y ∈ W) {β : ℝ} (hβ : 0 < β + 1) :
    ∫⁻ z in W, ‖y - z‖ₑ ^ β ∂(haarQp p) = ivE p β + frE p (k + 1) := by
  rw [lintegral_split p _ (h.closed y hy) (measurableSet_innerSet p y)]
  congr 1
  · rw [ivE, ← lintegral_innerSet p y β hβ]
    exact setLIntegral_congr_fun (measurableSet_innerSet p y) fun z _ ↦ by
      simp only [enorm_sub_rev y z]
  · exact lintegral_one_classSet p (h.diff p hy) fun z hz ↦ by
      rw [enorm_sub_rev]
      exact enorm_rpow_of_norm_one p (h.norm_eq_one p hy hz) β

/-- **Two free variables in a set of classes.** -/
theorem box2_classSet {k : ℕ} {W : Set ℚ_[p]} (h : ClassSet p k W) {f g : ℚ_[p] → ℝ≥0∞}
    (hf : ∀ x ∈ W, f x = 1) (hg : ∀ x ∈ W, g x = 1) {β : ℝ} (hβ : 0 < β + 1) :
    box2 p W W (duoF p f g β) = frE p k * (ivE p β + frE p (k + 1)) := by
  have key : ∀ y ∈ W, ∫⁻ z in W, duoF p f g β y z ∂(haarQp p) = ivE p β + frE p (k + 1) := by
    intro y hy
    rw [← lintegral_pair_classSet p h hy hβ]
    exact setLIntegral_congr_fun h.meas fun z hz ↦ by
      simp only [duoF, hf y hy, hg z hz, one_mul]
  unfold box2
  rw [setLIntegral_congr_fun h.meas key, setLIntegral_const, h.vol, mul_comm]

/-- **Three free variables in a set of classes.** -/
theorem box3_classSet {k : ℕ} {W : Set ℚ_[p]} (h : ClassSet p k W) {f₁ f₂ f₃ : ℚ_[p] → ℝ≥0∞}
    (hf₁ : ∀ x ∈ W, f₁ x = 1) (hf₂ : ∀ x ∈ W, f₂ x = 1) (hf₃ : ∀ x ∈ W, f₃ x = 1)
    {β₁₂ β₁₃ β₂₃ : ℝ} (h12 : 0 < β₁₂ + 1) (h13 : 0 < β₁₃ + 1) (h23 : 0 < β₂₃ + 1)
    (hT : 0 < β₁₂ + β₁₃ + β₂₃ + 2) :
    box3 p W W W (triF p f₁ f₂ f₃ β₁₂ β₁₃ β₂₃)
      = frE p k * (J2E p β₁₂ β₁₃ β₂₃ + frE p (k + 1) * (ivE p β₁₂ + ivE p β₁₃)
          + frE p (k + 1) * (ivE p β₂₃ + frE p (k + 2))) := by
  have key : ∀ x ∈ W, box2 p W W (triF p f₁ f₂ f₃ β₁₂ β₁₃ β₂₃ x)
      = J2E p β₁₂ β₁₃ β₂₃ + frE p (k + 1) * (ivE p β₁₂ + ivE p β₁₃)
          + frE p (k + 1) * (ivE p β₂₃ + frE p (k + 2)) := by
    intro x hx
    have hN : MeasurableSet (innerSet p x) := measurableSet_innerSet p x
    have hW' : ClassSet p (k + 1) (W \ innerSet p x) := h.diff p hx
    have hWeq : W = innerSet p x ∪ W \ innerSet p x := (union_sdiff_cancel (h.closed x hx)).symm
    have hd : Disjoint (innerSet p x) (W \ innerSet p x) := disjoint_sdiff_right
    have hG : Meas2 p (duoF p (pw p x β₁₂) (pw p x β₁₃) β₂₃) :=
      meas2_duoF p (measurable_pw p x _) (measurable_pw p x _) _
    have hcongr : box2 p W W (triF p f₁ f₂ f₃ β₁₂ β₁₃ β₂₃ x)
        = box2 p W W (duoF p (pw p x β₁₂) (pw p x β₁₃) β₂₃) :=
      box2_congr p h.meas h.meas fun y hy z hz ↦ by
        simp only [triF, duoF, pw, hf₁ x hx, hf₂ y hy, hf₃ z hz, one_mul]
        rw [enorm_sub_rev x y, enorm_sub_rev x z]
    have b1 : box2 p (innerSet p x) (innerSet p x) (duoF p (pw p x β₁₂) (pw p x β₁₃) β₂₃)
        = J2E p β₁₂ β₁₃ β₂₃ := box2_inner_cluster p x h12 h13 h23 hT
    have b2 : box2 p (innerSet p x) (W \ innerSet p x) (duoF p (pw p x β₁₂) (pw p x β₁₃) β₂₃)
        = ivE p β₁₂ * frE p (k + 1) := by
      rw [box2_factor p hN hW'.meas (measurable_pw p x β₁₂) (measurable_const (a := (1 : ℝ≥0∞)))
        (fun y hy z hz ↦ ?_), lintegral_pw_inner p x h12,
        lintegral_one_classSet p hW' fun _ _ ↦ rfl]
      have hy' : ‖y - x‖ < 1 := hy
      have hzx : ‖z - x‖ = 1 := h.norm_eq_one p hx hz
      have hyz : ‖y - z‖ = 1 := by
        rw [norm_sub_of_near p (by rw [norm_sub_rev x z, hzx]; exact hy'), norm_sub_rev, hzx]
      simp only [duoF, pw]
      rw [enorm_rpow_of_norm_one p hzx, enorm_rpow_of_norm_one p hyz, mul_one, mul_one]
    have b3 : box2 p (W \ innerSet p x) (innerSet p x) (duoF p (pw p x β₁₂) (pw p x β₁₃) β₂₃)
        = frE p (k + 1) * ivE p β₁₃ := by
      rw [box2_factor p hW'.meas hN (measurable_const (a := (1 : ℝ≥0∞))) (measurable_pw p x β₁₃)
        (fun y hy z hz ↦ ?_), lintegral_pw_inner p x h13,
        lintegral_one_classSet p hW' fun _ _ ↦ rfl]
      have hz' : ‖z - x‖ < 1 := hz
      have hyx : ‖y - x‖ = 1 := h.norm_eq_one p hx hy
      have hyz : ‖y - z‖ = 1 := by
        rw [norm_sub_rev, norm_sub_of_near p (by rw [norm_sub_rev x y, hyx]; exact hz'),
          norm_sub_rev, hyx]
      simp only [duoF, pw]
      rw [enorm_rpow_of_norm_one p hyx, enorm_rpow_of_norm_one p hyz, one_mul, mul_one]
    have b4 : box2 p (W \ innerSet p x) (W \ innerSet p x)
        (duoF p (pw p x β₁₂) (pw p x β₁₃) β₂₃)
        = frE p (k + 1) * (ivE p β₂₃ + frE p (k + 1 + 1)) :=
      box2_classSet p hW'
        (fun y hy ↦ enorm_rpow_of_norm_one p (h.norm_eq_one p hx hy) _)
        (fun z hz ↦ enorm_rpow_of_norm_one p (h.norm_eq_one p hx hz) _) h23
    rw [hcongr]
    conv_lhs => rw [hWeq]
    rw [box2_union_left p _ hW'.meas hd, box2_union_right p hG _ hW'.meas hd,
      box2_union_right p hG _ hW'.meas hd, b1, b2, b3, b4]
    ring
  have hbox : box3 p W W W (triF p f₁ f₂ f₃ β₁₂ β₁₃ β₂₃)
      = ∫⁻ x in W, box2 p W W (triF p f₁ f₂ f₃ β₁₂ β₁₃ β₂₃ x) ∂(haarQp p) := rfl
  rw [hbox, setLIntegral_congr_fun h.meas key, setLIntegral_const, h.vol, mul_comm]

/-! ## Part 11. The cluster of four points -/

lemma ball_neg_one_subset (t : ℚ_[p]) : ball p t (-1) ⊆ ball p t 0 := fun _ hx ↦
  le_trans hx (zpow_le_zpow_right₀ (one_lt_p p).le (by norm_num))

/-- The closed unit ball is the class of its centre and the unit sphere. -/
lemma ball_zero_eq_union (t : ℚ_[p]) : ball p t 0 = innerSet p t ∪ sphere p t 0 := by
  rw [innerSet_eq_ball, sphere_eq_diff, show (0 : ℤ) - 1 = -1 from rfl]
  exact (union_sdiff_cancel (ball_neg_one_subset p t)).symm

lemma disjoint_inner_sphere (t : ℚ_[p]) : Disjoint (innerSet p t) (sphere p t 0) := by
  rw [innerSet_eq_ball, sphere_eq_diff, show (0 : ℤ) - 1 = -1 from rfl]
  exact disjoint_sdiff_right

/-- Off the class of the centre: outside the unit ball, or on the unit sphere. -/
lemma compl_ball_neg_one_eq_union (t : ℚ_[p]) :
    (ball p t (-1))ᶜ = outerSet p t ∪ sphere p t 0 := by
  rw [outerSet_eq_compl_ball, sphere_eq_diff, show (0 : ℤ) - 1 = -1 from rfl]
  ext x
  have hsub := @ball_neg_one_subset p _ t x
  simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
  tauto

lemma disjoint_outer_sphere (t : ℚ_[p]) : Disjoint (outerSet p t) (sphere p t 0) := by
  rw [outerSet_eq_compl_ball, sphere_eq_diff]
  exact Set.disjoint_left.mpr fun x hx hx' ↦ hx hx'.1

lemma norm_of_mem_sphere {t x : ℚ_[p]} (hx : x ∈ sphere p t 0) : ‖x - t‖ = 1 := by
  simpa [sphere] using hx

/-- A point of the unit sphere about `t` is at distance one from the class of `t`. -/
lemma norm_sub_sphere_inner {t x y : ℚ_[p]} (hx : x ∈ sphere p t 0) (hy : y ∈ innerSet p t) :
    ‖x - y‖ = 1 := by
  have hx' : ‖x - t‖ = 1 := norm_of_mem_sphere p hx
  have hy' : ‖y - t‖ < 1 := hy
  rw [norm_sub_rev, norm_sub_of_near p (by rw [norm_sub_rev t x, hx']; exact hy'), norm_sub_rev,
    hx']

/-- A point outside the unit ball about `t` is at its own distance from every point of the
unit ball. -/
lemma norm_sub_outer_ball {t x y : ℚ_[p]} (hx : x ∈ outerSet p t) (hy : ‖y - t‖ ≤ 1) :
    ‖x - y‖ = ‖x - t‖ := by
  have hx' : 1 < ‖x - t‖ := hx
  exact norm_sub_of_far p (by rw [norm_sub_rev t y]; exact lt_of_le_of_lt hy hx')

lemma norm_pos_of_outer {t x : ℚ_[p]} (hx : x ∈ outerSet p t) : 0 < ‖x - t‖ :=
  lt_trans one_pos hx

/-- The degree of three powers of the distances to `t` and three powers of the distances between
the variables, under the dilations about `t`. -/
lemma triF_pw_dil (t : ℚ_[p]) (α₁ α₂ α₃ β₁₂ β₁₃ β₂₃ : ℝ) (k : ℤ) (x y z : ℚ_[p]) :
    triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃ (dil p t k x) (dil p t k y)
        (dil p t k z)
      = ENNReal.ofReal (((p : ℝ) ^ (-k)) ^ (α₁ + α₂ + α₃ + β₁₂ + β₁₃ + β₂₃))
        * triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃ x y z := by
  have hc : (0 : ℝ) < (p : ℝ) ^ (-k) := zpow_pos (p_pos p) _
  have hmul : ∀ (u : ℚ_[p]) (s : ℝ), ‖(p : ℚ_[p]) ^ k * u‖ₑ ^ s
      = ENNReal.ofReal (((p : ℝ) ^ (-k)) ^ s) * ‖u‖ₑ ^ s := by
    intro u s
    rw [enorm_mul, ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top,
      ← ofReal_norm ((p : ℚ_[p]) ^ k), norm_zpow_p, ENNReal.ofReal_rpow_of_pos hc]
  simp only [triF, pw, dil_sub, dil_sub_dil, hmul]
  rw [Real.rpow_add hc, Real.rpow_add hc, Real.rpow_add hc, Real.rpow_add hc, Real.rpow_add hc,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ring

lemma ofReal_shell_inner {E : ℝ} (hE : 0 < E + 3) :
    ENNReal.ofReal (1 / ((p : ℝ) ^ (E + 3) - 1)) * frE p 1 = ivE p (E + 2) := by
  have hP : 1 < (p : ℝ) ^ (E + 3) := Real.one_lt_rpow (one_lt_p p) hE
  rw [frE, ivE, ← ENNReal.ofReal_mul (by rw [one_div]; exact inv_nonneg.mpr (by linarith)),
    innerVal, show E + 2 + 1 = E + 3 by ring]
  congr 1
  push_cast
  ring

lemma ofReal_shell_outer {E : ℝ} (hE : E + 3 < 0) :
    ENNReal.ofReal (1 / ((p : ℝ) ^ (-(E + 3)) - 1)) * frE p 1 = ovE p (E + 2) := by
  have hP : 1 < (p : ℝ) ^ (-(E + 3)) := Real.one_lt_rpow (one_lt_p p) (by linarith)
  rw [frE, ovE, ← ENNReal.ofReal_mul (by rw [one_div]; exact inv_nonneg.mpr (by linarith)),
    outerVal, show E + 2 + 1 = E + 3 by ring]
  congr 1
  push_cast
  ring

/-- **G6-g2. THE CLUSTER OF FOUR POINTS, inside the unit ball.** Three variables in the class of
`t`, the powers `α₁, α₂, α₃` of their distances to `t` and `β₁₂, β₁₃, β₂₃` of the distances between
them, every channel exponent of two, three and four of the points positive. -/
theorem box3_inner_cluster (t : ℚ_[p]) {α₁ α₂ α₃ β₁₂ β₁₃ β₂₃ : ℝ} (h1 : 0 < α₁ + 1)
    (h2 : 0 < α₂ + 1) (h3 : 0 < α₃ + 1) (h12 : 0 < β₁₂ + 1) (h13 : 0 < β₁₃ + 1)
    (h23 : 0 < β₂₃ + 1) (hT12 : 0 < α₁ + α₂ + β₁₂ + 2) (hT13 : 0 < α₁ + α₃ + β₁₃ + 2)
    (hT23 : 0 < α₂ + α₃ + β₂₃ + 2) (hT : 0 < β₁₂ + β₁₃ + β₂₃ + 2)
    (hX : 0 < α₁ + α₂ + α₃ + β₁₂ + β₁₃ + β₂₃ + 3) :
    box3 p (innerSet p t) (innerSet p t) (innerSet p t)
        (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃)
      = J3E p α₁ α₂ α₃ β₁₂ β₁₃ β₂₃ := by
  have hF : Meas3 p (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃) :=
    meas3_triF p (measurable_pw p t _) (measurable_pw p t _) (measurable_pw p t _) _ _ _
  have hN : MeasurableSet (innerSet p t) := measurableSet_innerSet p t
  have hV : MeasurableSet (sphere p t 0) := measurableSet_sphere p t 0
  have hcV : ClassSet p 1 (sphere p t 0) := classSet_sphere p t
  have hd := disjoint_inner_sphere p t
  have hone : Measurable fun _ : ℚ_[p] ↦ (1 : ℝ≥0∞) := measurable_const
  have hpwV : ∀ (α : ℝ), ∀ x ∈ sphere p t 0, pw p t α x = 1 := fun α x hx ↦
    enorm_rpow_of_norm_one p (norm_of_mem_sphere p hx) α
  have hVN : ∀ (β : ℝ) {x y : ℚ_[p]}, x ∈ sphere p t 0 → y ∈ innerSet p t → ‖x - y‖ₑ ^ β = 1 :=
    fun β x y hx hy ↦ enorm_rpow_of_norm_one p (norm_sub_sphere_inner p hx hy) β
  have hNV : ∀ (β : ℝ) {x y : ℚ_[p]}, x ∈ innerSet p t → y ∈ sphere p t 0 → ‖x - y‖ₑ ^ β = 1 :=
    fun β x y hx hy ↦ by rw [enorm_sub_rev]; exact hVN β hy hx
  -- the seven boxes of the shell
  have bVNN : box3 p (sphere p t 0) (innerSet p t) (innerSet p t)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃) = frE p 1 * J2E p α₂ α₃ β₂₃ := by
    rw [box3_factor_left p hV hN hN hone
      (meas2_duoF p (measurable_pw p t α₂) (measurable_pw p t α₃) β₂₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcV fun _ _ ↦ rfl, box2_inner_cluster p t h2 h3 h23 hT23]
    simp only [triF, duoF]
    rw [hpwV α₁ x hx, hVN β₁₂ hx hy, hVN β₁₃ hx hz]
    ring
  have bNVN : box3 p (innerSet p t) (sphere p t 0) (innerSet p t)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃) = frE p 1 * J2E p α₁ α₃ β₁₃ := by
    rw [box3_factor_mid p hN hV hN hone
      (meas2_duoF p (measurable_pw p t α₁) (measurable_pw p t α₃) β₁₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcV fun _ _ ↦ rfl, box2_inner_cluster p t h1 h3 h13 hT13]
    simp only [triF, duoF]
    rw [hpwV α₂ y hy, hNV β₁₂ hx hy, hVN β₂₃ hy hz]
    ring
  have bNNV : box3 p (innerSet p t) (innerSet p t) (sphere p t 0)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃) = frE p 1 * J2E p α₁ α₂ β₁₂ := by
    rw [box3_factor_right p hN hN hV hone
      (meas2_duoF p (measurable_pw p t α₁) (measurable_pw p t α₂) β₁₂) (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcV fun _ _ ↦ rfl, box2_inner_cluster p t h1 h2 h12 hT12]
    simp only [triF, duoF]
    rw [hpwV α₃ z hz, hNV β₁₃ hx hz, hNV β₂₃ hy hz]
    ring
  have bVVN : box3 p (sphere p t 0) (sphere p t 0) (innerSet p t)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃)
      = ivE p α₃ * (frE p 1 * (ivE p β₁₂ + frE p 2)) := by
    rw [box3_factor_right p hV hV hN (measurable_pw p t α₃)
      (meas2_duoF p (measurable_pw p t α₁) (measurable_pw p t α₂) β₁₂) (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p t h3, box2_classSet p hcV (hpwV α₁) (hpwV α₂) h12]
    simp only [triF, duoF]
    rw [hVN β₁₃ hx hz, hVN β₂₃ hy hz]
    ring
  have bVNV : box3 p (sphere p t 0) (innerSet p t) (sphere p t 0)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃)
      = ivE p α₂ * (frE p 1 * (ivE p β₁₃ + frE p 2)) := by
    rw [box3_factor_mid p hV hN hV (measurable_pw p t α₂)
      (meas2_duoF p (measurable_pw p t α₁) (measurable_pw p t α₃) β₁₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p t h2, box2_classSet p hcV (hpwV α₁) (hpwV α₃) h13]
    simp only [triF, duoF]
    rw [hVN β₁₂ hx hy, hNV β₂₃ hy hz]
    ring
  have bNVV : box3 p (innerSet p t) (sphere p t 0) (sphere p t 0)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃)
      = ivE p α₁ * (frE p 1 * (ivE p β₂₃ + frE p 2)) := by
    rw [box3_factor_left p hN hV hV (measurable_pw p t α₁)
      (meas2_duoF p (measurable_pw p t α₂) (measurable_pw p t α₃) β₂₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p t h1, box2_classSet p hcV (hpwV α₂) (hpwV α₃) h23]
    simp only [triF, duoF]
    rw [hNV β₁₂ hx hy, hNV β₁₃ hx hz]
    ring
  have bVVV : box3 p (sphere p t 0) (sphere p t 0) (sphere p t 0)
      (triF p (pw p t α₁) (pw p t α₂) (pw p t α₃) β₁₂ β₁₃ β₂₃)
      = frE p 1 * (J2E p β₁₂ β₁₃ β₂₃ + frE p 2 * (ivE p β₁₂ + ivE p β₁₃)
          + frE p 2 * (ivE p β₂₃ + frE p 3)) :=
    box3_classSet p hcV (hpwV α₁) (hpwV α₂) (hpwV α₃) h12 h13 h23 hT
  have hsh := box3_shells_inner p t hF (E := α₁ + α₂ + α₃ + β₁₂ + β₁₃ + β₂₃) (by linarith)
    (triF_pw_dil p t α₁ α₂ α₃ β₁₂ β₁₃ β₂₃)
  rw [← innerSet_eq_ball, ball_zero_eq_union] at hsh
  rw [hsh, box3_union_mid p hF _ hV hd, box3_union_right p hF _ _ hV hd,
    box3_union_right p hF _ _ hV hd, box3_union_right p hF _ _ hV hd, bVNN, bVNV, bVVN, bVVV,
    bNVN, bNVV, bNNV, J3E, ← frE_two_three,
    ← ofReal_shell_inner p (E := α₁ + α₂ + α₃ + β₁₂ + β₁₃ + β₂₃) (by linarith)]
  ring

/-- **G6-g2. THE CLUSTER OF FOUR POINTS, outside the unit ball.** Three variables outside the
closed unit ball about `t`, the powers `a₁, a₂, a₃` of their distances to `t` and `β₁₂, β₁₃, β₂₃`
of the distances between them, every channel exponent of the leg at infinity positive. -/
theorem box3_outer_cluster (t : ℚ_[p]) {a₁ a₂ a₃ β₁₂ β₁₃ β₂₃ : ℝ} (h12 : 0 < β₁₂ + 1)
    (h13 : 0 < β₁₃ + 1) (h23 : 0 < β₂₃ + 1) (hT : 0 < β₁₂ + β₁₃ + β₂₃ + 2)
    (hs1 : a₁ + β₁₂ + β₁₃ + 1 < 0) (hs2 : a₂ + β₁₂ + β₂₃ + 1 < 0) (hs3 : a₃ + β₁₃ + β₂₃ + 1 < 0)
    (hp23 : a₂ + a₃ + β₁₂ + β₁₃ + β₂₃ + 2 < 0) (hp13 : a₁ + a₃ + β₁₂ + β₁₃ + β₂₃ + 2 < 0)
    (hp12 : a₁ + a₂ + β₁₂ + β₁₃ + β₂₃ + 2 < 0) (hX : a₁ + a₂ + a₃ + β₁₂ + β₁₃ + β₂₃ + 3 < 0) :
    box3 p (outerSet p t) (outerSet p t) (outerSet p t)
        (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = K3E p a₁ a₂ a₃ β₁₂ β₁₃ β₂₃ := by
  have hF : Meas3 p (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃) :=
    meas3_triF p (measurable_pw p t _) (measurable_pw p t _) (measurable_pw p t _) _ _ _
  have hO : MeasurableSet (outerSet p t) := measurableSet_outerSet p t
  have hV : MeasurableSet (sphere p t 0) := measurableSet_sphere p t 0
  have hcV : ClassSet p 1 (sphere p t 0) := classSet_sphere p t
  have hd := disjoint_outer_sphere p t
  have hone : Measurable fun _ : ℚ_[p] ↦ (1 : ℝ≥0∞) := measurable_const
  have hpwV : ∀ (α : ℝ), ∀ x ∈ sphere p t 0, pw p t α x = 1 := fun α x hx ↦
    enorm_rpow_of_norm_one p (norm_of_mem_sphere p hx) α
  have hOV : ∀ (β : ℝ) {x y : ℚ_[p]}, x ∈ outerSet p t → y ∈ sphere p t 0 →
      ‖x - y‖ₑ ^ β = pw p t β x := fun β x y hx hy ↦ by
    rw [pw, enorm_congr p (norm_sub_outer_ball p hx (norm_of_mem_sphere p hy).le)]
  have hVO : ∀ (β : ℝ) {x y : ℚ_[p]}, x ∈ sphere p t 0 → y ∈ outerSet p t →
      ‖x - y‖ₑ ^ β = pw p t β y := fun β x y hx hy ↦ by
    rw [enorm_sub_rev]
    exact hOV β hy hx
  have hadd : ∀ (a b : ℝ) {x : ℚ_[p]}, x ∈ outerSet p t →
      pw p t (a + b) x = pw p t a x * pw p t b x := fun a b x hx ↦
    enorm_rpow_add p (norm_pos_of_outer p hx) a b
  -- the seven boxes of the shell
  have bVOO : box3 p (sphere p t 0) (outerSet p t) (outerSet p t)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = frE p 1 * K2E p (a₂ + β₁₂) (a₃ + β₁₃) β₂₃ := by
    rw [box3_factor_left p hV hO hO hone
      (meas2_duoF p (measurable_pw p t (a₂ + β₁₂)) (measurable_pw p t (a₃ + β₁₃)) β₂₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcV fun _ _ ↦ rfl,
      box2_outer_cluster p t h23 (by linarith) (by linarith) (by linarith)]
    simp only [triF, duoF]
    rw [hpwV a₁ x hx, hVO β₁₂ hx hy, hVO β₁₃ hx hz, hadd a₂ β₁₂ hy, hadd a₃ β₁₃ hz]
    ring
  have bOVO : box3 p (outerSet p t) (sphere p t 0) (outerSet p t)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = frE p 1 * K2E p (a₁ + β₁₂) (a₃ + β₂₃) β₁₃ := by
    rw [box3_factor_mid p hO hV hO hone
      (meas2_duoF p (measurable_pw p t (a₁ + β₁₂)) (measurable_pw p t (a₃ + β₂₃)) β₁₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcV fun _ _ ↦ rfl,
      box2_outer_cluster p t h13 (by linarith) (by linarith) (by linarith)]
    simp only [triF, duoF]
    rw [hpwV a₂ y hy, hOV β₁₂ hx hy, hVO β₂₃ hy hz, hadd a₁ β₁₂ hx, hadd a₃ β₂₃ hz]
    ring
  have bOOV : box3 p (outerSet p t) (outerSet p t) (sphere p t 0)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = frE p 1 * K2E p (a₁ + β₁₃) (a₂ + β₂₃) β₁₂ := by
    rw [box3_factor_right p hO hO hV hone
      (meas2_duoF p (measurable_pw p t (a₁ + β₁₃)) (measurable_pw p t (a₂ + β₂₃)) β₁₂)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcV fun _ _ ↦ rfl,
      box2_outer_cluster p t h12 (by linarith) (by linarith) (by linarith)]
    simp only [triF, duoF]
    rw [hpwV a₃ z hz, hOV β₁₃ hx hz, hOV β₂₃ hy hz, hadd a₁ β₁₃ hx, hadd a₂ β₂₃ hy]
    ring
  have bVVO : box3 p (sphere p t 0) (sphere p t 0) (outerSet p t)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = ovE p (a₃ + β₁₃ + β₂₃) * (frE p 1 * (ivE p β₁₂ + frE p 2)) := by
    rw [box3_factor_right p hV hV hO (measurable_pw p t (a₃ + β₁₃ + β₂₃))
      (meas2_duoF p (measurable_pw p t a₁) (measurable_pw p t a₂) β₁₂) (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_outer p t (by linarith), box2_classSet p hcV (hpwV a₁) (hpwV a₂) h12]
    simp only [triF, duoF]
    rw [hVO β₁₃ hx hz, hVO β₂₃ hy hz, hadd (a₃ + β₁₃) β₂₃ hz, hadd a₃ β₁₃ hz]
    ring
  have bVOV : box3 p (sphere p t 0) (outerSet p t) (sphere p t 0)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = ovE p (a₂ + β₁₂ + β₂₃) * (frE p 1 * (ivE p β₁₃ + frE p 2)) := by
    rw [box3_factor_mid p hV hO hV (measurable_pw p t (a₂ + β₁₂ + β₂₃))
      (meas2_duoF p (measurable_pw p t a₁) (measurable_pw p t a₃) β₁₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_outer p t (by linarith), box2_classSet p hcV (hpwV a₁) (hpwV a₃) h13]
    simp only [triF, duoF]
    rw [hVO β₁₂ hx hy, hOV β₂₃ hy hz, hadd (a₂ + β₁₂) β₂₃ hy, hadd a₂ β₁₂ hy]
    ring
  have bOVV : box3 p (outerSet p t) (sphere p t 0) (sphere p t 0)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = ovE p (a₁ + β₁₂ + β₁₃) * (frE p 1 * (ivE p β₂₃ + frE p 2)) := by
    rw [box3_factor_left p hO hV hV (measurable_pw p t (a₁ + β₁₂ + β₁₃))
      (meas2_duoF p (measurable_pw p t a₂) (measurable_pw p t a₃) β₂₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_outer p t (by linarith), box2_classSet p hcV (hpwV a₂) (hpwV a₃) h23]
    simp only [triF, duoF]
    rw [hOV β₁₂ hx hy, hOV β₁₃ hx hz, hadd (a₁ + β₁₂) β₁₃ hx, hadd a₁ β₁₂ hx]
    ring
  have bVVV : box3 p (sphere p t 0) (sphere p t 0) (sphere p t 0)
      (triF p (pw p t a₁) (pw p t a₂) (pw p t a₃) β₁₂ β₁₃ β₂₃)
      = frE p 1 * (J2E p β₁₂ β₁₃ β₂₃ + frE p 2 * (ivE p β₁₂ + ivE p β₁₃)
          + frE p 2 * (ivE p β₂₃ + frE p 3)) :=
    box3_classSet p hcV (hpwV a₁) (hpwV a₂) (hpwV a₃) h12 h13 h23 hT
  have hsh := box3_shells_outer p t hF (E := a₁ + a₂ + a₃ + β₁₂ + β₁₃ + β₂₃) (by linarith)
    (triF_pw_dil p t a₁ a₂ a₃ β₁₂ β₁₃ β₂₃)
  rw [← outerSet_eq_compl_ball, compl_ball_neg_one_eq_union] at hsh
  rw [hsh, box3_union_mid p hF _ hV hd, box3_union_right p hF _ _ hV hd,
    box3_union_right p hF _ _ hV hd, box3_union_right p hF _ _ hV hd, bVOO, bVOV, bVVO, bVVV,
    bOVO, bOVV, bOOV, K3E, ← frE_two_three,
    ← ofReal_shell_outer p (E := a₁ + a₂ + a₃ + β₁₂ + β₁₃ + β₂₃) (by linarith)]
  ring

/-! ## Part 12. Six legs -/

/-- The two fixed points `0` and `1`: a power of the distance to each. -/
def cen (a b : ℝ) (x : ℚ_[p]) : ℝ≥0∞ := ‖x‖ₑ ^ a * ‖1 - x‖ₑ ^ b

lemma measurable_cen (a b : ℝ) : Measurable (cen p a b) := by
  unfold cen
  fun_prop

lemma cen_outer {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ outerSet p 0) :
    cen p a b x = pw p 0 (a + b) x := by
  have hx' : 1 < ‖x‖ := by
    have h : 1 < ‖x - 0‖ := hx
    rwa [sub_zero] at h
  have h1 : ‖1 - x‖ = ‖x‖ := by
    rw [norm_sub_rev]
    exact norm_sub_one_of_outer p hx'
  rw [cen, pw, sub_zero, enorm_congr p h1, enorm_rpow_add p (lt_trans one_pos hx')]

lemma cen_inner_zero {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ innerSet p 0) :
    cen p a b x = pw p 0 a x := by
  have hx' : ‖x‖ < 1 := by
    have h : ‖x - 0‖ < 1 := hx
    rwa [sub_zero] at h
  have h1 : ‖1 - x‖ = 1 := by
    rw [norm_sub_rev]
    exact norm_sub_one_of_inner p hx'
  rw [cen, pw, sub_zero, enorm_rpow_of_norm_one p h1, mul_one]

lemma cen_sphere {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ sphere p 0 0) : cen p a b x = pw p 1 b x := by
  have hx' : ‖x‖ = 1 := by
    have h := norm_of_mem_sphere p hx
    rwa [sub_zero] at h
  rw [cen, pw, enorm_rpow_of_norm_one p hx', one_mul, enorm_sub_rev]

lemma cen_rest {a b : ℝ} {x : ℚ_[p]} (hx : x ∈ restSet p) : cen p a b x = 1 := by
  have h0 : ‖x‖ = 1 := by
    have h := hx.1
    rwa [sub_zero] at h
  have h1 : ‖1 - x‖ = 1 := by
    rw [norm_sub_rev]
    exact hx.2
  rw [cen, enorm_rpow_of_norm_one p h0, enorm_rpow_of_norm_one p h1, mul_one]

lemma innerOne_subset_sphere : innerSet p 1 ⊆ sphere p 0 0 := fun x hx ↦ by
  have h : ‖x - 1‖ < 1 := hx
  simp only [sphere, mem_ofPred_eq, sub_zero, zpow_zero]
  exact norm_of_inner_one p h

lemma restSet_subset_sphere : restSet p ⊆ sphere p 0 0 := fun x hx ↦ by
  simpa [sphere, restSet] using hx.1

lemma restSet_subset_sphere_one : restSet p ⊆ sphere p 1 0 := fun x hx ↦ by
  simpa [sphere, restSet] using hx.2

/-- The unit sphere about `0` is the class of `1` and the rest. -/
lemma sphere_zero_eq_union : sphere p 0 0 = innerSet p 1 ∪ restSet p := by
  ext x
  constructor
  · intro hx
    have hx' : ‖x‖ = 1 := by
      have h := norm_of_mem_sphere p hx
      rwa [sub_zero] at h
    by_cases h1 : ‖x - 1‖ < 1
    · exact Or.inl h1
    · exact Or.inr ⟨by rwa [sub_zero],
        le_antisymm (norm_sub_one_le_of_norm_eq_one p hx') (not_lt.mp h1)⟩
  · rintro (hx | hx)
    · exact innerOne_subset_sphere p hx
    · exact restSet_subset_sphere p hx

lemma disjoint_innerOne_rest : Disjoint (innerSet p 1) (restSet p) :=
  Set.disjoint_left.mpr fun x hx hx' ↦ by
    have h : ‖x - 1‖ < 1 := hx
    rw [hx'.2] at h
    exact lt_irrefl _ h

lemma univ_eq_outer_union_ball : (univ : Set ℚ_[p]) = outerSet p 0 ∪ ball p 0 0 := by
  rw [outerSet_eq_compl_ball, compl_union_self]

lemma disjoint_outer_ball : Disjoint (outerSet p 0) (ball p 0 0) := by
  rw [outerSet_eq_compl_ball]
  exact disjoint_compl_left

/-- A square over two classes is four boxes. -/
lemma box2_union_square {G : ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hG : Meas2 p G) {A B : Set ℚ_[p]}
    (hB : MeasurableSet B) (hd : Disjoint A B) :
    box2 p (A ∪ B) (A ∪ B) G = box2 p A A G + box2 p A B G + box2 p B A G + box2 p B B G := by
  rw [box2_union_left p G hB hd, box2_union_right p hG A hB hd, box2_union_right p hG B hB hd]
  ring

/-- A cube over two classes is eight boxes. -/
lemma box3_union_cube {F : ℚ_[p] → ℚ_[p] → ℚ_[p] → ℝ≥0∞} (hF : Meas3 p F) {A B : Set ℚ_[p]}
    (hB : MeasurableSet B) (hd : Disjoint A B) :
    box3 p (A ∪ B) (A ∪ B) (A ∪ B) F
      = box3 p A A A F + box3 p A A B F + box3 p A B A F + box3 p A B B F
        + box3 p B A A F + box3 p B A B F + box3 p B B A F + box3 p B B B F := by
  rw [box3_union_left p F hB hd, box3_union_mid p hF A hB hd, box3_union_mid p hF B hB hd,
    box3_union_right p hF A A hB hd, box3_union_right p hF A B hB hd,
    box3_union_right p hF B A hB hd, box3_union_right p hF B B hB hd]
  ring

/-- One variable on the unit sphere about `0`, in `[0, ∞]`. -/
def S1E (b : ℝ) : ℝ≥0∞ := ivE p b + frE p 2

/-- One variable in the closed unit ball, in `[0, ∞]`. -/
def U1E (a b : ℝ) : ℝ≥0∞ := ivE p a + S1E p b

/-- Two variables on the unit sphere about `0`, in `[0, ∞]`. -/
def S2E (b d g : ℝ) : ℝ≥0∞ :=
  J2E p b d g + ivE p b * frE p 2 + frE p 2 * ivE p d + (frE p 2 * ivE p g + f23E p)

/-- Two variables in the closed unit ball, in `[0, ∞]`. -/
def U2E (a b c d g : ℝ) : ℝ≥0∞ :=
  J2E p a c g + ivE p a * S1E p d + S1E p b * ivE p c + S2E p b d g

/-- Three variables on the unit sphere about `0`, in `[0, ∞]`. -/
def S3E (b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ) : ℝ≥0∞ :=
  J3E p b₁ b₂ b₃ β₁₂ β₁₃ β₂₃
    + frE p 2 * (J2E p b₁ b₂ β₁₂ + J2E p b₁ b₃ β₁₃ + J2E p b₂ b₃ β₂₃)
    + (ivE p b₁ * (frE p 2 * ivE p β₂₃ + f23E p) + ivE p b₂ * (frE p 2 * ivE p β₁₃ + f23E p)
      + ivE p b₃ * (frE p 2 * ivE p β₁₂ + f23E p))
    + (frE p 2 * J2E p β₁₂ β₁₃ β₂₃ + f23E p * (ivE p β₁₂ + ivE p β₁₃ + ivE p β₂₃) + f234E p)

/-- Three variables in the closed unit ball, in `[0, ∞]`. -/
def U3E (a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ) : ℝ≥0∞ :=
  J3E p a₁ a₂ a₃ β₁₂ β₁₃ β₂₃
    + (S1E p b₃ * J2E p a₁ a₂ β₁₂ + S1E p b₂ * J2E p a₁ a₃ β₁₃ + S1E p b₁ * J2E p a₂ a₃ β₂₃)
    + (ivE p a₁ * S2E p b₂ b₃ β₂₃ + ivE p a₂ * S2E p b₁ b₃ β₁₃ + ivE p a₃ * S2E p b₁ b₂ β₁₂)
    + S3E p b₁ b₂ b₃ β₁₂ β₁₃ β₂₃

/-- The six-leg integral as the sum of its 64 boxes, in `[0, ∞]`. -/
def A6E (a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ) : ℝ≥0∞ :=
  U3E p a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃
    + (ovE p (a₁ + b₁ + β₁₂ + β₁₃) * U2E p a₂ b₂ a₃ b₃ β₂₃
      + ovE p (a₂ + b₂ + β₁₂ + β₂₃) * U2E p a₁ b₁ a₃ b₃ β₁₃
      + ovE p (a₃ + b₃ + β₁₃ + β₂₃) * U2E p a₁ b₁ a₂ b₂ β₁₂)
    + (K2E p (a₁ + b₁ + β₁₃) (a₂ + b₂ + β₂₃) β₁₂ * U1E p a₃ b₃
      + K2E p (a₁ + b₁ + β₁₂) (a₃ + b₃ + β₂₃) β₁₃ * U1E p a₂ b₂
      + K2E p (a₂ + b₂ + β₁₂) (a₃ + b₃ + β₁₃) β₂₃ * U1E p a₁ b₁)
    + K3E p (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) β₁₂ β₁₃ β₂₃

/-- One variable on the unit sphere about `0`. -/
lemma lintegral_cen_sphere (a : ℝ) {b : ℝ} (hb : 0 < b + 1) :
    ∫⁻ x in sphere p 0 0, cen p a b x ∂(haarQp p) = S1E p b := by
  rw [sphere_zero_eq_union, lintegral_union (measurableSet_restSet p) (disjoint_innerOne_rest p),
    setLIntegral_congr_fun (measurableSet_innerSet p 1)
      (fun x hx ↦ cen_sphere p (innerOne_subset_sphere p hx)),
    lintegral_pw_inner p 1 hb, lintegral_one_classSet p (classSet_restSet p) fun x hx ↦
      cen_rest p hx, S1E]

/-- One variable in the closed unit ball. -/
lemma lintegral_cen_ball {a b : ℝ} (ha : 0 < a + 1) (hb : 0 < b + 1) :
    ∫⁻ x in ball p 0 0, cen p a b x ∂(haarQp p) = U1E p a b := by
  rw [ball_zero_eq_union, lintegral_union (measurableSet_sphere p 0 0) (disjoint_inner_sphere p 0),
    setLIntegral_congr_fun (measurableSet_innerSet p 0) (fun x hx ↦ cen_inner_zero p hx),
    lintegral_pw_inner p 0 ha, lintegral_cen_sphere p a hb, U1E]

/-- Two variables on the unit sphere about `0`. -/
theorem box2_cen_sphere (a c : ℝ) {b d g : ℝ} (hb : 0 < b + 1) (hd : 0 < d + 1) (hg : 0 < g + 1)
    (hT : 0 < b + d + g + 2) :
    box2 p (sphere p 0 0) (sphere p 0 0) (duoF p (cen p a b) (cen p c d) g) = S2E p b d g := by
  have hG : Meas2 p (duoF p (cen p a b) (cen p c d) g) :=
    meas2_duoF p (measurable_cen p a b) (measurable_cen p c d) g
  have hN : MeasurableSet (innerSet p 1) := measurableSet_innerSet p 1
  have hR : MeasurableSet (restSet p) := measurableSet_restSet p
  have hcR := classSet_restSet p
  have hone : Measurable fun _ : ℚ_[p] ↦ (1 : ℝ≥0∞) := measurable_const
  have hNR : ∀ {y z : ℚ_[p]}, y ∈ innerSet p 1 → z ∈ restSet p → ‖y - z‖ₑ ^ g = 1 :=
    fun {y z} hy hz ↦ by
      rw [enorm_sub_rev]
      exact enorm_rpow_of_norm_one p
        (norm_sub_sphere_inner p (restSet_subset_sphere_one p hz) hy) g
  have b1 : box2 p (innerSet p 1) (innerSet p 1) (duoF p (cen p a b) (cen p c d) g)
      = J2E p b d g := by
    rw [box2_congr p hN hN (G' := duoF p (pw p 1 b) (pw p 1 d) g) fun y hy z hz ↦ ?_,
      box2_inner_cluster p 1 hb hd hg hT]
    simp only [duoF, cen_sphere p (innerOne_subset_sphere p hy),
      cen_sphere p (innerOne_subset_sphere p hz)]
  have b2 : box2 p (innerSet p 1) (restSet p) (duoF p (cen p a b) (cen p c d) g)
      = ivE p b * frE p 2 := by
    rw [box2_factor p hN hR (measurable_pw p 1 b) hone (fun y hy z hz ↦ ?_),
      lintegral_pw_inner p 1 hb, lintegral_one_classSet p hcR fun _ _ ↦ rfl]
    simp only [duoF, cen_sphere p (innerOne_subset_sphere p hy), cen_rest p hz, hNR hy hz,
      mul_one]
  have b3 : box2 p (restSet p) (innerSet p 1) (duoF p (cen p a b) (cen p c d) g)
      = frE p 2 * ivE p d := by
    rw [box2_factor p hR hN hone (measurable_pw p 1 d) (fun y hy z hz ↦ ?_),
      lintegral_one_classSet p hcR fun _ _ ↦ rfl, lintegral_pw_inner p 1 hd]
    simp only [duoF, cen_rest p hy, cen_sphere p (innerOne_subset_sphere p hz)]
    rw [enorm_sub_rev y z, hNR hz hy, mul_one]
  have b4 : box2 p (restSet p) (restSet p) (duoF p (cen p a b) (cen p c d) g)
      = frE p 2 * (ivE p g + frE p 3) :=
    box2_classSet p hcR (fun x hx ↦ cen_rest p hx) (fun x hx ↦ cen_rest p hx) hg
  rw [sphere_zero_eq_union, box2_union_square p hG hR (disjoint_innerOne_rest p), b1, b2, b3, b4,
    S2E, ← frE_two_three]
  ring

/-- Two variables in the closed unit ball. -/
theorem box2_cen_ball {a b c d g : ℝ} (ha : 0 < a + 1) (hb : 0 < b + 1) (hc : 0 < c + 1)
    (hd : 0 < d + 1) (hg : 0 < g + 1) (hT0 : 0 < a + c + g + 2) (hT1 : 0 < b + d + g + 2) :
    box2 p (ball p 0 0) (ball p 0 0) (duoF p (cen p a b) (cen p c d) g) = U2E p a b c d g := by
  have hG : Meas2 p (duoF p (cen p a b) (cen p c d) g) :=
    meas2_duoF p (measurable_cen p a b) (measurable_cen p c d) g
  have hN : MeasurableSet (innerSet p 0) := measurableSet_innerSet p 0
  have hV : MeasurableSet (sphere p 0 0) := measurableSet_sphere p 0 0
  have hNV : ∀ {y z : ℚ_[p]}, y ∈ innerSet p 0 → z ∈ sphere p 0 0 → ‖y - z‖ₑ ^ g = 1 :=
    fun {y z} hy hz ↦ by
      rw [enorm_sub_rev]
      exact enorm_rpow_of_norm_one p (norm_sub_sphere_inner p hz hy) g
  have b1 : box2 p (innerSet p 0) (innerSet p 0) (duoF p (cen p a b) (cen p c d) g)
      = J2E p a c g := by
    rw [box2_congr p hN hN (G' := duoF p (pw p 0 a) (pw p 0 c) g) fun y hy z hz ↦ ?_,
      box2_inner_cluster p 0 ha hc hg hT0]
    simp only [duoF, cen_inner_zero p hy, cen_inner_zero p hz]
  have b2 : box2 p (innerSet p 0) (sphere p 0 0) (duoF p (cen p a b) (cen p c d) g)
      = ivE p a * S1E p d := by
    rw [box2_factor p hN hV (measurable_pw p 0 a) (measurable_cen p c d) (fun y hy z hz ↦ ?_),
      lintegral_pw_inner p 0 ha, lintegral_cen_sphere p c hd]
    simp only [duoF, cen_inner_zero p hy, hNV hy hz, mul_one]
  have b3 : box2 p (sphere p 0 0) (innerSet p 0) (duoF p (cen p a b) (cen p c d) g)
      = S1E p b * ivE p c := by
    rw [box2_factor p hV hN (measurable_cen p a b) (measurable_pw p 0 c) (fun y hy z hz ↦ ?_),
      lintegral_cen_sphere p a hb, lintegral_pw_inner p 0 hc]
    simp only [duoF, cen_inner_zero p hz]
    rw [enorm_sub_rev y z, hNV hz hy, mul_one]
  have b4 : box2 p (sphere p 0 0) (sphere p 0 0) (duoF p (cen p a b) (cen p c d) g)
      = S2E p b d g := box2_cen_sphere p a c hb hd hg hT1
  rw [ball_zero_eq_union, box2_union_square p hG hV (disjoint_inner_sphere p 0), b1, b2, b3, b4,
    U2E]

/-- The domain of six legs in the exponents of the integrand: `a_i` of the distance of the
`i`-th variable to `0`, `b_i` to `1`, `β_ij` between two variables. The 25 inequalities are the
positivity of the 25 channel exponents. -/
structure Dom6 (a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ) : Prop where
  /-- The channel of `0` and the first variable. -/
  a1 : 0 < a₁ + 1
  /-- The channel of `0` and the second variable. -/
  a2 : 0 < a₂ + 1
  /-- The channel of `0` and the third variable. -/
  a3 : 0 < a₃ + 1
  /-- The channel of `1` and the first variable. -/
  b1 : 0 < b₁ + 1
  /-- The channel of `1` and the second variable. -/
  b2 : 0 < b₂ + 1
  /-- The channel of `1` and the third variable. -/
  b3 : 0 < b₃ + 1
  /-- The channel of the first two variables. -/
  g12 : 0 < β₁₂ + 1
  /-- The channel of the first and the third variable. -/
  g13 : 0 < β₁₃ + 1
  /-- The channel of the last two variables. -/
  g23 : 0 < β₂₃ + 1
  /-- The channel of `∞` and the first variable. -/
  o1 : a₁ + b₁ + β₁₂ + β₁₃ + 1 < 0
  /-- The channel of `∞` and the second variable. -/
  o2 : a₂ + b₂ + β₁₂ + β₂₃ + 1 < 0
  /-- The channel of `∞` and the third variable. -/
  o3 : a₃ + b₃ + β₁₃ + β₂₃ + 1 < 0
  /-- The channel of `0` and `1`. -/
  oo : a₁ + b₁ + a₂ + b₂ + a₃ + b₃ + β₁₂ + β₁₃ + β₂₃ + 3 < 0
  /-- The channel of `0` and the three variables. -/
  qa : 0 < a₁ + a₂ + a₃ + β₁₂ + β₁₃ + β₂₃ + 3
  /-- The channel of `1` and the three variables. -/
  qb : 0 < b₁ + b₂ + b₃ + β₁₂ + β₁₃ + β₂₃ + 3
  /-- The channel of `0` and the first two variables. -/
  ta12 : 0 < a₁ + a₂ + β₁₂ + 2
  /-- The channel of `0`, the first and the third variable. -/
  ta13 : 0 < a₁ + a₃ + β₁₃ + 2
  /-- The channel of `0` and the last two variables. -/
  ta23 : 0 < a₂ + a₃ + β₂₃ + 2
  /-- The channel of `1` and the first two variables. -/
  tb12 : 0 < b₁ + b₂ + β₁₂ + 2
  /-- The channel of `1`, the first and the third variable. -/
  tb13 : 0 < b₁ + b₃ + β₁₃ + 2
  /-- The channel of `1` and the last two variables. -/
  tb23 : 0 < b₂ + b₃ + β₂₃ + 2
  /-- The channel of `∞` and the first two variables. -/
  o12 : a₁ + b₁ + a₂ + b₂ + β₁₂ + β₁₃ + β₂₃ + 2 < 0
  /-- The channel of `∞`, the first and the third variable. -/
  o13 : a₁ + b₁ + a₃ + b₃ + β₁₂ + β₁₃ + β₂₃ + 2 < 0
  /-- The channel of `∞` and the last two variables. -/
  o23 : a₂ + b₂ + a₃ + b₃ + β₁₂ + β₁₃ + β₂₃ + 2 < 0
  /-- The channel of the three variables. -/
  tg : 0 < β₁₂ + β₁₃ + β₂₃ + 2

/-- Three variables on the unit sphere about `0`. -/
theorem box3_cen_sphere {a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ}
    (h : Dom6 a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃) :
    box3 p (sphere p 0 0) (sphere p 0 0) (sphere p 0 0)
        (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = S3E p b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ := by
  have hF : Meas3 p (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃) :=
    meas3_triF p (measurable_cen p _ _) (measurable_cen p _ _) (measurable_cen p _ _) _ _ _
  have hN : MeasurableSet (innerSet p 1) := measurableSet_innerSet p 1
  have hR : MeasurableSet (restSet p) := measurableSet_restSet p
  have hcR := classSet_restSet p
  have hone : Measurable fun _ : ℚ_[p] ↦ (1 : ℝ≥0∞) := measurable_const
  have hcN : ∀ (a b : ℝ) {x : ℚ_[p]}, x ∈ innerSet p 1 → cen p a b x = pw p 1 b x :=
    fun a b x hx ↦ cen_sphere p (innerOne_subset_sphere p hx)
  have hNR : ∀ (β : ℝ) {y z : ℚ_[p]}, y ∈ innerSet p 1 → z ∈ restSet p → ‖y - z‖ₑ ^ β = 1 :=
    fun β {y z} hy hz ↦ by
      rw [enorm_sub_rev]
      exact enorm_rpow_of_norm_one p
        (norm_sub_sphere_inner p (restSet_subset_sphere_one p hz) hy) β
  have hRN : ∀ (β : ℝ) {y z : ℚ_[p]}, y ∈ restSet p → z ∈ innerSet p 1 → ‖y - z‖ₑ ^ β = 1 :=
    fun β {y z} hy hz ↦ by
      rw [enorm_sub_rev]
      exact hNR β hz hy
  have bAAA : box3 p (innerSet p 1) (innerSet p 1) (innerSet p 1)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = J3E p b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ := by
    rw [box3_congr p hN hN hN (F' := triF p (pw p 1 b₁) (pw p 1 b₂) (pw p 1 b₃) β₁₂ β₁₃ β₂₃)
      fun x hx y hy z hz ↦ ?_,
      box3_inner_cluster p 1 h.b1 h.b2 h.b3 h.g12 h.g13 h.g23 h.tb12 h.tb13 h.tb23 h.tg h.qb]
    simp only [triF, hcN _ _ hx, hcN _ _ hy, hcN _ _ hz]
  have bAAB : box3 p (innerSet p 1) (innerSet p 1) (restSet p)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = frE p 2 * J2E p b₁ b₂ β₁₂ := by
    rw [box3_factor_right p hN hN hR hone
      (meas2_duoF p (measurable_pw p 1 b₁) (measurable_pw p 1 b₂) β₁₂) (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcR fun _ _ ↦ rfl, box2_inner_cluster p 1 h.b1 h.b2 h.g12 h.tb12]
    simp only [triF, duoF, hcN _ _ hx, hcN _ _ hy, cen_rest p hz, hNR β₁₃ hx hz, hNR β₂₃ hy hz]
    ring
  have bABA : box3 p (innerSet p 1) (restSet p) (innerSet p 1)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = frE p 2 * J2E p b₁ b₃ β₁₃ := by
    rw [box3_factor_mid p hN hR hN hone
      (meas2_duoF p (measurable_pw p 1 b₁) (measurable_pw p 1 b₃) β₁₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcR fun _ _ ↦ rfl, box2_inner_cluster p 1 h.b1 h.b3 h.g13 h.tb13]
    simp only [triF, duoF, hcN _ _ hx, cen_rest p hy, hcN _ _ hz, hNR β₁₂ hx hy, hRN β₂₃ hy hz]
    ring
  have bBAA : box3 p (restSet p) (innerSet p 1) (innerSet p 1)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = frE p 2 * J2E p b₂ b₃ β₂₃ := by
    rw [box3_factor_left p hR hN hN hone
      (meas2_duoF p (measurable_pw p 1 b₂) (measurable_pw p 1 b₃) β₂₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_one_classSet p hcR fun _ _ ↦ rfl, box2_inner_cluster p 1 h.b2 h.b3 h.g23 h.tb23]
    simp only [triF, duoF, cen_rest p hx, hcN _ _ hy, hcN _ _ hz, hRN β₁₂ hx hy, hRN β₁₃ hx hz]
    ring
  have bABB : box3 p (innerSet p 1) (restSet p) (restSet p)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ivE p b₁ * (frE p 2 * (ivE p β₂₃ + frE p 3)) := by
    rw [box3_factor_left p hN hR hR (measurable_pw p 1 b₁)
      (meas2_duoF p (measurable_cen p a₂ b₂) (measurable_cen p a₃ b₃) β₂₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p 1 h.b1,
      box2_classSet p hcR (fun x hx ↦ cen_rest p hx) (fun x hx ↦ cen_rest p hx) h.g23]
    simp only [triF, duoF, hcN _ _ hx, hNR β₁₂ hx hy, hNR β₁₃ hx hz]
    ring
  have bBAB : box3 p (restSet p) (innerSet p 1) (restSet p)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ivE p b₂ * (frE p 2 * (ivE p β₁₃ + frE p 3)) := by
    rw [box3_factor_mid p hR hN hR (measurable_pw p 1 b₂)
      (meas2_duoF p (measurable_cen p a₁ b₁) (measurable_cen p a₃ b₃) β₁₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p 1 h.b2,
      box2_classSet p hcR (fun x hx ↦ cen_rest p hx) (fun x hx ↦ cen_rest p hx) h.g13]
    simp only [triF, duoF, hcN _ _ hy, hRN β₁₂ hx hy, hNR β₂₃ hy hz]
    ring
  have bBBA : box3 p (restSet p) (restSet p) (innerSet p 1)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ivE p b₃ * (frE p 2 * (ivE p β₁₂ + frE p 3)) := by
    rw [box3_factor_right p hR hR hN (measurable_pw p 1 b₃)
      (meas2_duoF p (measurable_cen p a₁ b₁) (measurable_cen p a₂ b₂) β₁₂)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p 1 h.b3,
      box2_classSet p hcR (fun x hx ↦ cen_rest p hx) (fun x hx ↦ cen_rest p hx) h.g12]
    simp only [triF, duoF, hcN _ _ hz, hRN β₁₃ hx hz, hRN β₂₃ hy hz]
    ring
  have bBBB : box3 p (restSet p) (restSet p) (restSet p)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = frE p 2 * (J2E p β₁₂ β₁₃ β₂₃ + frE p 3 * (ivE p β₁₂ + ivE p β₁₃)
          + frE p 3 * (ivE p β₂₃ + frE p 4)) :=
    box3_classSet p hcR (fun x hx ↦ cen_rest p hx) (fun x hx ↦ cen_rest p hx)
      (fun x hx ↦ cen_rest p hx) h.g12 h.g13 h.g23 h.tg
  rw [sphere_zero_eq_union, box3_union_cube p hF hR (disjoint_innerOne_rest p), bAAA, bAAB, bABA,
    bABB, bBAA, bBAB, bBBA, bBBB, S3E, ← frE_two_three_four, ← frE_two_three]
  ring

/-- Three variables in the closed unit ball. -/
theorem box3_cen_ball {a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ}
    (h : Dom6 a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃) :
    box3 p (ball p 0 0) (ball p 0 0) (ball p 0 0)
        (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = U3E p a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ := by
  have hF : Meas3 p (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃) :=
    meas3_triF p (measurable_cen p _ _) (measurable_cen p _ _) (measurable_cen p _ _) _ _ _
  have hN : MeasurableSet (innerSet p 0) := measurableSet_innerSet p 0
  have hV : MeasurableSet (sphere p 0 0) := measurableSet_sphere p 0 0
  have hcN : ∀ (a b : ℝ) {x : ℚ_[p]}, x ∈ innerSet p 0 → cen p a b x = pw p 0 a x :=
    fun a b x hx ↦ cen_inner_zero p hx
  have hNV : ∀ (β : ℝ) {y z : ℚ_[p]}, y ∈ innerSet p 0 → z ∈ sphere p 0 0 → ‖y - z‖ₑ ^ β = 1 :=
    fun β {y z} hy hz ↦ by
      rw [enorm_sub_rev]
      exact enorm_rpow_of_norm_one p (norm_sub_sphere_inner p hz hy) β
  have hVN : ∀ (β : ℝ) {y z : ℚ_[p]}, y ∈ sphere p 0 0 → z ∈ innerSet p 0 → ‖y - z‖ₑ ^ β = 1 :=
    fun β {y z} hy hz ↦ enorm_rpow_of_norm_one p (norm_sub_sphere_inner p hy hz) β
  have bAAA : box3 p (innerSet p 0) (innerSet p 0) (innerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = J3E p a₁ a₂ a₃ β₁₂ β₁₃ β₂₃ := by
    rw [box3_congr p hN hN hN (F' := triF p (pw p 0 a₁) (pw p 0 a₂) (pw p 0 a₃) β₁₂ β₁₃ β₂₃)
      fun x hx y hy z hz ↦ ?_,
      box3_inner_cluster p 0 h.a1 h.a2 h.a3 h.g12 h.g13 h.g23 h.ta12 h.ta13 h.ta23 h.tg h.qa]
    simp only [triF, hcN _ _ hx, hcN _ _ hy, hcN _ _ hz]
  have bAAB : box3 p (innerSet p 0) (innerSet p 0) (sphere p 0 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = S1E p b₃ * J2E p a₁ a₂ β₁₂ := by
    rw [box3_factor_right p hN hN hV (measurable_cen p a₃ b₃)
      (meas2_duoF p (measurable_pw p 0 a₁) (measurable_pw p 0 a₂) β₁₂) (fun x hx y hy z hz ↦ ?_),
      lintegral_cen_sphere p a₃ h.b3, box2_inner_cluster p 0 h.a1 h.a2 h.g12 h.ta12]
    simp only [triF, duoF, hcN _ _ hx, hcN _ _ hy, hNV β₁₃ hx hz, hNV β₂₃ hy hz]
    ring
  have bABA : box3 p (innerSet p 0) (sphere p 0 0) (innerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = S1E p b₂ * J2E p a₁ a₃ β₁₃ := by
    rw [box3_factor_mid p hN hV hN (measurable_cen p a₂ b₂)
      (meas2_duoF p (measurable_pw p 0 a₁) (measurable_pw p 0 a₃) β₁₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_cen_sphere p a₂ h.b2, box2_inner_cluster p 0 h.a1 h.a3 h.g13 h.ta13]
    simp only [triF, duoF, hcN _ _ hx, hcN _ _ hz, hNV β₁₂ hx hy, hVN β₂₃ hy hz]
    ring
  have bBAA : box3 p (sphere p 0 0) (innerSet p 0) (innerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = S1E p b₁ * J2E p a₂ a₃ β₂₃ := by
    rw [box3_factor_left p hV hN hN (measurable_cen p a₁ b₁)
      (meas2_duoF p (measurable_pw p 0 a₂) (measurable_pw p 0 a₃) β₂₃) (fun x hx y hy z hz ↦ ?_),
      lintegral_cen_sphere p a₁ h.b1, box2_inner_cluster p 0 h.a2 h.a3 h.g23 h.ta23]
    simp only [triF, duoF, hcN _ _ hy, hcN _ _ hz, hVN β₁₂ hx hy, hVN β₁₃ hx hz]
    ring
  have bABB : box3 p (innerSet p 0) (sphere p 0 0) (sphere p 0 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ivE p a₁ * S2E p b₂ b₃ β₂₃ := by
    rw [box3_factor_left p hN hV hV (measurable_pw p 0 a₁)
      (meas2_duoF p (measurable_cen p a₂ b₂) (measurable_cen p a₃ b₃) β₂₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p 0 h.a1, box2_cen_sphere p a₂ a₃ h.b2 h.b3 h.g23 h.tb23]
    simp only [triF, duoF, hcN _ _ hx, hNV β₁₂ hx hy, hNV β₁₃ hx hz]
    ring
  have bBAB : box3 p (sphere p 0 0) (innerSet p 0) (sphere p 0 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ivE p a₂ * S2E p b₁ b₃ β₁₃ := by
    rw [box3_factor_mid p hV hN hV (measurable_pw p 0 a₂)
      (meas2_duoF p (measurable_cen p a₁ b₁) (measurable_cen p a₃ b₃) β₁₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p 0 h.a2, box2_cen_sphere p a₁ a₃ h.b1 h.b3 h.g13 h.tb13]
    simp only [triF, duoF, hcN _ _ hy, hVN β₁₂ hx hy, hNV β₂₃ hy hz]
    ring
  have bBBA : box3 p (sphere p 0 0) (sphere p 0 0) (innerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ivE p a₃ * S2E p b₁ b₂ β₁₂ := by
    rw [box3_factor_right p hV hV hN (measurable_pw p 0 a₃)
      (meas2_duoF p (measurable_cen p a₁ b₁) (measurable_cen p a₂ b₂) β₁₂)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_inner p 0 h.a3, box2_cen_sphere p a₁ a₂ h.b1 h.b2 h.g12 h.tb12]
    simp only [triF, duoF, hcN _ _ hz, hVN β₁₃ hx hz, hVN β₂₃ hy hz]
    ring
  rw [ball_zero_eq_union, box3_union_cube p hF hV (disjoint_inner_sphere p 0), bAAA, bAAB, bABA,
    bABB, bBAA, bBAB, bBBA, box3_cen_sphere p h, U3E]
  ring

/-- **The 64 boxes of six legs.** Three variables over `ℚ_p`: each outside the closed unit ball,
in the class of `0`, in the class of `1`, or in one of the other `p - 2` classes. -/
theorem box3_cen_univ {a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ : ℝ}
    (h : Dom6 a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃) :
    box3 p univ univ univ (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = A6E p a₁ a₂ a₃ b₁ b₂ b₃ β₁₂ β₁₃ β₂₃ := by
  have hF : Meas3 p (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃) :=
    meas3_triF p (measurable_cen p _ _) (measurable_cen p _ _) (measurable_cen p _ _) _ _ _
  have hO : MeasurableSet (outerSet p 0) := measurableSet_outerSet p 0
  have hU : MeasurableSet (ball p 0 0) := measurableSet_ball p 0 0
  have hcO : ∀ (a b : ℝ) {x : ℚ_[p]}, x ∈ outerSet p 0 → cen p a b x = pw p 0 (a + b) x :=
    fun a b x hx ↦ cen_outer p hx
  have hOU : ∀ (β : ℝ) {x y : ℚ_[p]}, x ∈ outerSet p 0 → y ∈ ball p 0 0 →
      ‖x - y‖ₑ ^ β = pw p 0 β x := fun β x y hx hy ↦ by
    rw [pw, enorm_congr p (norm_sub_outer_ball p hx (by simpa [ball] using hy))]
  have hUO : ∀ (β : ℝ) {x y : ℚ_[p]}, x ∈ ball p 0 0 → y ∈ outerSet p 0 →
      ‖x - y‖ₑ ^ β = pw p 0 β y := fun β x y hx hy ↦ by
    rw [enorm_sub_rev]
    exact hOU β hy hx
  have hadd : ∀ (a b : ℝ) {x : ℚ_[p]}, x ∈ outerSet p 0 →
      pw p 0 (a + b) x = pw p 0 a x * pw p 0 b x := fun a b x hx ↦
    enorm_rpow_add p (norm_pos_of_outer p hx) a b
  have bAAA : box3 p (outerSet p 0) (outerSet p 0) (outerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = K3E p (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) β₁₂ β₁₃ β₂₃ := by
    rw [box3_congr p hO hO hO
      (F' := triF p (pw p 0 (a₁ + b₁)) (pw p 0 (a₂ + b₂)) (pw p 0 (a₃ + b₃)) β₁₂ β₁₃ β₂₃)
      fun x hx y hy z hz ↦ ?_,
      box3_outer_cluster p 0 h.g12 h.g13 h.g23 h.tg h.o1 h.o2 h.o3 (by linarith [h.o23])
        (by linarith [h.o13]) (by linarith [h.o12]) (by linarith [h.oo])]
    simp only [triF, hcO _ _ hx, hcO _ _ hy, hcO _ _ hz]
  have bAAB : box3 p (outerSet p 0) (outerSet p 0) (ball p 0 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = U1E p a₃ b₃ * K2E p (a₁ + b₁ + β₁₃) (a₂ + b₂ + β₂₃) β₁₂ := by
    rw [box3_factor_right p hO hO hU (measurable_cen p a₃ b₃)
      (meas2_duoF p (measurable_pw p 0 (a₁ + b₁ + β₁₃)) (measurable_pw p 0 (a₂ + b₂ + β₂₃)) β₁₂)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_cen_ball p h.a3 h.b3,
      box2_outer_cluster p 0 h.g12 (by linarith [h.o1]) (by linarith [h.o2])
        (by linarith [h.o12])]
    simp only [triF, duoF]
    rw [hcO _ _ hx, hcO _ _ hy, hOU β₁₃ hx hz, hOU β₂₃ hy hz, hadd (a₁ + b₁) β₁₃ hx,
      hadd (a₂ + b₂) β₂₃ hy]
    ring
  have bABA : box3 p (outerSet p 0) (ball p 0 0) (outerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = U1E p a₂ b₂ * K2E p (a₁ + b₁ + β₁₂) (a₃ + b₃ + β₂₃) β₁₃ := by
    rw [box3_factor_mid p hO hU hO (measurable_cen p a₂ b₂)
      (meas2_duoF p (measurable_pw p 0 (a₁ + b₁ + β₁₂)) (measurable_pw p 0 (a₃ + b₃ + β₂₃)) β₁₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_cen_ball p h.a2 h.b2,
      box2_outer_cluster p 0 h.g13 (by linarith [h.o1]) (by linarith [h.o3])
        (by linarith [h.o13])]
    simp only [triF, duoF]
    rw [hcO _ _ hx, hcO _ _ hz, hOU β₁₂ hx hy, hUO β₂₃ hy hz, hadd (a₁ + b₁) β₁₂ hx,
      hadd (a₃ + b₃) β₂₃ hz]
    ring
  have bBAA : box3 p (ball p 0 0) (outerSet p 0) (outerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = U1E p a₁ b₁ * K2E p (a₂ + b₂ + β₁₂) (a₃ + b₃ + β₁₃) β₂₃ := by
    rw [box3_factor_left p hU hO hO (measurable_cen p a₁ b₁)
      (meas2_duoF p (measurable_pw p 0 (a₂ + b₂ + β₁₂)) (measurable_pw p 0 (a₃ + b₃ + β₁₃)) β₂₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_cen_ball p h.a1 h.b1,
      box2_outer_cluster p 0 h.g23 (by linarith [h.o2]) (by linarith [h.o3])
        (by linarith [h.o23])]
    simp only [triF, duoF]
    rw [hcO _ _ hy, hcO _ _ hz, hUO β₁₂ hx hy, hUO β₁₃ hx hz, hadd (a₂ + b₂) β₁₂ hy,
      hadd (a₃ + b₃) β₁₃ hz]
    ring
  have bABB : box3 p (outerSet p 0) (ball p 0 0) (ball p 0 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ovE p (a₁ + b₁ + β₁₂ + β₁₃) * U2E p a₂ b₂ a₃ b₃ β₂₃ := by
    rw [box3_factor_left p hO hU hU (measurable_pw p 0 (a₁ + b₁ + β₁₂ + β₁₃))
      (meas2_duoF p (measurable_cen p a₂ b₂) (measurable_cen p a₃ b₃) β₂₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_outer p 0 h.o1, box2_cen_ball p h.a2 h.b2 h.a3 h.b3 h.g23 h.ta23 h.tb23]
    simp only [triF, duoF]
    rw [hcO _ _ hx, hOU β₁₂ hx hy, hOU β₁₃ hx hz, hadd (a₁ + b₁ + β₁₂) β₁₃ hx,
      hadd (a₁ + b₁) β₁₂ hx]
    ring
  have bBAB : box3 p (ball p 0 0) (outerSet p 0) (ball p 0 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ovE p (a₂ + b₂ + β₁₂ + β₂₃) * U2E p a₁ b₁ a₃ b₃ β₁₃ := by
    rw [box3_factor_mid p hU hO hU (measurable_pw p 0 (a₂ + b₂ + β₁₂ + β₂₃))
      (meas2_duoF p (measurable_cen p a₁ b₁) (measurable_cen p a₃ b₃) β₁₃)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_outer p 0 h.o2, box2_cen_ball p h.a1 h.b1 h.a3 h.b3 h.g13 h.ta13 h.tb13]
    simp only [triF, duoF]
    rw [hcO _ _ hy, hUO β₁₂ hx hy, hOU β₂₃ hy hz, hadd (a₂ + b₂ + β₁₂) β₂₃ hy,
      hadd (a₂ + b₂) β₁₂ hy]
    ring
  have bBBA : box3 p (ball p 0 0) (ball p 0 0) (outerSet p 0)
      (triF p (cen p a₁ b₁) (cen p a₂ b₂) (cen p a₃ b₃) β₁₂ β₁₃ β₂₃)
      = ovE p (a₃ + b₃ + β₁₃ + β₂₃) * U2E p a₁ b₁ a₂ b₂ β₁₂ := by
    rw [box3_factor_right p hU hU hO (measurable_pw p 0 (a₃ + b₃ + β₁₃ + β₂₃))
      (meas2_duoF p (measurable_cen p a₁ b₁) (measurable_cen p a₂ b₂) β₁₂)
      (fun x hx y hy z hz ↦ ?_),
      lintegral_pw_outer p 0 h.o3, box2_cen_ball p h.a1 h.b1 h.a2 h.b2 h.g12 h.ta12 h.tb12]
    simp only [triF, duoF]
    rw [hcO _ _ hz, hUO β₁₃ hx hz, hUO β₂₃ hy hz, hadd (a₃ + b₃ + β₁₃) β₂₃ hz,
      hadd (a₃ + b₃) β₁₃ hz]
    ring
  rw [univ_eq_outer_union_ball, box3_union_cube p hF hU (disjoint_outer_ball p), bAAA, bAAB, bABA,
    bABB, bBAA, bBAB, bBBA, box3_cen_ball p h, A6E]
  ring

/-- The integrand of six legs, with values in `[0, ∞]`: the legs `1, …, 6` at
`0, x, y, z, 1, ∞`. -/
def sixLeg (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) (x y z : ℚ_[p]) : ℝ≥0∞ :=
  ‖x‖ₑ ^ e12 * ‖y‖ₑ ^ e13 * ‖z‖ₑ ^ e14 * ‖1 - x‖ₑ ^ e25 * ‖1 - y‖ₑ ^ e35 * ‖1 - z‖ₑ ^ e45
    * ‖x - y‖ₑ ^ e23 * ‖x - z‖ₑ ^ e24 * ‖y - z‖ₑ ^ e34

lemma sixLeg_eq_triF (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) :
    sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34
      = triF p (cen p e12 e25) (cen p e13 e35) (cen p e14 e45) e23 e24 e34 := by
  funext x y z
  simp only [sixLeg, triF, cen]
  ring

/-- **Six legs in `[0, ∞]`, as the sum of the 64 boxes.** -/
theorem lintegral_sixLeg_boxes {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (h : Dom6 e12 e13 e14 e25 e35 e45 e23 e24 e34) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34 x y z
        ∂(haarQp p) ∂(haarQp p) ∂(haarQp p)
      = A6E p e12 e13 e14 e25 e35 e45 e23 e24 e34 := by
  rw [← box3_cen_univ p h, sixLeg_eq_triF]
  simp only [box3, Measure.restrict_univ]

/-! ## Part 13. The 64 boxes are the 236 strata -/

/-- The weight of a channel of exponent `X` at the place `p`. -/
def wR (X : ℝ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) ^ X - 1)

lemma innerVal_eq_wR (s : ℝ) : innerVal p s = (p : ℝ)⁻¹ * wR p (s + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := (p_pos p).ne'
  have h : 1 - (p : ℝ)⁻¹ = (p : ℝ)⁻¹ * ((p : ℝ) - 1) := by field_simp
  rw [innerVal, wR, h, mul_div_assoc]

lemma outerVal_eq_wR (s : ℝ) : outerVal p s = (p : ℝ)⁻¹ * wR p (-(s + 1)) := by
  have hp0 : (p : ℝ) ≠ 0 := (p_pos p).ne'
  have h : 1 - (p : ℝ)⁻¹ = (p : ℝ)⁻¹ * ((p : ℝ) - 1) := by field_simp
  rw [outerVal, wR, h, mul_div_assoc]

/-- The 25 channel exponents of six legs in terms of the nine exponents of the integrand, in the
order of `chan6List`: the legs `1, …, 6` at `0, x, y, z, 1, ∞`. -/
def kin6 (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) : ℕ → ℝ
  | 0 => e12 + 1
  | 1 => e13 + 1
  | 2 => e14 + 1
  | 3 => -(e12 + e13 + e14 + e25 + e35 + e45 + e23 + e24 + e34) - 3
  | 4 => e25 + e35 + e45 + e23 + e24 + e34 + 3
  | 5 => e23 + 1
  | 6 => e24 + 1
  | 7 => e25 + 1
  | 8 => -(e12 + e25 + e23 + e24) - 1
  | 9 => e34 + 1
  | 10 => e35 + 1
  | 11 => -(e13 + e35 + e23 + e34) - 1
  | 12 => e45 + 1
  | 13 => -(e14 + e45 + e24 + e34) - 1
  | 14 => e12 + e13 + e14 + e23 + e24 + e34 + 3
  | 15 => e12 + e13 + e23 + 2
  | 16 => e12 + e14 + e24 + 2
  | 17 => -(e13 + e14 + e35 + e45 + e23 + e24 + e34) - 2
  | 18 => e35 + e45 + e34 + 2
  | 19 => e13 + e14 + e34 + 2
  | 20 => -(e12 + e14 + e25 + e45 + e23 + e24 + e34) - 2
  | 21 => e25 + e45 + e24 + 2
  | 22 => -(e12 + e13 + e25 + e35 + e23 + e24 + e34) - 2
  | 23 => e25 + e35 + e23 + 2
  | 24 => e23 + e24 + e34 + 2
  | _ => 1

/-- The domain in the 25 channel exponents is the domain in the exponents of the integrand. -/
lemma dom6_of_kin6 {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (hpos : ∀ k < 25, 0 < kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34 k) :
    Dom6 e12 e13 e14 e25 e35 e45 e23 e24 e34 := by
  have h0 := hpos 0 (by norm_num)
  have h1 := hpos 1 (by norm_num)
  have h2 := hpos 2 (by norm_num)
  have h3 := hpos 3 (by norm_num)
  have h4 := hpos 4 (by norm_num)
  have h5 := hpos 5 (by norm_num)
  have h6 := hpos 6 (by norm_num)
  have h7 := hpos 7 (by norm_num)
  have h8 := hpos 8 (by norm_num)
  have h9 := hpos 9 (by norm_num)
  have h10 := hpos 10 (by norm_num)
  have h11 := hpos 11 (by norm_num)
  have h12 := hpos 12 (by norm_num)
  have h13 := hpos 13 (by norm_num)
  have h14 := hpos 14 (by norm_num)
  have h15 := hpos 15 (by norm_num)
  have h16 := hpos 16 (by norm_num)
  have h17 := hpos 17 (by norm_num)
  have h18 := hpos 18 (by norm_num)
  have h19 := hpos 19 (by norm_num)
  have h20 := hpos 20 (by norm_num)
  have h21 := hpos 21 (by norm_num)
  have h22 := hpos 22 (by norm_num)
  have h23 := hpos 23 (by norm_num)
  have h24 := hpos 24 (by norm_num)
  simp only [kin6] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [kin6] at h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  constructor <;> linarith

lemma coe_toNNReal_innerVal {s : ℝ} (hs : 0 < s + 1) :
    ((innerVal p s).toNNReal : ℝ) = (p : ℝ)⁻¹ * wR p (s + 1) := by
  rw [Real.coe_toNNReal _ (innerVal_nonneg p hs), innerVal_eq_wR]

lemma coe_toNNReal_outerVal {s : ℝ} (hs : s + 1 < 0) :
    ((outerVal p s).toNNReal : ℝ) = (p : ℝ)⁻¹ * wR p (-(s + 1)) := by
  rw [Real.coe_toNNReal _ (outerVal_nonneg p hs), outerVal_eq_wR]

lemma coe_toNNReal_fr2 : ((1 - 2 * (p : ℝ)⁻¹).toNNReal : ℝ) = 1 - 2 * (p : ℝ)⁻¹ :=
  Real.coe_toNNReal _ (one_sub_two_inv_nonneg p)

lemma coe_toNNReal_f23 :
    (((1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹)).toNNReal : ℝ)
      = (1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹) :=
  Real.coe_toNNReal _ (f23_nonneg p)

lemma coe_toNNReal_f234 :
    (((1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹) * (1 - 4 * (p : ℝ)⁻¹)).toNNReal : ℝ)
      = (1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹) * (1 - 4 * (p : ℝ)⁻¹) :=
  Real.coe_toNNReal _ (f234_nonneg p)

lemma coe_inner_chan {s X : ℝ} (hs : 0 < s + 1) (hX : X = s + 1) :
    ((innerVal p s).toNNReal : ℝ) = (p : ℝ)⁻¹ * wR p X := by
  rw [hX]
  exact coe_toNNReal_innerVal p hs

lemma coe_outer_chan {s X : ℝ} (hs : s + 1 < 0) (hX : X = -(s + 1)) :
    ((outerVal p s).toNNReal : ℝ) = (p : ℝ)⁻¹ * wR p X := by
  rw [hX]
  exact coe_toNNReal_outerVal p hs

/-- **THE 64 BOXES ARE THE 236 STRATA, in `ℝ≥0`.** On the domain, the sum of the boxes is a number
of `ℝ≥0`, and that number is the six-leg amplitude of `KampyleAdelicAmplitudes`: `p⁻³` times the sum
over the 236 strata at the weights of the 25 channels. -/
theorem exists_nnreal_amp6 {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (h : Dom6 e12 e13 e14 e25 e35 e45 e23 e24 e34) :
    ∃ n : ℝ≥0, A6E p e12 e13 e14 e25 e35 e45 e23 e24 e34 = (n : ℝ≥0∞)
      ∧ (n : ℝ) = amp6Finite p (kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34) := by
  refine ⟨?n, ?h1, ?h2⟩
  case h1 =>
    simp only [A6E, U3E, S3E, U2E, S2E, U1E, S1E, J3E, K3E, J2E, K2E, ivE, ovE, frE, f23E,
      f234E, ENNReal.ofReal]
    norm_cast
  case h2 =>
    have hp0 : (p : ℝ) ≠ 0 := (p_pos p).ne'
    set K := kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34 with hK
    -- the 28 atoms of the boxes, each at the weight of its channel
    have i0 := coe_inner_chan p (s := e12) (X := K 0) h.a1 (by simp only [hK, kin6])
    have i1 := coe_inner_chan p (s := e13) (X := K 1) h.a2 (by simp only [hK, kin6])
    have i2 := coe_inner_chan p (s := e14) (X := K 2) h.a3 (by simp only [hK, kin6])
    have i5 := coe_inner_chan p (s := e23) (X := K 5) h.g12 (by simp only [hK, kin6])
    have i6 := coe_inner_chan p (s := e24) (X := K 6) h.g13 (by simp only [hK, kin6])
    have i7 := coe_inner_chan p (s := e25) (X := K 7) h.b1 (by simp only [hK, kin6])
    have i9 := coe_inner_chan p (s := e34) (X := K 9) h.g23 (by simp only [hK, kin6])
    have i10 := coe_inner_chan p (s := e35) (X := K 10) h.b2 (by simp only [hK, kin6])
    have i12 := coe_inner_chan p (s := e45) (X := K 12) h.b3 (by simp only [hK, kin6])
    have i15 := coe_inner_chan p (s := e12 + e13 + e23 + 1) (X := K 15)
      (by linarith [h.ta12]) (by simp only [hK, kin6]; ring)
    have i16 := coe_inner_chan p (s := e12 + e14 + e24 + 1) (X := K 16)
      (by linarith [h.ta13]) (by simp only [hK, kin6]; ring)
    have i19 := coe_inner_chan p (s := e13 + e14 + e34 + 1) (X := K 19)
      (by linarith [h.ta23]) (by simp only [hK, kin6]; ring)
    have i24 := coe_inner_chan p (s := e23 + e24 + e34 + 1) (X := K 24)
      (by linarith [h.tg]) (by simp only [hK, kin6]; ring)
    have i23 := coe_inner_chan p (s := e25 + e35 + e23 + 1) (X := K 23)
      (by linarith [h.tb12]) (by simp only [hK, kin6]; ring)
    have i21 := coe_inner_chan p (s := e25 + e45 + e24 + 1) (X := K 21)
      (by linarith [h.tb13]) (by simp only [hK, kin6]; ring)
    have i18 := coe_inner_chan p (s := e35 + e45 + e34 + 1) (X := K 18)
      (by linarith [h.tb23]) (by simp only [hK, kin6]; ring)
    have i14 := coe_inner_chan p (s := e12 + e13 + e14 + e23 + e24 + e34 + 2) (X := K 14)
      (by linarith [h.qa]) (by simp only [hK, kin6]; ring)
    have i4 := coe_inner_chan p (s := e25 + e35 + e45 + e23 + e24 + e34 + 2) (X := K 4)
      (by linarith [h.qb]) (by simp only [hK, kin6]; ring)
    have o8 := coe_outer_chan p (s := e12 + e25 + e23 + e24) (X := K 8)
      (by linarith [h.o1]) (by simp only [hK, kin6]; ring)
    have o8' := coe_outer_chan p (s := e12 + e25 + e24 + e23) (X := K 8)
      (by linarith [h.o1]) (by simp only [hK, kin6]; ring)
    have o11 := coe_outer_chan p (s := e13 + e35 + e23 + e34) (X := K 11)
      (by linarith [h.o2]) (by simp only [hK, kin6]; ring)
    have o11' := coe_outer_chan p (s := e13 + e35 + e34 + e23) (X := K 11)
      (by linarith [h.o2]) (by simp only [hK, kin6]; ring)
    have o13 := coe_outer_chan p (s := e14 + e45 + e24 + e34) (X := K 13)
      (by linarith [h.o3]) (by simp only [hK, kin6]; ring)
    have o13' := coe_outer_chan p (s := e14 + e45 + e34 + e24) (X := K 13)
      (by linarith [h.o3]) (by simp only [hK, kin6]; ring)
    have o22 := coe_outer_chan p (s := e12 + e25 + e24 + (e13 + e35 + e34) + e23 + 1)
      (X := K 22) (by linarith [h.o12]) (by simp only [hK, kin6]; ring)
    have o20 := coe_outer_chan p (s := e12 + e25 + e23 + (e14 + e45 + e34) + e24 + 1)
      (X := K 20) (by linarith [h.o13]) (by simp only [hK, kin6]; ring)
    have o17 := coe_outer_chan p (s := e13 + e35 + e23 + (e14 + e45 + e24) + e34 + 1)
      (X := K 17) (by linarith [h.o23]) (by simp only [hK, kin6]; ring)
    have o3 := coe_outer_chan p
      (s := e12 + e25 + (e13 + e35) + (e14 + e45) + e23 + e24 + e34 + 2) (X := K 3)
      (by linarith [h.oo]) (by simp only [hK, kin6]; ring)
    simp only [NNReal.coe_add, NNReal.coe_mul, i0, i1, i2, i5, i6, i7, i9, i10, i12, i15, i16,
      i19, i24, i23, i21, i18, i14, i4, o8, o8', o11, o11', o13, o13', o22, o20, o17, o3,
      coe_toNNReal_fr2, coe_toNNReal_f23, coe_toNNReal_f234]
    rw [show amp6Finite p K = ((p : ℝ) ^ 3)⁻¹ * tree6 (p : ℝ) (fun i ↦ wR p (K i)) from rfl]
    simp only [tree6, pairs6_eq, triples6_eq, strata6_2_eq, strata6_3_eq, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    field_simp
    ring

/-- **THE 64 BOXES ARE THE 236 STRATA.** On the domain, the sum of the boxes is the six-leg
amplitude. -/
theorem a6E_eq_amp6 {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (h : Dom6 e12 e13 e14 e25 e35 e45 e23 e24 e34) :
    A6E p e12 e13 e14 e25 e35 e45 e23 e24 e34
      = ENNReal.ofReal (amp6Finite p (kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34)) := by
  obtain ⟨n, hn1, hn2⟩ := exists_nnreal_amp6 p h
  rw [hn1, ← hn2, ENNReal.ofReal_coe_nnreal]

/-- On the domain the six-leg amplitude is not negative. -/
theorem amp6Finite_nonneg {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (h : Dom6 e12 e13 e14 e25 e35 e45 e23 e24 e34) :
    0 ≤ amp6Finite p (kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34) := by
  obtain ⟨n, -, hn2⟩ := exists_nnreal_amp6 p h
  rw [← hn2]
  exact n.2

/-- **G6-g3. SIX LEGS.** For nine real exponents whose 25 channel exponents `kin6` are positive,
the iterated integral over `ℚ_p` three times of the integrand of six legs is the six-leg amplitude
of `KampyleAdelicAmplitudes`: the sum over the 236 strata. -/
theorem lintegral_sixLeg {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (hpos : ∀ k < 25, 0 < kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34 k) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34 x y z
        ∂(haarQp p) ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (amp6Finite p (kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34)) := by
  have h := dom6_of_kin6 hpos
  rw [lintegral_sixLeg_boxes p h, a6E_eq_amp6 p h]

/-- The domain of `lintegral_sixLeg` is not empty: at the nine exponents `-2/5` the fifteen
channel exponents of two legs are `3/5` and the ten of three legs are `4/5`. -/
theorem lintegral_sixLeg_symm :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, sixLeg p (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5)
        (-2 / 5) (-2 / 5) x y z ∂(haarQp p) ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (amp6Finite p (fun k ↦ if k < 15 then 3 / 5 else 4 / 5)) := by
  have hk : ∀ k < 25, kin6 (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5)
      (-2 / 5) k = if k < 15 then (3 / 5 : ℝ) else 4 / 5 := by
    intro k hk
    interval_cases k <;> simp only [kin6] <;> norm_num
  have hpos : ∀ k < 25, 0 < kin6 (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5) (-2 / 5)
      (-2 / 5) (-2 / 5) k := by
    intro k hk'
    rw [hk k hk']
    split_ifs <;> norm_num
  rw [lintegral_sixLeg p hpos]
  congr 1
  unfold amp6Finite
  congr 1
  exact tree6_congr _ fun k hk' ↦ by simp only [hk k hk']

/-- For a symmetric matrix of edge exponents with zero diagonal and the six Möbius conditions,
the 25 channel exponents of `chan6OfEdge` are the 25 forms of `kin6` in the nine exponents of the
integrand: the five edges at the sixth leg and the edge of the first and the fifth are fixed by
the conditions. -/
lemma chan6OfEdge_eq_kin6 (e : Fin 6 → Fin 6 → ℝ) (hsymm : ∀ i j, e i j = e j i)
    (hdiag : ∀ i, e i i = 0) (hmob : ∀ i, ∑ j, e i j = -2) (k : ℕ) (hk : k < 25) :
    chan6OfEdge e k
      = kin6 (e 0 1) (e 0 2) (e 0 3) (e 1 4) (e 2 4) (e 3 4) (e 1 2) (e 1 3) (e 2 3) k := by
  have m0 := hmob 0
  have m1 := hmob 1
  have m2 := hmob 2
  have m3 := hmob 3
  have m4 := hmob 4
  have m5 := hmob 5
  simp only [Fin.sum_univ_six] at m0 m1 m2 m3 m4 m5
  have d0 := hdiag 0
  have d1 := hdiag 1
  have d2 := hdiag 2
  have d3 := hdiag 3
  have d4 := hdiag 4
  have d5 := hdiag 5
  have s10 := hsymm 1 0
  have s20 := hsymm 2 0
  have s21 := hsymm 2 1
  have s30 := hsymm 3 0
  have s31 := hsymm 3 1
  have s32 := hsymm 3 2
  have s40 := hsymm 4 0
  have s41 := hsymm 4 1
  have s42 := hsymm 4 2
  have s43 := hsymm 4 3
  have s50 := hsymm 5 0
  have s51 := hsymm 5 1
  have s52 := hsymm 5 2
  have s53 := hsymm 5 3
  have s54 := hsymm 5 4
  interval_cases k <;> simp only [chan6OfEdge, kin6] <;> linarith

/-- **G6-g3, for a matrix of edge exponents.** Symmetric, zero on the diagonal, the six Möbius
conditions, the 25 channel exponents positive: the triple integral at the nine exponents of the
edges among `0, x, y, z, 1` is the six-leg amplitude at `chan6OfEdge e`. -/
theorem lintegral_sixLeg_edge (e : Fin 6 → Fin 6 → ℝ) (hsymm : ∀ i j, e i j = e j i)
    (hdiag : ∀ i, e i i = 0) (hmob : ∀ i, ∑ j, e i j = -2)
    (hpos : ∀ k < 25, 0 < chan6OfEdge e k) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, sixLeg p (e 0 1) (e 0 2) (e 0 3) (e 1 4) (e 2 4) (e 3 4) (e 1 2) (e 1 3)
        (e 2 3) x y z ∂(haarQp p) ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (amp6Finite p (chan6OfEdge e)) := by
  have hk := chan6OfEdge_eq_kin6 e hsymm hdiag hmob
  rw [lintegral_sixLeg p fun k hk' ↦ by rw [← hk k hk']; exact hpos k hk']
  congr 1
  unfold amp6Finite
  congr 1
  exact tree6_congr _ fun k hk' ↦ by simp only [hk k hk']

lemma edgeG_diag (A B C D δ : ℝ) (i : Fin 6) : edgeG A B C D δ i i = 0 := by
  fin_cases i <;> simp [edgeG]

/-- **G6-g4. THEOREM G AS AN INTEGRAL.** On the family `G`, wherever its 25 channel exponents are
positive, the triple integral over `ℚ_p` of the integrand of six legs is the product of the nine
local gamma factors of Theorem G. -/
theorem theorem_G_integral (A B C D δ : ℝ)
    (hpos : ∀ k < 25, 0 < chan6OfEdge (edgeG A B C D δ) k) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, sixLeg p A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B)
        (A + B - D + δ) x y z ∂(haarQp p) ∂(haarQp p) ∂(haarQp p)
      = ENNReal.ofReal (gammaFinite p (1 + C) * gammaFinite p (-1 - A - B - C)
          * gammaFinite p (1 + D) * gammaFinite p (B - D) * gammaFinite p (1 + A + B - D + δ)
          * gammaFinite p (D - B - δ) * gammaFinite p (1 + A + B + C - D)
          * gammaFinite p (-1 - A - B - C + D - δ) * gammaFinite p (1 + δ)) := by
  obtain ⟨hsymm, hmob, -, -, -, -⟩ := edgeG_mobius_and_family A B C D δ
  have h := lintegral_sixLeg_edge p (edgeG A B C D δ) hsymm (edgeG_diag A B C D δ) hmob hpos
  rw [theorem_G_finite (p_pos p) (one_lt_p p).ne' A B C D δ fun k hk ↦ (hpos k hk).ne'] at h
  have e01 : edgeG A B C D δ 0 1 = A := by simp [edgeG]
  have e02 : edgeG A B C D δ 0 2 = 0 := by simp [edgeG]
  have e03 : edgeG A B C D δ 0 3 = B := by simp [edgeG]
  have e14 : edgeG A B C D δ 1 4 = -1 + B - D := by simp [edgeG]
  have e24 : edgeG A B C D δ 2 4 = -2 - A - 2 * B - C + D - δ := by simp [edgeG]
  have e34 : edgeG A B C D δ 3 4 = 0 := by simp [edgeG]
  have e12 : edgeG A B C D δ 1 2 = D := by simp [edgeG]
  have e13 : edgeG A B C D δ 1 3 = -1 - A - B := by simp [edgeG]
  have e23 : edgeG A B C D δ 2 3 = A + B - D + δ := by simp [edgeG]
  rw [e01, e02, e03, e14, e24, e34, e12, e13, e23] at h
  exact h

/-- The domain of `theorem_G_integral` is not empty. -/
theorem theoremG_domain_witness :
    ∀ k < 25, 0 < chan6OfEdge (edgeG (-1 / 2) (-1 / 5) (-1 / 2) (-3 / 5) (-1 / 2)) k := by
  intro k hk
  interval_cases k <;> simp [chan6OfEdge, edgeG] <;> norm_num

/-- On the domain of the integral the parameter `δ` of the family `G` is negative: `B - D` and
`D - B - δ` are both channel exponents. -/
theorem theoremG_domain_delta_neg {A B C D δ : ℝ}
    (hpos : ∀ k < 25, 0 < chan6OfEdge (edgeG A B C D δ) k) : δ < 0 := by
  have h7 := hpos 7 (by norm_num)
  have h13 := hpos 13 (by norm_num)
  simp [chan6OfEdge, edgeG] at h7 h13
  linarith

/-- **G6-g4.** The zero family `F` (`δ = 0`) does not meet the domain of the integral. -/
theorem theoremF_not_in_domain (A B C D : ℝ) :
    ¬ ∀ k < 25, 0 < chan6OfEdge (edgeG A B C D 0) k := fun h ↦
  lt_irrefl _ (theoremG_domain_delta_neg h)

/-! ## Part 14. The Bochner integrals of five and of six legs -/

/-- The product measure on pairs of `p`-adic numbers. -/
abbrev haar2 : Measure (ℚ_[p] × ℚ_[p]) := (haarQp p).prod (haarQp p)

lemma ae_ne_haarQp (c : ℚ_[p]) : ∀ᵐ x ∂(haarQp p), x ≠ c := by
  rw [ae_iff]
  simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
  exact haar_singleton p c

lemma ofReal_norm_rpow {x : ℚ_[p]} (hx : x ≠ 0) (e : ℝ) :
    ENNReal.ofReal (‖x‖ ^ e) = ‖x‖ₑ ^ e := by
  rw [← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hx), ofReal_norm]

/-- Almost every pair has two distinct entries. -/
lemma ae_fst_ne_snd : ∀ᵐ q ∂(haar2 p), q.1 ≠ q.2 := by
  have hm : MeasurableSet {q : ℚ_[p] × ℚ_[p] | q.1 ≠ q.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  rw [haar2, Measure.ae_prod_iff_ae_ae hm]
  exact ae_of_all _ fun x ↦ (ae_ne_haarQp p x).mono fun y hy ↦ hy.symm

/-- The integrand of five legs with real values, on the product. -/
def fiveLegReal (e12 e13 e24 e34 e23 : ℝ) (q : ℚ_[p] × ℚ_[p]) : ℝ :=
  ‖q.1‖ ^ e12 * ‖q.2‖ ^ e13 * ‖1 - q.1‖ ^ e24 * ‖1 - q.2‖ ^ e34 * ‖q.1 - q.2‖ ^ e23

lemma measurable_fiveLegReal (e12 e13 e24 e34 e23 : ℝ) :
    Measurable (fiveLegReal p e12 e13 e24 e34 e23) := by
  unfold fiveLegReal
  fun_prop

lemma fiveLegReal_nonneg (e12 e13 e24 e34 e23 : ℝ) (q : ℚ_[p] × ℚ_[p]) :
    0 ≤ fiveLegReal p e12 e13 e24 e34 e23 q := by
  unfold fiveLegReal
  positivity

/-- Off the five lines where two of the points meet, the real integrand of five legs is the
integrand with values in `[0, ∞]`. -/
lemma ofReal_fiveLegReal_ae (e12 e13 e24 e34 e23 : ℝ) :
    (fun q : ℚ_[p] × ℚ_[p] ↦ ENNReal.ofReal (fiveLegReal p e12 e13 e24 e34 e23 q))
      =ᵐ[haar2 p] fun q ↦ fiveLeg p e12 e13 e24 e34 e23 q.1 q.2 := by
  have hx0 : ∀ᵐ q ∂(haar2 p), q.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae (ae_ne_haarQp p 0)
  have hx1 : ∀ᵐ q ∂(haar2 p), q.1 ≠ 1 := Measure.quasiMeasurePreserving_fst.ae (ae_ne_haarQp p 1)
  have hy0 : ∀ᵐ q ∂(haar2 p), q.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (ae_ne_haarQp p 0)
  have hy1 : ∀ᵐ q ∂(haar2 p), q.2 ≠ 1 := Measure.quasiMeasurePreserving_snd.ae (ae_ne_haarQp p 1)
  filter_upwards [hx0, hx1, hy0, hy1, ae_fst_ne_snd p] with q h1 h2 h3 h4 h5
  have n2 : 1 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have n4 : 1 - q.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h4)
  have n5 : q.1 - q.2 ≠ 0 := sub_ne_zero.mpr h5
  rw [fiveLegReal, fiveLeg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_norm_rpow p h1, ofReal_norm_rpow p h3, ofReal_norm_rpow p n2, ofReal_norm_rpow p n4,
    ofReal_norm_rpow p n5]

/-- The integral of five legs over the product is the iterated integral. -/
lemma lintegral_fiveLeg_prod (e12 e13 e24 e34 e23 : ℝ) :
    ∫⁻ q, fiveLeg p e12 e13 e24 e34 e23 q.1 q.2 ∂(haar2 p)
      = ∫⁻ x, ∫⁻ y, fiveLeg p e12 e13 e24 e34 e23 x y ∂(haarQp p) ∂(haarQp p) := by
  have hm : Measurable fun q : ℚ_[p] × ℚ_[p] ↦ fiveLeg p e12 e13 e24 e34 e23 q.1 q.2 := by
    unfold fiveLeg
    fun_prop
  rw [haar2, lintegral_prod _ hm.aemeasurable]

/-- On the domain the five-leg amplitude is not negative: the coefficients of its strata are
not negative at any prime. -/
lemma amp5Finite_nonneg {X : Chan5 → ℝ} (hX : ∀ c, 0 < X c) : 0 ≤ amp5Finite p X := by
  have hpr : (0 : ℝ) < p := p_pos p
  have h1p : (1 : ℝ) < p := one_lt_p p
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  have hD : ∀ c, 0 < (p : ℝ) ^ X c - 1 := fun c ↦ sub_pos.mpr (Real.one_lt_rpow h1p (hX c))
  have h23 : (0 : ℝ) ≤ ((p : ℝ) - 2) * ((p : ℝ) - 3) := by
    have h := f23_nonneg p
    have e : ((p : ℝ) - 2) * ((p : ℝ) - 3)
        = (p : ℝ) ^ 2 * ((1 - 2 * (p : ℝ)⁻¹) * (1 - 3 * (p : ℝ)⁻¹)) := by
      field_simp
    rw [e]
    positivity
  unfold amp5Finite
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (add_nonneg (add_nonneg h23 ?_) ?_)
  · refine mul_nonneg (mul_nonneg (by linarith) (by linarith)) (List.sum_nonneg ?_)
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact one_div_nonneg.mpr (hD c).le
  · refine mul_nonneg (by positivity) (List.sum_nonneg ?_)
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact one_div_nonneg.mpr (mul_pos (hD c.1) (hD c.2)).le

/-- **G6-h1.** The integrand of five legs is integrable on `ℚ_p × ℚ_p`. -/
theorem integrable_fiveLeg {e12 e13 e24 e34 e23 : ℝ}
    (h : ∀ c : Chan5, 0 < kin5 e12 e13 e24 e34 e23 c) :
    Integrable (fiveLegReal p e12 e13 e24 e34 e23) (haar2 p) := by
  refine ⟨(measurable_fiveLegReal p e12 e13 e24 e34 e23).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fiveLegReal_nonneg p e12 e13 e24 e34 e23)),
    lintegral_congr_ae (ofReal_fiveLegReal_ae p e12 e13 e24 e34 e23), lintegral_fiveLeg_prod,
    lintegral_fiveLeg p h]
  exact ENNReal.ofReal_lt_top

/-- **G6-h1.** The Bochner integral of the integrand of five legs over `ℚ_p × ℚ_p` is the sum
over the 26 strata. -/
theorem integral_fiveLeg {e12 e13 e24 e34 e23 : ℝ}
    (h : ∀ c : Chan5, 0 < kin5 e12 e13 e24 e34 e23 c) :
    ∫ q, fiveLegReal p e12 e13 e24 e34 e23 q ∂(haar2 p)
      = amp5Finite p (kin5 e12 e13 e24 e34 e23) := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fiveLegReal_nonneg p e12 e13 e24 e34 e23))
      (measurable_fiveLegReal p e12 e13 e24 e34 e23).aestronglyMeasurable,
    lintegral_congr_ae (ofReal_fiveLegReal_ae p e12 e13 e24 e34 e23), lintegral_fiveLeg_prod,
    lintegral_fiveLeg p h, ENNReal.toReal_ofReal (amp5Finite_nonneg p h)]

/-- The integrand of six legs with real values, on the product. -/
def sixLegReal (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) (q : ℚ_[p] × ℚ_[p] × ℚ_[p]) : ℝ :=
  ‖q.1‖ ^ e12 * ‖q.2.1‖ ^ e13 * ‖q.2.2‖ ^ e14 * ‖1 - q.1‖ ^ e25 * ‖1 - q.2.1‖ ^ e35
    * ‖1 - q.2.2‖ ^ e45 * ‖q.1 - q.2.1‖ ^ e23 * ‖q.1 - q.2.2‖ ^ e24 * ‖q.2.1 - q.2.2‖ ^ e34

lemma measurable_sixLegReal (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) :
    Measurable (sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34) := by
  unfold sixLegReal
  fun_prop

lemma sixLegReal_nonneg (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ)
    (q : ℚ_[p] × ℚ_[p] × ℚ_[p]) : 0 ≤ sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34 q := by
  unfold sixLegReal
  positivity

/-- Off the nine planes where two of the points meet, the real integrand of six legs is the
integrand with values in `[0, ∞]`. -/
lemma ofReal_sixLegReal_ae (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) :
    (fun q : ℚ_[p] × ℚ_[p] × ℚ_[p] ↦
        ENNReal.ofReal (sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34 q))
      =ᵐ[haar3 p] fun q ↦ sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34 q.1 q.2.1 q.2.2 := by
  have hx : ∀ c : ℚ_[p], ∀ᵐ q ∂(haar3 p), q.1 ≠ c := fun c ↦
    Measure.quasiMeasurePreserving_fst.ae (ae_ne_haarQp p c)
  have hy : ∀ c : ℚ_[p], ∀ᵐ q ∂(haar3 p), q.2.1 ≠ c := fun c ↦
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_ne_haarQp p c))
  have hz : ∀ c : ℚ_[p], ∀ᵐ q ∂(haar3 p), q.2.2 ≠ c := fun c ↦
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_ne_haarQp p c))
  have hyz : ∀ᵐ q ∂(haar3 p), q.2.1 ≠ q.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_fst_ne_snd p)
  have hxy : ∀ᵐ q ∂(haar3 p), q.1 ≠ q.2.1 := by
    have hm : MeasurableSet {q : ℚ_[p] × ℚ_[p] × ℚ_[p] | q.1 ≠ q.2.1} :=
      (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).measurableSet.compl
    rw [haar3, Measure.ae_prod_iff_ae_ae hm]
    exact ae_of_all _ fun x ↦ (Measure.quasiMeasurePreserving_fst.ae (ae_ne_haarQp p x)).mono
      fun r hr ↦ hr.symm
  have hxz : ∀ᵐ q ∂(haar3 p), q.1 ≠ q.2.2 := by
    have hm : MeasurableSet {q : ℚ_[p] × ℚ_[p] × ℚ_[p] | q.1 ≠ q.2.2} :=
      (isClosed_eq continuous_fst (continuous_snd.comp continuous_snd)).measurableSet.compl
    rw [haar3, Measure.ae_prod_iff_ae_ae hm]
    exact ae_of_all _ fun x ↦ (Measure.quasiMeasurePreserving_snd.ae (ae_ne_haarQp p x)).mono
      fun r hr ↦ hr.symm
  filter_upwards [hx 0, hy 0, hz 0, hx 1, hy 1, hz 1, hxy, hxz, hyz]
    with q h1 h2 h3 h4 h5 h6 h7 h8 h9
  have n4 : 1 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h4)
  have n5 : 1 - q.2.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h5)
  have n6 : 1 - q.2.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h6)
  have n7 : q.1 - q.2.1 ≠ 0 := sub_ne_zero.mpr h7
  have n8 : q.1 - q.2.2 ≠ 0 := sub_ne_zero.mpr h8
  have n9 : q.2.1 - q.2.2 ≠ 0 := sub_ne_zero.mpr h9
  rw [sixLegReal, sixLeg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_norm_rpow p h1, ofReal_norm_rpow p h2, ofReal_norm_rpow p h3, ofReal_norm_rpow p n4,
    ofReal_norm_rpow p n5, ofReal_norm_rpow p n6, ofReal_norm_rpow p n7, ofReal_norm_rpow p n8,
    ofReal_norm_rpow p n9]

/-- The integral of six legs over the product is the iterated integral. -/
lemma lintegral_sixLeg_prod (e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ) :
    ∫⁻ q, sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34 q.1 q.2.1 q.2.2 ∂(haar3 p)
      = ∫⁻ x, ∫⁻ y, ∫⁻ z, sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34 x y z
          ∂(haarQp p) ∂(haarQp p) ∂(haarQp p) := by
  have hF : Meas3 p (sixLeg p e12 e13 e14 e25 e35 e45 e23 e24 e34) := by
    rw [sixLeg_eq_triF]
    exact meas3_triF p (measurable_cen p _ _) (measurable_cen p _ _) (measurable_cen p _ _) _ _ _
  rw [haar3, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_prod _ (meas3_slice p hF x).aemeasurable]

/-- **G6-h2.** The integrand of six legs is integrable on `ℚ_p × ℚ_p × ℚ_p`. -/
theorem integrable_sixLeg {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (hpos : ∀ k < 25, 0 < kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34 k) :
    Integrable (sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34) (haar3 p) := by
  refine ⟨(measurable_sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (sixLegReal_nonneg p e12 e13 e14 e25 e35 e45 e23 e24 e34)),
    lintegral_congr_ae (ofReal_sixLegReal_ae p e12 e13 e14 e25 e35 e45 e23 e24 e34),
    lintegral_sixLeg_prod, lintegral_sixLeg p hpos]
  exact ENNReal.ofReal_lt_top

/-- **G6-h2.** The Bochner integral of the integrand of six legs over `ℚ_p × ℚ_p × ℚ_p` is the
sum over the 236 strata. -/
theorem integral_sixLeg {e12 e13 e14 e25 e35 e45 e23 e24 e34 : ℝ}
    (hpos : ∀ k < 25, 0 < kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34 k) :
    ∫ q, sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34 q ∂(haar3 p)
      = amp6Finite p (kin6 e12 e13 e14 e25 e35 e45 e23 e24 e34) := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (sixLegReal_nonneg p e12 e13 e14 e25 e35 e45 e23 e24 e34))
      (measurable_sixLegReal p e12 e13 e14 e25 e35 e45 e23 e24 e34).aestronglyMeasurable,
    lintegral_congr_ae (ofReal_sixLegReal_ae p e12 e13 e14 e25 e35 e45 e23 e24 e34),
    lintegral_sixLeg_prod, lintegral_sixLeg p hpos,
    ENNReal.toReal_ofReal (amp6Finite_nonneg p (dom6_of_kin6 hpos))]

/-- **G6-h2. THEOREM G AS A BOCHNER INTEGRAL.** On the family `G`, wherever its 25 channel
exponents are positive, the integral over `ℚ_p × ℚ_p × ℚ_p` of the real integrand of six legs is
the product of the nine local gamma factors. -/
theorem integral_theorem_G (A B C D δ : ℝ)
    (hpos : ∀ k < 25, 0 < chan6OfEdge (edgeG A B C D δ) k) :
    ∫ q, sixLegReal p A 0 B (-1 + B - D) (-2 - A - 2 * B - C + D - δ) 0 D (-1 - A - B)
        (A + B - D + δ) q ∂(haar3 p)
      = gammaFinite p (1 + C) * gammaFinite p (-1 - A - B - C) * gammaFinite p (1 + D)
          * gammaFinite p (B - D) * gammaFinite p (1 + A + B - D + δ) * gammaFinite p (D - B - δ)
          * gammaFinite p (1 + A + B + C - D) * gammaFinite p (-1 - A - B - C + D - δ)
          * gammaFinite p (1 + δ) := by
  obtain ⟨hsymm, hmob, -, -, -, -⟩ := edgeG_mobius_and_family A B C D δ
  have hk := chan6OfEdge_eq_kin6 (edgeG A B C D δ) hsymm (edgeG_diag A B C D δ) hmob
  have e01 : edgeG A B C D δ 0 1 = A := by simp [edgeG]
  have e02 : edgeG A B C D δ 0 2 = 0 := by simp [edgeG]
  have e03 : edgeG A B C D δ 0 3 = B := by simp [edgeG]
  have e14 : edgeG A B C D δ 1 4 = -1 + B - D := by simp [edgeG]
  have e24 : edgeG A B C D δ 2 4 = -2 - A - 2 * B - C + D - δ := by simp [edgeG]
  have e34 : edgeG A B C D δ 3 4 = 0 := by simp [edgeG]
  have e12 : edgeG A B C D δ 1 2 = D := by simp [edgeG]
  have e13 : edgeG A B C D δ 1 3 = -1 - A - B := by simp [edgeG]
  have e23 : edgeG A B C D δ 2 3 = A + B - D + δ := by simp [edgeG]
  rw [e01, e02, e03, e14, e24, e34, e12, e13, e23] at hk
  rw [integral_sixLeg p fun k hk' ↦ by rw [← hk k hk']; exact hpos k hk',
    ← theorem_G_finite (p_pos p) (one_lt_p p).ne' A B C D δ fun k hk' ↦ (hpos k hk').ne']
  unfold amp6Finite
  congr 1
  exact tree6_congr _ fun k hk' ↦ by simp only [hk k hk']

end

end Aperanton.KampylePadicIntegrals
