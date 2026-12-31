/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
/-!
# Real link fields on a cube have a potential at the cost of their curls

Namespace `Aperanton.RealLinkFieldsOnACubeHaveAPotentialAtTheCostOfTheirCurls4D`.

## What it binds

`linPlaqCurl w p` is the sum of a real link field `w` around the plaquette `p`, `latticeGrad4D φ`
the link field of the differences of a function `φ` of the sites. `innerLinks x₀ n` and
`innerPlaqs x₀ n` are the links and the plaquettes of the cube with `n` sites a side at the site
`x₀` (root 2965); `boxN l n` are the places of a cube with the first corner `l` and `boxLinks l n`
its links (root 2996). `offOne ρ g` is the distance of `ρ g` from one for a homomorphism `ρ` of a
group into a normed ring.

## What it proves

1. `exists_sum_sq_le`: FROM PHASES TO REAL NUMBERS. If for every `s > 0` one of finitely many
   families of real numbers has phases `exp (i s f)` whose squared distances from one add up to at
   most `s ^ 2 B`, then the squares of one of the families add up to at most `B`.
2. `exists_potential`: A POTENTIAL ON A CUBE. For every real link field `w` and every cube with `n`
   sites a side there is a function `φ` of the sites such that the squares of `w + grad φ` over the
   links of the cube add up to at most `3 n ^ 2` times the squares of the curls over its plaquettes.
3. `sum_sq_pairs_le`: the squares of the differences of a function over all pairs of places of a
   cube add up to at most `4 n ^ 6` times the squares of its differences along the links.
4. `sum_sq_lines_le`: the squares of the sums of a real link field along the lines of `L` links from
   the places of a block of side `L` add up to at most `L ^ 2` times the squares of the field on the
   cube of twice the side.

## The proof

The three inequalities are those of the comb paths, of the walks and of the framed lines for the
fields of any group with a homomorphism into contractions (roots 2965, 2996). The real numbers under
addition are such a group by `t ↦ exp (i s t)`. The squared distance of a phase from one is
`s ^ 2 t ^ 2` times the square of a function that tends to one with `s`; so the inequalities for
all small `s` give those for the real field, and one start of the combs serves because there are
finitely many.

## The row

Roots 2965 and 2996 give the frames of a group field in a cube. The quadratic form of a framed block
step at the unit field asks the same of real fields, with the square of the side and one number.

## The constants at the values the hypotheses force

`3 n ^ 2` against the curls: a field with one constant curl in one plane has the least cost
`0.035 n ^ 2` times the squares of the curls, so the power of the side is the right one.

## The controls

A gradient `w = - grad φ` has no curl, and both sides of statement 2 are zero. The forged claim
leaves out the square of the side: the field with one constant curl refutes it from ten sites on.

## The field it works towards

The coercivity of the quadratic form of a framed block step with a number free of the side, for the
exchange of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`phase_zero`; `phase_add`; `phaseHom`; `phaseHom_apply`; `norm_phaseHom`; `twoSided_phaseHom`;
`sin_eq_mul_sinc`; `sq_offOne_phase`; `sq_offOne_phase_le`; `exists_sum_sq_le`; `toAdd_plaquette`;
`exists_potential`; `comb_one_field`; `sum_sq_pairs_le`; `toAdd_axisHol`; `sum_sq_lines_le`.

## The domain of the statements

Every torus with four sides and every cube inside it; real link fields and real functions.
-/

set_option autoImplicit false

namespace Aperanton.RealLinkFieldsOnACubeHaveAPotentialAtTheCostOfTheirCurls4D



noncomputable section

open Finset Filter Topology
open Aperanton.LatticeGaugeModel4D
open Aperanton.OneLoopBackgroundDetShift4D (linPlaqCurl)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (pt shift_pt rel rel_pt wire seg comb num num_lt innerLinks innerPlaqs sum_innerLinks
    price exists_start)
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D (boxN)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
  (boxLinks linkSum sum_sq_framed_combs_le sum_sq_framed_lines_le)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)

open scoped BigOperators

/-! ## Section 1. The real numbers as phases -/

section Phases

theorem phase_zero (s : ℝ) : Complex.exp (Complex.I * ((s * 0 : ℝ) : ℂ)) = 1 := by
  rw [mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem phase_add (s a b : ℝ) : Complex.exp (Complex.I * ((s * (a + b) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((s * a : ℝ) : ℂ)) * Complex.exp (Complex.I * ((s * b : ℝ) : ℂ)) := by
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The homomorphism `t ↦ exp (i s t)` of the real numbers under addition into the complex
    numbers. -/
def phaseHom (s : ℝ) : Multiplicative ℝ →* ℂ where
  toFun t := Complex.exp (Complex.I * ((s * t.toAdd : ℝ) : ℂ))
  map_one' := phase_zero s
  map_mul' a b := phase_add s a.toAdd b.toAdd

theorem phaseHom_apply (s : ℝ) (t : Multiplicative ℝ) :
    phaseHom s t = Complex.exp (Complex.I * ((s * t.toAdd : ℝ) : ℂ)) := rfl

theorem norm_phaseHom (s : ℝ) (t : Multiplicative ℝ) : ‖phaseHom s t‖ = 1 := by
  rw [phaseHom_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem twoSided_phaseHom (s : ℝ) (t : Multiplicative ℝ) : TwoSided (phaseHom s t) :=
  ⟨fun x ↦ le_of_eq (by rw [norm_mul, norm_phaseHom, one_mul]),
    fun x ↦ le_of_eq (by rw [norm_mul, norm_phaseHom, mul_one])⟩

theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases h : x = 0
  · rw [h, Real.sin_zero, zero_mul]
  · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]

/-- The square of the distance of a phase from one. -/
theorem sq_offOne_phase (s : ℝ) (t : Multiplicative ℝ) :
    offOne (phaseHom s) t ^ 2 = s ^ 2 * (t.toAdd * Real.sinc (s * t.toAdd / 2)) ^ 2 := by
  unfold offOne
  rw [phaseHom_apply, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs,
    sin_eq_mul_sinc]
  ring

theorem sq_offOne_phase_le (s : ℝ) (t : Multiplicative ℝ) :
    offOne (phaseHom s) t ^ 2 ≤ s ^ 2 * t.toAdd ^ 2 := by
  rw [sq_offOne_phase, mul_pow t.toAdd]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) ?_) (sq_nonneg s)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- **FROM PHASES TO REAL NUMBERS.** If for every `s > 0` one of finitely many families of real
    numbers has phases `exp (i s f)` whose squared distances from one add up to at most `s ^ 2 B`,
    then the squares of one of the families add up to at most `B`. So an inequality between sums of
    squares that holds for the fields of every group holds for real fields. -/
theorem exists_sum_sq_le {W J : Type*} [Finite W] {T : Finset J} {f : W → J → ℝ} {B : ℝ}
    (h : ∀ s : ℝ, 0 < s → ∃ w, ∑ j ∈ T, offOne (phaseHom s) (Multiplicative.ofAdd (f w j)) ^ 2 ≤
      s ^ 2 * B) : ∃ w, ∑ j ∈ T, f w j ^ 2 ≤ B := by
  by_contra hn
  have hn' : ∀ w, B < ∑ j ∈ T, f w j ^ 2 := fun w ↦ not_le.mp fun h1 ↦ hn ⟨w, h1⟩
  have h1 : ∀ w, ∀ᶠ s : ℝ in 𝓝 0,
      B < ∑ j ∈ T, (f w j * Real.sinc (s * f w j / 2)) ^ 2 := fun w ↦ by
    have hc : Continuous fun s : ℝ ↦ ∑ j ∈ T, (f w j * Real.sinc (s * f w j / 2)) ^ 2 :=
      continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (Real.continuous_sinc.comp
        ((continuous_id.mul continuous_const).div_const 2))).pow 2
    have hv : B < ∑ j ∈ T, (f w j * Real.sinc (0 * f w j / 2)) ^ 2 := by
      simp only [zero_mul, zero_div, Real.sinc_zero, mul_one]
      exact hn' w
    exact (hc.tendsto 0).eventually (lt_mem_nhds hv)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.mp (Filter.eventually_all.mpr h1)
  have h0 : 0 < ε / 2 := half_pos hε
  obtain ⟨w, hw⟩ := h (ε / 2) h0
  have h3 := h2 (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos h0]
    exact half_lt_self hε) w
  have e : ∑ j ∈ T, offOne (phaseHom (ε / 2)) (Multiplicative.ofAdd (f w j)) ^ 2 =
      (ε / 2) ^ 2 * ∑ j ∈ T, (f w j * Real.sinc (ε / 2 * f w j / 2)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ sq_offOne_phase (ε / 2) (Multiplicative.ofAdd (f w j))
  rw [e] at hw
  exact absurd (le_of_mul_le_mul_left hw (pow_pos h0 2)) (not_le.mpr h3)

end Phases

/-! ## Section 2. A potential of a real link field on a cube -/

section Cube

variable {N : Fin 4 → ℕ}

/-- The curl is the plaquette of the field, read in the real numbers. -/
theorem toAdd_plaquette (w : Link4D N → ℝ) (p : Plaquette4D N) :
    (plaquetteHolonomy4D (fun e ↦ Multiplicative.ofAdd (w e)) p).toAdd = linPlaqCurl w p := by
  unfold plaquetteHolonomy4D linPlaqCurl
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd]
  ring

/-- **A POTENTIAL ON A CUBE AT THE COST OF THE CURLS.** For every real link field `w` and every cube
    with `n` sites a side there is a function `φ` of the sites such that the squares of
    `w + grad φ` over the links of the cube add up to at most `3 n ^ 2` times the squares of the
    curls of `w` over its plaquettes. The number reads neither the field nor the torus. -/
theorem exists_potential {n : ℕ} (hn : 0 < n) (hN : ∀ μ, n ≤ N μ) (w : Link4D N → ℝ)
    (x₀ : Site4D N) :
    ∃ φ : Site4D N → ℝ, ∑ e ∈ innerLinks x₀ n, (w e + latticeGrad4D φ e) ^ 2 ≤
      3 * (n : ℝ) ^ 2 * ∑ p ∈ innerPlaqs x₀ n, linPlaqCurl w p ^ 2 := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Link4D N → Multiplicative ℝ, U = fun e ↦ Multiplicative.ofAdd (w e) :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → Fin n) → (Fin 4 × (Fin 4 → Fin n)) → ℝ, ∀ q j, g q j =
      (comb U x₀ (num q) (num j.2) 4 * U (pt x₀ (num j.2), j.1) *
        (comb U x₀ (num q) (Function.update (num j.2) j.1 (num j.2 j.1 + 1)) 4)⁻¹).toAdd :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨q, hq⟩ := exists_sum_sq_le
    (T := Finset.univ.filter fun j : Fin 4 × (Fin 4 → Fin n) ↦ num j.2 j.1 + 1 < n) (f := g)
    (B := 3 * (n : ℝ) ^ 2 * ∑ p ∈ innerPlaqs x₀ n, linPlaqCurl w p ^ 2) fun s _ ↦ by
      obtain ⟨q, hq⟩ := exists_start (twoSided_phaseHom s) hn hN U x₀ ∅
      refine ⟨q, ?_⟩
      have h1 : ∑ p ∈ innerPlaqs x₀ n, price (phaseHom s) U ∅ (3 * n) (4 * ‖(1 : ℂ)‖ ^ 2) p ≤
          3 * n * (s ^ 2 * ∑ p ∈ innerPlaqs x₀ n, linPlaqCurl w p ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have h2 := sq_offOne_phase_le s (plaquetteHolonomy4D U p)
        have h3 : (plaquetteHolonomy4D U p).toAdd = linPlaqCurl w p := by
          rw [hU]
          exact toAdd_plaquette w p
        rw [h3] at h2
        unfold price
        rw [ite_eq_right (Finset.notMem_empty p)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine le_trans (le_of_eq ?_) (hq.trans ?_)
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z _ ↦
          ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl
        exact congrArg (fun t : ℝ ↦ offOne (phaseHom s) (Multiplicative.ofAdd t) ^ 2) (hg q (i, z))
      · refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans (le_of_eq ?_)
        ring
  refine ⟨fun x ↦ -(comb U x₀ (num q) (rel x₀ x) 4).toAdd, le_trans (le_of_eq ?_) hq⟩
  rw [sum_innerLinks x₀ hN, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z _ ↦
    ite_congr rfl (fun hz ↦ ?_) fun _ ↦ rfl
  have h1 : rel x₀ (pt x₀ (num z)) = num z :=
    rel_pt x₀ fun μ ↦ (num_lt z μ).trans_le (hN μ)
  have h2 : rel x₀ (shiftSite4D (pt x₀ (num z)) i) =
      Function.update (num z) i (num z i + 1) := by
    rw [shift_pt]
    refine rel_pt x₀ fun μ ↦ ?_
    by_cases h : μ = i
    · rw [h, Function.update_self]
      exact lt_of_lt_of_le hz (hN i)
    · rw [Function.update_of_ne h]
      exact (num_lt z μ).trans_le (hN μ)
  have h3 : latticeGrad4D (fun x ↦ -(comb U x₀ (num q) (rel x₀ x) 4).toAdd)
      (pt x₀ (num z), i) =
      -(comb U x₀ (num q) (Function.update (num z) i (num z i + 1)) 4).toAdd -
        -(comb U x₀ (num q) (num z) 4).toAdd := by
    change -(comb U x₀ (num q) (rel x₀ (shiftSite4D (pt x₀ (num z)) i)) 4).toAdd -
      -(comb U x₀ (num q) (rel x₀ (pt x₀ (num z))) 4).toAdd = _
    rw [h1, h2]
  have h4 : (U (pt x₀ (num z), i)).toAdd = w (pt x₀ (num z), i) := by
    rw [hU]
    rfl
  have h5 : g q (i, z) = (comb U x₀ (num q) (num z) 4).toAdd + (U (pt x₀ (num z), i)).toAdd +
      -(comb U x₀ (num q) (Function.update (num z) i (num z i + 1)) 4).toAdd :=
    (hg q (i, z)).trans (by rw [toAdd_mul, toAdd_mul, toAdd_inv])
  rw [h3, h5, h4]
  refine congrArg (fun x : ℝ ↦ x ^ 2) ?_
  ring

/-- The paths of the field one are one. -/
theorem comb_one_field {G : Type*} [Group G] (x₀ : Site4D N) (a b : Fin 4 → ℕ) (k : ℕ) :
    comb (fun _ : Link4D N ↦ (1 : G)) x₀ a b k = 1 := by
  have h1 : ∀ (x : Site4D N) (κ : Fin 4) (m : ℕ),
      axisHol (fun _ : Link4D N ↦ (1 : G)) x κ m = 1 := fun x κ m ↦ by
    induction m with
    | zero => exact axisHol_zero _ _ _
    | succ m ih => rw [axisHol_succ, ih, mul_one]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [comb, ih, one_mul]
    split_ifs
    · unfold seg wire
      rw [h1, h1, inv_one, mul_one]
    · rfl

/-- **THE DIFFERENCES OF A FUNCTION OVER ALL PAIRS OF PLACES OF A CUBE** with `n` sites a side:
    their squares add up to at most `4 n ^ 6` times the squares of its differences along the
    links. -/
theorem sum_sq_pairs_le (f : Site4D N → ℝ) (x₀ : Site4D N) (l : Fin 4 → ℕ) (n : ℕ) :
    ∑ q ∈ boxN l n, ∑ z ∈ boxN l n, (f (pt x₀ z) - f (pt x₀ q)) ^ 2 ≤
      4 * (n : ℝ) ^ 6 * ∑ p ∈ boxLinks l n, latticeGrad4D f (pt x₀ p.1, p.2) ^ 2 := by
  obtain ⟨_, h⟩ := exists_sum_sq_le (W := Unit) (T := boxN l n ×ˢ boxN l n)
    (f := fun _ p ↦ f (pt x₀ p.2) - f (pt x₀ p.1))
    (B := 4 * (n : ℝ) ^ 6 * ∑ p ∈ boxLinks l n, latticeGrad4D f (pt x₀ p.1, p.2) ^ 2)
    fun s _ ↦ by
      have h1 := sum_sq_framed_combs_le (twoSided_phaseHom s)
        (fun _ : Link4D N ↦ (1 : Multiplicative ℝ)) (fun x ↦ Multiplicative.ofAdd (f x)) x₀ l n
      have h2 : linkSum (phaseHom s) (fun _ : Link4D N ↦ (1 : Multiplicative ℝ)) x₀ l n
          (fun x ↦ Multiplicative.ofAdd (f x)) ≤
          s ^ 2 * ∑ p ∈ boxLinks l n, latticeGrad4D f (pt x₀ p.1, p.2) ^ 2 := by
        unfold linkSum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ (sq_offOne_phase_le s _).trans (le_of_eq ?_)
        have h3 : (framedLink (fun _ : Link4D N ↦ (1 : Multiplicative ℝ))
            (fun x ↦ Multiplicative.ofAdd (f x)) (pt x₀ p.1, p.2)).toAdd =
            latticeGrad4D f (pt x₀ p.1, p.2) := by
          change -f (pt x₀ p.1) + 0 + f (shiftSite4D (pt x₀ p.1) p.2) =
            f (shiftSite4D (pt x₀ p.1) p.2) - f (pt x₀ p.1)
          ring
        rw [h3]
      refine ⟨(), ?_⟩
      rw [Finset.sum_product]
      refine le_trans (le_of_eq ?_) (h1.trans ?_)
      · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        have h4 : Multiplicative.ofAdd (f (pt x₀ z) - f (pt x₀ q)) =
            (Multiplicative.ofAdd (f (pt x₀ q)))⁻¹ *
              comb (fun _ : Link4D N ↦ (1 : Multiplicative ℝ)) x₀ q z 4 *
                Multiplicative.ofAdd (f (pt x₀ z)) := by
          rw [comb_one_field, mul_one, ofAdd_sub, div_eq_mul_inv, mul_comm]
        exact congrArg (fun t ↦ offOne (phaseHom s) t ^ 2) h4
      · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
        ring
  rw [Finset.sum_product] at h
  exact h

/-- The product of a real field along an axis is the sum. -/
theorem toAdd_axisHol (k : Link4D N → ℝ) (x : Site4D N) (ν : Fin 4) (m : ℕ) :
    (axisHol (fun e ↦ Multiplicative.ofAdd (k e)) x ν m).toAdd =
      ∑ i ∈ Finset.range m, k (along x ν i, ν) := by
  induction m with
  | zero => rw [axisHol_zero, Finset.sum_range_zero, toAdd_one]
  | succ m ih => rw [axisHol_succ, toAdd_mul, ih, Finset.sum_range_succ, toAdd_ofAdd]

/-- **THE STRAIGHT LINES OF A BLOCK.** The sums of a real link field along the lines of `L` links
    that start in a block of the side `L`: their squares add up to at most `L ^ 2` times the
    squares of the field on the cube of twice the side. -/
theorem sum_sq_lines_le (k : Link4D N → ℝ) (x₀ : Site4D N) (ν : Fin 4) (l : Fin 4 → ℕ) (L : ℕ) :
    ∑ z ∈ boxN l L, (∑ i ∈ Finset.range L, k (along (pt x₀ z) ν i, ν)) ^ 2 ≤
      (L : ℝ) ^ 2 * ∑ p ∈ boxLinks l (2 * L), k (pt x₀ p.1, p.2) ^ 2 := by
  obtain ⟨_, h⟩ := exists_sum_sq_le (W := Unit) (T := boxN l L)
    (f := fun _ z ↦ ∑ i ∈ Finset.range L, k (along (pt x₀ z) ν i, ν))
    (B := (L : ℝ) ^ 2 * ∑ p ∈ boxLinks l (2 * L), k (pt x₀ p.1, p.2) ^ 2) fun s _ ↦ by
      have h1 := sum_sq_framed_lines_le (twoSided_phaseHom s)
        (fun e ↦ Multiplicative.ofAdd (k e)) (fun _ ↦ 1) x₀ ν l L
      have h2 : linkSum (phaseHom s) (fun e ↦ Multiplicative.ofAdd (k e)) x₀ l (2 * L)
          (fun _ ↦ 1) ≤ s ^ 2 * ∑ p ∈ boxLinks l (2 * L), k (pt x₀ p.1, p.2) ^ 2 := by
        unfold linkSum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ (sq_offOne_phase_le s _).trans (le_of_eq ?_)
        have h3 : framedLink (fun e ↦ Multiplicative.ofAdd (k e)) (fun _ ↦ 1)
            (pt x₀ p.1, p.2) = Multiplicative.ofAdd (k (pt x₀ p.1, p.2)) := by
          unfold framedLink
          rw [inv_one, one_mul, mul_one]
        rw [h3, toAdd_ofAdd]
      refine ⟨(), le_trans (le_of_eq (Finset.sum_congr rfl fun z _ ↦ ?_)) (h1.trans ?_)⟩
      · have h4 : Multiplicative.ofAdd (∑ i ∈ Finset.range L, k (along (pt x₀ z) ν i, ν)) =
            (1 : Multiplicative ℝ)⁻¹ *
              axisHol (fun e ↦ Multiplicative.ofAdd (k e)) (pt x₀ z) ν L * 1 := by
          rw [inv_one, one_mul, mul_one, ← toAdd_axisHol, ofAdd_toAdd]
        exact congrArg (fun t ↦ offOne (phaseHom s) t ^ 2) h4
      · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
        ring
  exact h

end Cube

end

end Aperanton.RealLinkFieldsOnACubeHaveAPotentialAtTheCostOfTheirCurls4D
