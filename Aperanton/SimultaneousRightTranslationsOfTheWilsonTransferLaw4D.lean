import Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
import Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D

/-!
# Simultaneous translations of the SU(2) transfer distribution

Fix the starting slice. Compare three values at y g⁻¹, y and y g
for an arbitrary array g of right multipliers. The matrix word estimate
bounds the second difference on each plaquette. Its exponential form
is preserved by products, square roots and integration. Apply it to
the two gauge averages and then to the positive vacuum equation.

A change of Haar variables converts this estimate into a bound on the
second moment of the translated density divided by the starting density.
The starting slice and all the multipliers are free at this point.
The exponent is quadratic in the link displacements and works at every
nonnegative coupling and every Taylor degree. Apply the estimate also
to the complete Wilson density and its translated moments.
-/

noncomputable section

open MeasureTheory Filter Finset Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)
open Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
  (sum_avg_mul_raw_eq_integral sum_rawSliceFeat_mul)

namespace Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D

local notation "G" => SU2Group
local notation "R" => su2FundRep

section Bounds

structure Triple (x y z k : ℝ) : Prop where
  left : 0 ≤ x
  mid : 0 ≤ y
  right : 0 ≤ z
  bound : y ^ 2 ≤ Real.exp k * x * z

theorem fixed {x : ℝ} (h : 0 ≤ x) : Triple x x x 0 :=
  ⟨h, h, h, by rw [Real.exp_zero, one_mul, sq]⟩

theorem Triple.mul {x y z k x' y' z' k' : ℝ}
    (h : Triple x y z k) (h' : Triple x' y' z' k') :
    Triple (x * x') (y * y') (z * z') (k + k') := by
  refine ⟨mul_nonneg h.left h'.left, mul_nonneg h.mid h'.mid, mul_nonneg h.right h'.right, ?_⟩
  rw [mul_pow, Real.exp_add]
  refine (mul_le_mul h.bound h'.bound (sq_nonneg _) ((sq_nonneg _).trans h.bound)).trans_eq ?_
  ring

theorem Triple.const {x y z k c : ℝ} (h : Triple x y z k) (hc : 0 ≤ c) :
    Triple (c * x) (c * y) (c * z) k := by
  simpa only [zero_add] using (fixed hc).mul h

theorem Triple.scale {x y z k c : ℝ} (h : Triple x y z k) (hc : 0 ≤ c) :
    Triple (x * c) (y * c) (z * c) k := by
  simpa only [add_zero] using h.mul (fixed hc)

theorem Triple.half {x y z k : ℝ} (h : Triple x y z k) :
    Triple (Real.sqrt x) (Real.sqrt y) (Real.sqrt z) (k / 2) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt h.mid]
  apply (sq_le_sq₀ h.mid (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt h.right, Real.sq_sqrt h.left, sq (Real.exp _),
    ← Real.exp_add, add_halves]
  exact h.bound

theorem Triple.prod {ι : Type*} [Fintype ι] {f g h a : ι → ℝ}
    (hp : ∀ i, Triple (f i) (g i) (h i) (a i)) :
    Triple (∏ i, f i) (∏ i, g i) (∏ i, h i) (∑ i, a i) := by
  refine ⟨prod_nonneg fun i _ ↦ (hp i).left, prod_nonneg fun i _ ↦ (hp i).mid,
    prod_nonneg fun i _ ↦ (hp i).right, ?_⟩
  rw [← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) (fun i _ ↦ (hp i).bound)

theorem Triple.line {x y z k : ℝ} (h : Triple x y z k) (u : ℝ) :
    2 * u * y ≤ u ^ 2 * x + Real.exp k * z := by
  by_cases hx : x = 0
  · have hy₂ : y ^ 2 ≤ 0 := by simpa [hx] using h.bound
    have hy : y = 0 := by nlinarith only [hy₂]
    rw [hx, hy, mul_zero, mul_zero, zero_add]
    exact mul_nonneg (Real.exp_pos _).le h.right
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne h.left (Ne.symm hx))
  linarith only [h.bound, sq_nonneg (u * x - y)]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

private theorem cInt {f : Y → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem Triple.average {f g h : Y → ℝ} {k : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (ht : ∀ x, Triple (f x) (g x) (h x) k) :
    Triple (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, h x ∂μ) k := by
  have hf₀ : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fun x ↦ (ht x).left
  have hg₀ : 0 ≤ ∫ x, g x ∂μ := integral_nonneg fun x ↦ (ht x).mid
  have hh₀ : 0 ≤ ∫ x, h x ∂μ := integral_nonneg fun x ↦ (ht x).right
  refine ⟨hf₀, hg₀, hh₀, ?_⟩
  have hl (u : ℝ) :
      2 * u * (∫ x, g x ∂μ) ≤ u ^ 2 * (∫ x, f x ∂μ) + Real.exp k * ∫ x, h x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((cInt hf).const_mul _) ((cInt hh).const_mul _)]
    exact integral_mono ((cInt hg).const_mul _)
      (((cInt hf).const_mul _).add ((cInt hh).const_mul _)) fun x ↦ (ht x).line u
  rcases hf₀.eq_or_lt with he | he
  · have hz : (∫ x, g x ∂μ) = 0 := by
      by_contra hne
      have ha := hl ((Real.exp k * (∫ x, h x ∂μ) + 1) / (∫ x, g x ∂μ))
      rw [← he, mul_zero, zero_add, mul_assoc, div_mul_cancel₀ _ hne] at ha
      linarith only [ha, mul_nonneg (Real.exp_pos k).le hh₀]
    rw [hz, ← he, zero_pow (by decide), mul_zero, zero_mul]
  have ha := hl ((∫ x, g x ∂μ) / (∫ x, f x ∂μ))
  field_simp at ha
  linarith only [ha]

end Bounds

section Taylor

def term (t a : ℝ) (n : ℕ) := (t * a) ^ n / (n.factorial : ℝ)
def total (k : ℕ) (t a : ℝ) := ∑ n ∈ Finset.range (k + 1), term t a n
def first (k : ℕ) (t a : ℝ) := ∑ n ∈ Finset.range (k + 1), n * term t a n
def slope (k : ℕ) (t a : ℝ) := first k t a / (total k t a * a)

theorem term_nn {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ term t a n := by unfold term; positivity

theorem total_pos (k : ℕ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 < total k t a := by
  have h := Finset.single_le_sum (f := term t a) (fun i _ ↦ term_nn ht ha i)
    (Finset.mem_range.mpr (Nat.succ_pos k))
  exact (show 0 < term t a 0 by simp [term]).trans_le h

theorem slope_range (k : ℕ) {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) :
    slope k t a ∈ Set.Icc 0 t := by
  have hp := total_pos k ht ha.le
  have hn : 0 ≤ first k t a :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (term_nn ht ha.le i)
  refine ⟨div_nonneg hn (mul_pos hp ha).le, (div_le_iff₀ (mul_pos hp ha)).mpr ?_⟩
  have he (n : ℕ) : (↑(n + 1) : ℝ) * term t a (n + 1) = t * a * term t a n := by
    rw [term, term, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  unfold first
  rw [Finset.sum_range_succ']
  simp_rw [he]
  rw [Nat.cast_zero, zero_mul, add_zero, ← Finset.mul_sum]
  have hu : ∑ n ∈ Finset.range k, term t a n ≤ total k t a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
      (fun i _ _ ↦ term_nn ht ha.le i)
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg ht ha.le)).trans_eq (by ring)

/-- The logarithm of a positive Taylor sum is convex as a function of
log a. The supporting slope is the mean exponent in that sum. -/
theorem support_log (k : ℕ) {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    first k t a * (Real.log b - Real.log a) ≤
      total k t a * (Real.log (total k t b) - Real.log (total k t a)) := by
  let u := Real.log b - Real.log a
  let v := Real.log (total k t b) - Real.log (total k t a)
  have hp := total_pos k ht ha.le
  have hq := total_pos k ht hb.le
  have he (n : ℕ) :
      term t a n * Real.exp (n * u - v) = term t b n * total k t a / total k t b := by
    unfold u v term
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_sub, Real.exp_sub,
      Real.exp_log ha, Real.exp_log hb, Real.exp_log hp, Real.exp_log hq, div_pow,
      mul_pow, mul_pow]
    field_simp
  have hi (n : ℕ) :
      n * term t a n * u - term t a n * v + term t a n ≤
        term t b n * total k t a / total k t b := by
    rw [← he]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (n * u - v))
      (term_nn ht ha.le n)]
  have hs := Finset.sum_le_sum (s := Finset.range (k + 1)) fun i _ ↦ hi i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_div, ← Finset.sum_mul] at hs
  change first k t a * u - total k t a * v + total k t a ≤
    total k t b * total k t a / total k t b at hs
  rw [mul_div_cancel_left₀ _ hq.ne'] at hs
  change first k t a * u ≤ total k t a * v
  linarith only [hs]

theorem tangent (k : ℕ) {t a b : ℝ} (ht : 0 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    slope k t a * (b - a) - t * (b - a) ^ 2 ≤
      Real.log (total k t b) - Real.log (total k t a) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hb₀ := zero_lt_one.trans_le hb
  have hp := total_pos k ht ha₀.le
  have hs := slope_range k ht ha₀
  have hl : a * (Real.log b - Real.log a) ≥ (b - a) - (b - a) ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos ha₀ hb₀)
    rw [Real.log_div ha₀.ne' hb₀.ne'] at hh
    have he : b * (Real.log a - Real.log b) ≤ a - b := by
      have h₁ := mul_le_mul_of_nonneg_left hh hb₀.le
      rw [mul_sub b (a / b), mul_div_cancel₀ _ hb₀.ne'] at h₁
      linarith only [h₁]
    apply le_of_mul_le_mul_left _ hb₀
    linarith only [mul_le_mul_of_nonneg_left he ha₀.le,
      mul_le_mul_of_nonneg_right hb (sq_nonneg (b - a))]
  calc
    _ ≤ slope k t a * (a * (Real.log b - Real.log a)) := by
      linarith only [mul_le_mul_of_nonneg_left hl hs.1,
        mul_le_mul_of_nonneg_right hs.2 (sq_nonneg (b - a))]
    _ ≤ _ := by
      rw [slope, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hp ha₀)]
      linarith only [mul_le_mul_of_nonneg_right (support_log k ht ha₀ hb₀) ha₀.le]

end Taylor

section Weights

def turn (g : G) := frobNorm (su2FundRep.ρ g - 1)

def factor :=
  frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) + 2 * frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2

theorem factor_nn : 0 ≤ factor :=
  add_nonneg (frobNorm_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))

def charge (t r : ℝ) := t * factor * r ^ 2

theorem log_char (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} {x y z : G}
    (h : PairClose R x y z r) :
    2 * Real.log (wPoly G R t k y) ≤
      charge t r + Real.log (wPoly G R t k x) + Real.log (wPoly G R t k z) := by
  let C := frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let a := shiftedChar G R y
  let u := shiftedChar G R x
  let v := shiftedChar G R z
  have ha : 1 ≤ a := (shiftedChar_bounds G R y).1
  have hu : 1 ≤ u := (shiftedChar_bounds G R x).1
  have hv : 1 ≤ v := (shiftedChar_bounds G R z).1
  have hh : PairClose R z y x r := ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩
  have h₁ : |u - a| ≤ C * r := by
    unfold u a shiftedChar
    rw [add_sub_add_left_eq_sub]
    exact (pairClose_charPlaq R h).1
  have h₂ : |v - a| ≤ C * r := by
    unfold v a shiftedChar
    rw [add_sub_add_left_eq_sub]
    exact (pairClose_charPlaq R hh).1
  have h₃ : 2 * a - u - v ≤ C * r ^ 2 := by
    unfold a u v shiftedChar C
    linarith only [(abs_le.mp (pairClose_charPlaq R h).2).1]
  have hs := slope_range k ht (zero_lt_one.trans_le ha)
  have h₀ : 0 ≤ C * r ^ 2 := mul_nonneg (frobNorm_nonneg _) (sq_nonneg _)
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄ h₅
  change 2 * Real.log (total k t a) ≤
    t * (C + 2 * C ^ 2) * r ^ 2 + Real.log (total k t u) + Real.log (total k t v)
  linarith only [tangent k ht ha hu, tangent k ht ha hv,
    mul_le_mul_of_nonneg_left h₃ hs.1, mul_le_mul_of_nonneg_right hs.2 h₀,
    mul_le_mul_of_nonneg_left h₄ ht, mul_le_mul_of_nonneg_left h₅ ht]

theorem poly_char (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} {x y z : G}
    (h : PairClose R x y z r) :
    Triple (wPoly G R t k x) (wPoly G R t k y) (wPoly G R t k z) (charge t r) := by
  have hp (p : G) : 0 < wPoly G R t k p := zero_lt_one.trans_le (wPoly_bounds G R ht k p).1
  refine ⟨(hp x).le, (hp y).le, (hp z).le, ?_⟩
  have he := Real.exp_le_exp.mpr (log_char k ht h)
  rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (hp x),
    Real.exp_log (hp y), Real.exp_log (hp z)] at he
  rw [sq]
  exact he

variable {S : Fin 3 → ℕ}
local notation "X" => Config S

def pathCost (g : X) (p : Plaquette3D S) :=
  let x := p.1
  let a := p.2.1.1
  let b := p.2.1.2
  turn (g (x, a)) + turn (g (shiftSite3D x a, b)) +
    turn (g (shiftSite3D x b, a)) + turn (g (x, b))

theorem plaq_close (x g : X) (p : Plaquette3D S) :
    PairClose R (plaquetteHolonomy3D (x * g) p) (plaquetteHolonomy3D x p)
      (plaquetteHolonomy3D (x * g⁻¹) p) (pathCost g p) :=
  pairClose_mul R (pairClose_mul R (pairClose_mul R
    (pairClose_mul_right R (x _) (g _)) (pairClose_mul_right R (x _) (g _)))
    (pairClose_inv R (pairClose_mul_right R (x _) (g _))))
    (pairClose_inv R (pairClose_mul_right R (x _) (g _)))

theorem edge_close (x g : X) (γ : Site3D S → G) (e : Link3D S) (z : G) :
    PairClose R (gauge3D γ (x * g) e * z) (gauge3D γ x e * z)
      (gauge3D γ (x * g⁻¹) e * z) (turn (g e)) := by
  have h := pairClose_mul R (pairClose_mul R (pairClose_mul R (pairClose_refl R (γ e.1))
    (pairClose_mul_right R (x e) (g e))) (pairClose_refl R (γ (shiftSite3D e.1 e.2))⁻¹))
    (pairClose_refl R z)
  simp only [zero_add, add_zero] at h
  exact h

variable [∀ i, NeZero (S i)]

def spatialPrice (t : ℝ) (g : X) := ∑ p, charge t (pathCost g p)
def timePrice (t : ℝ) (g : X) := ∑ e, charge t (turn (g e))
def price (t : ℝ) (g : X) := spatialPrice t g / 2 + timePrice t g

theorem spatial (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x g : X) :
    Triple (halfSpat3D G R t k (x * g)) (halfSpat3D G R t k x)
      (halfSpat3D G R t k (x * g⁻¹)) (spatialPrice t g / 2) :=
  (Triple.prod fun p ↦ poly_char k ht (plaq_close x g p)).half

def through (k : ℕ) (t : ℝ) (x z : X) := ∏ e, wPoly G R t k (x e * (z e)⁻¹)

theorem temporal (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x g z : X)
    (γ : Site3D S → G) :
    Triple (through k t (gauge3D γ (x * g)) z) (through k t (gauge3D γ x) z)
      (through k t (gauge3D γ (x * g⁻¹)) z) (timePrice t g) :=
  Triple.prod fun e ↦ poly_char k ht (edge_close x g γ e (z e)⁻¹)

end Weights

section Total

variable {S : Fin 3 → ℕ} [∀ a, NeZero (S a)]

local notation "X" => Config S
private abbrev Plane := { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }

def distanceSq (g : X) := ∑ e, turn (g e) ^ 2

theorem shifted_total (f : Site3D S → ℝ) (a : Fin 3) :
    ∑ x, f (shiftSite3D x a) = ∑ x, f x := by
  have hin : Function.Injective (fun x : Site3D S ↦ shiftSite3D x a) := by
    intro x y h
    funext i
    have hi := congrFun h i
    by_cases he : i = a
    · subst i
      simp only [shiftSite3D, Function.update_self] at hi
      exact add_right_cancel hi
    simpa only [shiftSite3D, Function.update_of_ne he] using hi
  exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hin)).sum_comp f

theorem path_price (g : X) : ∑ p, pathCost g p ^ 2 ≤ 16 * distanceSq g := by
  let F := fun (i : Fin 3) (x : Site3D S) ↦ turn (g (x, i)) ^ 2
  have ht (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    linarith only [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]
  have ha (p : Plane) :
      ∑ x, pathCost g (x, p) ^ 2 ≤
        8 * ((∑ x, F p.1.1 x) + ∑ x, F p.1.2 x) := by
    have hp (x : Site3D S) : pathCost g (x, p) ^ 2 ≤
        4 * (F p.1.1 x + F p.1.2 (shiftSite3D x p.1.1) +
          F p.1.1 (shiftSite3D x p.1.2) + F p.1.2 x) := ht _ _ _ _
    refine (Finset.sum_le_sum fun x _ ↦ hp x).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, shifted_total, shifted_total]
    ring
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun p _ ↦ ha p).trans_eq ?_
  have he : (Finset.univ : Finset Plane) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    distanceSq, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Fin.sum_univ_three]
  dsimp [F]
  ring

def totalPrice (t : ℝ) (g : X) := 18 * t * factor * distanceSq g

theorem price_le {t : ℝ} (ht : 0 ≤ t) (g : X) : 2 * price t g ≤ totalPrice t g := by
  unfold price totalPrice spatialPrice timePrice charge distanceSq
  simp only [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (path_price g) (mul_nonneg ht factor_nn)
  unfold distanceSq at h
  linarith only [h]

end Total

section Layer

variable (S : Fin 3 → ℕ) [∀ i, NeZero (S i)] (k : ℕ) (t : ℝ)
local notation "X" => Config S
local notation "B" => Modes S k
local notation "gH" => siteHaar3D G S
local notation "μS" => sliceHaar3D G S
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k
local notation "H" => halfSpat3D G R t k (M := S)
local notation "LK" => layer S t k
local notation "Trs" =>
  Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D.transfer S t k
local notation "V" => vacuum S t k
local notation "P" => transition S t k
local notation "φ" => rawSliceFeat G (M := S) R t (K := k)
local notation "ψ" => avgSliceFeat G (M := S) R t (K := k)

def mixed (x z : X) := ∑ i : B, ψ i x * φ i z

omit [∀ i, NeZero (S i)] in
private theorem contGauge (x : X) : Continuous (fun γ : Site3D S → G ↦ gauge3D γ x) :=
  continuous_pi fun e ↦ ((continuous_apply e.1).mul continuous_const).mul
    ((continuous_apply (shiftSite3D e.1 e.2)).inv)

theorem layer_average (x z : X) : LK x z = ∫ γ, mixed S k t x (gauge3D γ z) ∂gH := by
  have hi (i : B) : Integrable
      (fun γ : Site3D S → G ↦ ψ i x * φ i (gauge3D γ z)) gH :=
    cInt (continuous_const.mul ((continuous_rawSliceFeat G R t i).comp (contGauge S z)))
  unfold mixed
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  exact Finset.sum_congr rfl fun _ _ ↦ (integral_const_mul _ _).symm

theorem mixed_average (ht : 0 ≤ t) (x z : X) :
    mixed S k t x z = H x * H z * ∫ γ, through k t (gauge3D γ x) z ∂gH := by
  rw [mixed, sum_avg_mul_raw_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun γ ↦ ?_)
  dsimp only
  rw [sum_rawSliceFeat_mul G R ht, halfSpat3D_gauge3D]
  rfl

theorem through_cont (x z : X) :
    Continuous (fun γ : Site3D S → G ↦ through k t (gauge3D γ x) z) :=
  continuous_finsetProd _ fun e _ ↦ (continuous_wPoly G R t _).comp
    (((continuous_apply e).comp (contGauge S x)).mul continuous_const)

theorem mixed_cont (x z : X) :
    Continuous (fun γ : Site3D S → G ↦ mixed S k t x (gauge3D γ z)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((continuous_rawSliceFeat G R t i).comp (contGauge S z))

theorem mixed_right (ht : 0 ≤ t) (x g z : X) :
    Triple (mixed S k t (x * g) z) (mixed S k t x z) (mixed S k t (x * g⁻¹) z)
      (price t g) := by
  rw [mixed_average S k t ht, mixed_average S k t ht, mixed_average S k t ht]
  exact ((spatial k ht x g).scale (spatial_pos S t k ht z).le).mul
    (Triple.average (through_cont S k t _ z) (through_cont S k t x z)
      (through_cont S k t _ z) (temporal k ht x g z))

theorem layer_right (ht : 0 ≤ t) (x g z : X) :
    Triple (LK (x * g) z) (LK x z) (LK (x * g⁻¹) z) (price t g) := by
  rw [layer_average, layer_average, layer_average]
  exact Triple.average (mixed_cont S k t _ z) (mixed_cont S k t x z) (mixed_cont S k t _ z)
    (fun _ ↦ mixed_right S k t ht x g _)

theorem vacuum_right (ht : 0 ≤ t) {b : B} (hb : E b = Λ) (x g : X) :
    Triple (V b (x * g)) (V b x) (V b (x * g⁻¹)) (price t g) := by
  have hc (y : X) := (layer_cont S t k y).mul (vacuum_cont S t k b)
  have he : Triple (Trs (V b) (x * g))
      (Trs (V b) x) (Trs (V b) (x * g⁻¹)) (price t g) :=
    Triple.average (μ := μS) (hc _) (hc _) (hc _)
      (fun z ↦ (layer_right S k t ht x g z).scale (abs_nonneg _))
  have hp := gramTopEig_pos G R ht S k
  simp_rw [vacuum_eigen S t k ht hb] at he
  simpa only [inv_mul_cancel_left₀ hp.ne'] using he.const (inv_nonneg.mpr hp.le)

theorem transition_right (ht : 0 ≤ t) {b : B} (hb : E b = Λ)
    (x g y : X) :
    Triple (P b x (y * g)) (P b x y) (P b x (y * g⁻¹)) (2 * price t g) := by
  have hk := layer_right S k t ht y g x
  rw [layer_symm _ _ _ _ x, layer_symm _ _ _ y x, layer_symm _ _ _ (y * g⁻¹) x] at hk
  have hp := mul_pos (gramTopEig_pos G R ht S k) (vacuum_pos S t k ht hb x)
  simp only [transition, div_eq_mul_inv, two_mul]
  exact (hk.mul (vacuum_right S k t ht hb y g)).scale (inv_nonneg.mpr hp.le)

end Layer

section Translation

variable {X : Type*} [Group X]

theorem translated_sq {p : X → ℝ}
    {g : X} {k : ℝ} (h : ∀ y, Triple (p (y * g)) (p y) (p (y * g⁻¹)) k)
    (y : X) : p (y * g) ^ 2 ≤ Real.exp k * p (y * (g * g)) * p y := by
  simpa only [mul_inv_cancel_right, mul_assoc y g g] using (h (y * g)).bound

def excess (p : X → ℝ) (g : X) (k : ℝ) (y : X) :=
  Real.exp k * p (y * (g * g)) + p y - 2 * p (y * g)

theorem excess_bound {p : X → ℝ} (hp : ∀ y, 0 < p y)
    {g : X} {k : ℝ} (h : ∀ y, Triple (p (y * g)) (p y) (p (y * g⁻¹)) k)
    (y : X) (d : ℝ) :
    Triple (excess p g k y) (|(p (y * g) - p y) * d|) (p y * d ^ 2) 0 := by
  have he : (p (y * g) - p y) ^ 2 ≤ excess p g k y * p y := by
    unfold excess
    linarith only [translated_sq h y]
  refine ⟨nonneg_of_mul_nonneg_left ((sq_nonneg _).trans he) (hp y), abs_nonneg _,
    mul_nonneg (hp y).le (sq_nonneg _), ?_⟩
  rw [sq_abs, mul_pow, Real.exp_zero, one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

variable [MeasurableSpace X] [MeasurableMul X]
    {μS : Measure X} [μS.IsMulRightInvariant]

theorem invariant (g : X) (f : X → ℝ) :
    ∫ y, f (y * g) ∂μS = ∫ y, f y ∂μS := by
  exact integral_mul_right_eq_self f g

theorem pull (g : X) (p f : X → ℝ) :
    ∫ y, p y * f (y * g⁻¹) ∂μS = ∫ y, p (y * g) * f y ∂μS := by
  rw [← invariant g (fun y ↦ p y * f (y * g⁻¹))]
  simp only [mul_inv_cancel_right]

variable [TopologicalSpace X] [IsTopologicalGroup X] [BorelSpace X]
    [CompactSpace X] [IsFiniteMeasure μS]

theorem likelihood_bound {p : X → ℝ} (hc : Continuous p) (hp : ∀ y, 0 < p y)
    (hm : ∫ y, p y ∂μS = 1) {g : X} {k : ℝ}
    (h : ∀ y, Triple (p (y * g)) (p y) (p (y * g⁻¹)) k) :
    ∫ y, p (y * g) ^ 2 / p y ∂μS ≤ Real.exp k := by
  have hc' (u : X) : Continuous (fun y ↦ p (y * u)) :=
    hc.comp (continuous_id'.mul continuous_const)
  have hi : Integrable (fun y ↦ p (y * g) ^ 2 / p y) μS :=
    cInt (((hc' g).pow 2).div hc fun y ↦ (hp y).ne')
  refine (integral_mono hi ((cInt (hc' (g * g))).const_mul (Real.exp k))
    (fun y ↦ (div_le_iff₀ (hp y)).mpr (translated_sq h y))).trans_eq ?_
  rw [integral_const_mul, invariant, hm, mul_one]

theorem translated_mean {p : X → ℝ} (hc : Continuous p) (hp : ∀ y, 0 < p y)
    (hm : ∫ y, p y ∂μS = 1) {g : X} {k : ℝ}
    (h : ∀ y, Triple (p (y * g)) (p y) (p (y * g⁻¹)) k)
    {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    ((∫ y, p y * f (y * g⁻¹) ∂μS) - ∫ y, p y * f y ∂μS) ^ 2 ≤
      (Real.exp k - 1) * ∫ y, p y * (c - f y) ^ 2 ∂μS := by
  have hc' (u : X) : Continuous (fun y ↦ p (y * u)) :=
    hc.comp (continuous_id'.mul continuous_const)
  have hi (u : X) : Integrable (fun y ↦ p (y * u)) μS := cInt (hc' u)
  have hξ : Continuous (excess p g k) :=
    ((continuous_const.mul (hc' (g * g))).add hc).sub (continuous_const.mul (hc' g))
  have hξ' : ∫ y, excess p g k y ∂μS = Real.exp k - 1 := by
    unfold excess
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul,
      invariant, invariant, hm]
    · ring
    · exact (hi _).const_mul _
    · exact cInt hc
    · exact ((hi _).const_mul _).add (cInt hc)
    · exact (hi _).const_mul _
  have hd : Continuous (fun y ↦ (p (y * g) - p y) * (c - f y)) :=
    ((hc' g).sub hc).mul (continuous_const.sub hf)
  have ht := (Triple.average (μ := μS) hξ hd.abs (hc.mul ((continuous_const.sub hf).pow 2))
    (fun y ↦ excess_bound hp h y (c - f y))).bound
  rw [hξ', Real.exp_zero, one_mul] at ht
  have hu := abs_integral_le_integral_abs (μ := μS)
    (f := fun y ↦ (p (y * g) - p y) * (c - f y))
  have he : ∫ y, (p (y * g) - p y) * (c - f y) ∂μS =
      (∫ y, p y * f y ∂μS) - ∫ y, p (y * g) * f y ∂μS := by
    simp_rw [mul_sub, sub_mul]
    rw [integral_sub, integral_sub, integral_sub, integral_mul_const, integral_mul_const,
      invariant, hm]
    · ring
    all_goals apply cInt; fun_prop
  rw [he] at hu
  rw [pull, sub_sq_comm]
  refine le_trans ?_ ht
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hu _

end Translation

section Moments

variable {X : Type*} [Group X]

theorem arithmetic (u : ℕ → ℝ) (k : ℝ)
    (h : ∀ r, 2 * u (r + 1) ≤ k + u (r + 2) + u r) (n : ℕ) :
    u 0 + n * (u 1 - u 0) ≤ u n + n * ((n : ℝ) - 1) / 2 * k := by
  have he (r : ℕ) : u 1 - u 0 ≤ u (r + 1) - u r + r * k := by
    induction r with
    | zero => simp
    | succ r ihr =>
      push_cast
      linarith only [ihr, h r]
  induction n with
  | zero => simp
  | succ n ihn =>
    push_cast
    linarith only [ihn, he n]

theorem nth_step {p : X → ℝ} (hp : ∀ y, 0 < p y)
    {g : X} {k : ℝ} (h : ∀ y, Triple (p (y * g)) (p y) (p (y * g⁻¹)) k)
    (n : ℕ) (y : X) :
    p y * (p (y * g) / p y) ^ n ≤
      Real.exp (n * ((n : ℝ) - 1) / 2 * k) * p (y * g ^ n) := by
  let u (r : ℕ) := Real.log (p (y * g ^ r))
  have he (r : ℕ) : 2 * u (r + 1) ≤ k + u (r + 2) + u r := by
    have ha := Real.log_le_log (pow_pos (hp _) 2) (translated_sq h (y * g ^ r))
    rw [Real.log_pow, Real.log_mul (mul_pos (Real.exp_pos _) (hp _)).ne' (hp _).ne',
      Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp] at ha
    norm_num only [Nat.cast_ofNat] at ha
    simpa only [u, pow_succ, mul_assoc] using ha
  have hu := arithmetic u k he n
  simp only [u, pow_zero, mul_one, pow_one] at hu
  apply (Real.log_le_log_iff (mul_pos (hp y) (pow_pos (div_pos (hp _) (hp y)) n))
    (mul_pos (Real.exp_pos _) (hp _))).mp
  rw [Real.log_mul (hp _).ne' (pow_pos (div_pos (hp _) (hp _)) n).ne',
    Real.log_pow, Real.log_div (hp _).ne' (hp _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp]
  linarith only [hu]

variable [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [μ.IsMulRightInvariant] [IsFiniteMeasure μ]

theorem likelihood_moments {p : X → ℝ} (hc : Continuous p) (hp : ∀ y, 0 < p y)
    (hm : ∫ y, p y ∂μ = 1) {g : X} {k : ℝ}
    (h : ∀ y, Triple (p (y * g)) (p y) (p (y * g⁻¹)) k) (n : ℕ) :
    ∫ y, p y * (p (y * g) / p y) ^ n ∂μ ≤ Real.exp (n * ((n : ℝ) - 1) / 2 * k) := by
  have he (u : X) : Continuous (fun y ↦ p (y * u)) :=
    hc.comp (continuous_id'.mul continuous_const)
  have hi := hc.mul (((he g).div hc fun y ↦ (hp y).ne').pow n)
  refine (integral_mono (cInt hi) ((cInt (he (g ^ n))).const_mul _) (nth_step hp h n)).trans_eq ?_
  rw [integral_const_mul, invariant, hm, mul_one]

end Moments

section Response

open Aperanton.LocalRigidityOfSurvivingWilsonTransferModes4D
  (mean cost cost_nonneg cost_cont packet packet_cont)
open Aperanton.ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D
  (cluster motion scale space label)

variable {S : Fin 3 → ℕ} [∀ i, NeZero (S i)]
local notation "X" => Config S
local notation "μS" => sliceHaar3D G S

theorem Triple.enlarge {x y z a b : ℝ} (h : Triple x y z a) (he : a ≤ b) :
    Triple x y z b :=
  ⟨h.left, h.mid, h.right, h.bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) h.left) h.right)⟩

variable (k : ℕ) {t : ℝ} {b : Modes S k}
local notation "P" => transition S t k b
local notation "E" => gramEig G S R t k
local notation "Λ" => gramTopEig G S R t k

theorem slice_likelihood (ht : 0 ≤ t) (hb : E b = Λ) (x g : X) :
    ∫ y, P x (y * g) ^ 2 / P x y ∂μS ≤ Real.exp (totalPrice t g) := by
  have : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
  exact likelihood_bound (transition_cont S t k b x) (transition_pos S t k ht hb x)
    (transition_mass S t k ht hb x) (g := g) (fun y ↦
      (transition_right S k t ht hb x g y).enlarge (price_le ht g))

theorem slice_moments (ht : 0 ≤ t) (hb : E b = Λ) (x g : X) (n : ℕ) :
    ∫ y, P x y * (P x (y * g) / P x y) ^ n ∂μS ≤
      Real.exp (n * ((n : ℝ) - 1) / 2 * totalPrice t g) := by
  have : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
  exact likelihood_moments (transition_cont S t k b x) (transition_pos S t k ht hb x)
    (transition_mass S t k ht hb x) (g := g) (fun y ↦
      (transition_right S k t ht hb x g y).enlarge (price_le ht g)) n

theorem shifted_prediction (ht : 0 ≤ t) (hb : E b = Λ) (x g : X) {f : X → ℝ}
    (hf : Continuous f) :
    (mean S t k b (fun y ↦ f (y * g⁻¹)) x - mean S t k b f x) ^ 2 ≤
      (Real.exp (totalPrice t g) - 1) * cost S t k b f x := by
  have : Measure.IsMulRightInvariant μS := by unfold sliceHaar3D; infer_instance
  exact translated_mean (transition_cont S t k b x) (transition_pos S t k ht hb x)
    (transition_mass S t k ht hb x) (g := g) (fun y ↦
      (transition_right S k t ht hb x g y).enlarge (price_le ht g)) hf (f x)

theorem all_translations {L j : ℕ} [NeZero L] (hj : 120 ≤ j)
    (ht : t ∈ band j) (hl : 2 * (L / 2) = L) [NeZero (L / 2)] {i : label L j}
    (hb : gramEig G (space L) R t (4 * j) i = gramTopEig G (space L) R t (4 * j))
    (a : label L j → ℝ) (ha : ∀ n, n ∉ cluster L j t i → a n = 0) :
    let F := packet (space L) t (4 * j) i a
    let M := mean (space L) t (4 * j) i
    let V := vacuum (space L) t (4 * j) i
    let ν := sliceHaar3D G (space L)
    ∃ h : Config (space L) → ℝ, Continuous h ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x g, (M (fun y ↦ F (y * g⁻¹)) x - M F x) ^ 2 ≤
        (Real.exp (totalPrice t g) - 1) * h x) ∧
      L * (∫ x, V x ^ 2 * h x ∂ν) ≤ 2 * scale L j t * ∫ x, V x ^ 2 * F x ^ 2 ∂ν := by
  intro F M V ν
  have ht' := (band_bound hj ht).1.le
  have hf : Continuous F := packet_cont _ _ _ ht' hb a
  exact ⟨cost (space L) t (4 * j) i F, cost_cont _ _ _ ht' hb hf,
    cost_nonneg _ _ _ ht' hb F, fun x g ↦ shifted_prediction _ ht' hb x g hf,
    motion _ _ _ hj ht hl hb a ha⟩

end Response

section Wilson

open Aperanton.SU2RotationVariance (field s cs av)
open Aperanton.CovariantGradientGapOnTypicalSU2WilsonFields4D (sum_shift)

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => field N
local notation "Ω" => linkHaar4D G N

private abbrev Face := { ab : Fin 4 × Fin 4 // ab.1 < ab.2 }

def distance4 (g : X) := ∑ e, turn (g e) ^ 2

def price4 (t : ℝ) (g : X) :=
  24 * t * frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) * distance4 g

theorem plaquette_price (g : X) : ∑ p, plaqTurnDist R g p ^ 2 ≤ 24 * distance4 g := by
  let F := fun (i : Fin 4) (x : Site4D N) ↦ turn (g (x, i)) ^ 2
  have ht (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    linarith only [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg (a + b - c - d)]
  have hs (f : Site4D N → ℝ) (i : Fin 4) :
      ∑ x, f (shiftSite4D x i) = ∑ x, f x := sum_shift f i 1
  have ha (p : Face) :
      ∑ x, plaqTurnDist R g (x, p) ^ 2 ≤
        8 * ((∑ x, F p.1.1 x) + ∑ x, F p.1.2 x) := by
    have hp (x : Site4D N) : plaqTurnDist R g (x, p) ^ 2 ≤
        4 * (F p.1.1 x + F p.1.2 (shiftSite4D x p.1.1) +
          F p.1.1 (shiftSite4D x p.1.2) + F p.1.2 x) := ht _ _ _ _
    refine (Finset.sum_le_sum fun x _ ↦ hp x).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hs, hs]
    ring
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun p _ ↦ ha p).trans_eq ?_
  have he : (Finset.univ : Finset Face) = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
      ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} :=
    by decide
  rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, distance4, Fintype.sum_prod_type,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Fin.sum_univ_four]
  dsimp [F, turn]
  ring

theorem score_shift {t : ℝ} (ht : 0 ≤ t) (U g : X) :
    2 * wilsonAction4D s t U ≤
      price4 t g + wilsonAction4D s t (U * g) + wilsonAction4D s t (U * g⁻¹) := by
  let C := frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have h (p : Plaquette4D N) :
      2 * s (plaquetteHolonomy4D U p) ≤ C * plaqTurnDist R g p ^ 2 +
        s (plaquetteHolonomy4D (U * g) p) + s (plaquetteHolonomy4D (U * g⁻¹) p) := by
    have he := (abs_le.mp
      (pairClose_charPlaq R (pairClose_plaquetteHolonomy4D_rightMove R g U p)).2).1
    change -(C * plaqTurnDist R g p ^ 2) ≤ s (plaquetteHolonomy4D (U * g) p) +
      s (plaquetteHolonomy4D (U * g⁻¹) p) - 2 * s (plaquetteHolonomy4D U p) at he
    linarith only [he]
  have ha := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ h p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at ha
  unfold price4 wilsonAction4D
  unfold C at ha
  linarith only [mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_left (plaquette_price g)
    (mul_nonneg ht (frobNorm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)))]

def density (t : ℝ) (U : X) := wilsonBoltzmann4D s t U / wilsonPartition4D G s t N

theorem density_pos (t : ℝ) (U : X) : 0 < density t U :=
  div_pos (wilsonBoltzmann4D_pos _ _ _) (wilsonPartition4D_pos G cs _ _)

theorem density_cont (t : ℝ) : Continuous (density (N := N) t) :=
  (continuous_wilsonBoltzmann4D G cs t).div_const _

theorem density_mass (t : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    ∫ U, density t U ∂linkHaar4D G N = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (wilsonPartition4D_pos G cs t N).ne'

theorem wilson_right {t : ℝ} (ht : 0 ≤ t) (g U : X) :
    Triple (density t (U * g)) (density t U) (density t (U * g⁻¹)) (price4 t g) := by
  have h : Triple (wilsonBoltzmann4D s t (U * g)) (wilsonBoltzmann4D s t U)
      (wilsonBoltzmann4D s t (U * g⁻¹)) (price4 t g) := by
    refine ⟨(wilsonBoltzmann4D_pos _ _ _).le, (wilsonBoltzmann4D_pos _ _ _).le,
      (wilsonBoltzmann4D_pos _ _ _).le, ?_⟩
    unfold wilsonBoltzmann4D
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← two_mul]
    exact score_shift ht U g
  simpa only [density, div_eq_mul_inv] using h.scale (inv_nonneg.mpr
    (wilsonPartition4D_pos G cs t N).le)

theorem expect_density (t : ℝ) (f : X → ℝ) : av t N f = ∫ U, density t U * f U ∂Ω := by
  unfold av ymExpect4D density
  simp_rw [div_mul_eq_mul_div]
  exact (integral_div _ _).symm

theorem wilson_moments {t : ℝ} (ht : 0 ≤ t) (g : X) (n : ℕ) :
    av t N (fun U ↦ Real.exp (n * (wilsonAction4D s t (U * g) - wilsonAction4D s t U))) ≤
      Real.exp (n * ((n : ℝ) - 1) / 2 * price4 t g) := by
  have : Measure.IsMulRightInvariant Ω := by unfold linkHaar4D; infer_instance
  have h := likelihood_moments (density_cont t) (density_pos t) (density_mass t N)
    (wilson_right ht g) n
  have he (U : X) : Real.exp (n * (wilsonAction4D s t (U * g) - wilsonAction4D s t U)) =
      (density t (U * g) / density t U) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_sub, density, density,
      div_div_div_cancel_right₀ (wilsonPartition4D_pos G cs t N).ne']
    rfl
  rw [expect_density]
  simp_rw [he]
  exact h

theorem wilson_response {t : ℝ} (ht : 0 ≤ t) (g : X) {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    (av t N (fun U ↦ f (U * g⁻¹)) - av t N f) ^ 2 ≤
      (Real.exp (price4 t g) - 1) * av t N (fun U ↦ (c - f U) ^ 2) := by
  have : Measure.IsMulRightInvariant Ω := by unfold linkHaar4D; infer_instance
  rw [expect_density, expect_density, expect_density]
  exact translated_mean (density_cont t) (density_pos t) (density_mass t N)
    (wilson_right ht g) hf c

end Wilson

end Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D
