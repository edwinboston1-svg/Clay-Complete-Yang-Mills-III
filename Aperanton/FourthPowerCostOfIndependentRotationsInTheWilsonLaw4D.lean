import Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D
import Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D

/-!
# Fourth powers of link displacements in the SU(2) Wilson law

For a density p compare the likelihoods a and b of one translation
and its inverse. Write h = (a + b) / 2 and d = a b. A change of
variables gives the identity 2 E h² = E (h / d + d), also with
any nonnegative weight fixed by the translation. Hence a bound k
on the absolute second difference of log p gives

    E h² ≤ 1 + (exp k − 1)².

On the Wilson lattice the second difference costs the square of the
displacement. Separated plaquettes allow iteration of the weighted
identity. Gauge symmetry supplies the independent sign changes at the
targets of the rotated links.
-/

noncomputable section

open MeasureTheory Finset Filter
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimultaneousRightTranslationsOfTheWilsonTransferLaw4D
  (invariant pull Triple density density_mass density_pos density_cont expect_density
    price4 distance4 turn plaquette_price)
open Aperanton.KernelBracketAlongAnyPairOfMovesAndUnitaryWordCalculus4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)

namespace Aperanton.FourthPowerCostOfIndependentRotationsInTheWilsonLaw4D

private lemma cInt {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Scalar

def loss (k : ℝ) := (Real.exp k - 1) ^ 2

theorem loss_nn (k : ℝ) : 0 ≤ loss k := sq_nonneg _

theorem reciprocal {d k : ℝ} (hd : 0 < d) (h : |Real.log d| ≤ k) :
    (d - 1) ^ 2 ≤ loss k ∧ (d⁻¹ - 1) ^ 2 ≤ loss k := by
  have he : d ≤ Real.exp k := by
    simpa only [Real.exp_log hd] using Real.exp_le_exp.mpr (abs_le.mp h).2
  have hi : d⁻¹ ≤ Real.exp k := by
    rw [← Real.exp_log (inv_pos.mpr hd), Real.log_inv]
    exact Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp h).1)
  have ha : 2 ≤ d + d⁻¹ := by
    have hh := div_nonneg (sq_nonneg (d - 1)) hd.le
    field_simp at hh ⊢
    linarith
  constructor
  · exact sq_le_sq' (by linarith only [ha, hi]) (by linarith only [he])
  · exact sq_le_sq' (by linarith only [ha, he]) (by linarith only [hi])

theorem scalar {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |Real.log (a * b)| ≤ k) :
    let u := (a + b) / 2
    2 * u ^ 2 - (a ^ 2 + b ^ 2) / 2 + (a⁻¹ + b⁻¹) / 2 ≤
      u ^ 2 / 2 + 3 / 2 * (1 + loss k) := by
  intro u
  let d := a * b
  obtain ⟨hl, hr⟩ := reciprocal (mul_pos ha hb) h
  have hi : (a⁻¹ + b⁻¹) / 2 = u * d⁻¹ := by
    unfold u d
    field_simp
    ring
  have he : 2 * u ^ 2 - (a ^ 2 + b ^ 2) / 2 = d := by unfold u d; ring
  rw [hi, he]
  change (d - 1) ^ 2 ≤ loss k at hl
  change (d⁻¹ - 1) ^ 2 ≤ loss k at hr
  have hd : d * d⁻¹ = 1 := mul_inv_cancel₀ (mul_pos ha hb).ne'
  linarith only [hl, hr, hd, sq_nonneg (u - 1 - (d⁻¹ - 1)),
    sq_nonneg ((d - 1) + (d⁻¹ - 1))]

end Scalar

section One

variable {X : Type*} [Group X]

def ratio (p : X → ℝ) (g : X) (x : X) := p (x * g) / p x

def evenRatio (p : X → ℝ) (g : X) (x : X) := (ratio p g x + ratio p g⁻¹ x) / 2

def Bounds (p : X → ℝ) (g : X) (k : ℝ) :=
  ∀ x, |Real.log (ratio p g x * ratio p g⁻¹ x)| ≤ k

variable {p : X → ℝ}

theorem ratio_pos (hp : ∀ x, 0 < p x) (g x : X) : 0 < ratio p g x :=
  div_pos (hp _) (hp _)

theorem even_pos (hp : ∀ x, 0 < p x) (g x : X) : 0 < evenRatio p g x :=
  half_pos (add_pos (ratio_pos hp g x) (ratio_pos hp g⁻¹ x))

theorem inv_fixed {g : X} {w : X → ℝ} (hw : ∀ x, w (x * g) = w x) (x : X) :
    w (x * g⁻¹) = w x := by
  simpa only [inv_mul_cancel_right] using (hw (x * g⁻¹)).symm

variable [TopologicalSpace X] [IsTopologicalGroup X]

theorem ratio_cont (hc : Continuous p) (hp : ∀ x, 0 < p x) (g : X) :
    Continuous (ratio p g) :=
  (hc.comp (continuous_id'.mul continuous_const)).div hc (fun x ↦ (hp x).ne')

theorem even_cont (hc : Continuous p) (hp : ∀ x, 0 < p x) (g : X) :
    Continuous (evenRatio p g) :=
  ((ratio_cont hc hp g).add (ratio_cont hc hp g⁻¹)).div_const _

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulRightInvariant] [IsFiniteMeasure μ]

omit [CompactSpace X] [IsFiniteMeasure μ] in
theorem square_move (hp : ∀ x, 0 < p x) {g : X} {w : X → ℝ}
    (hw : ∀ x, w (x * g) = w x) :
    (∫ x, p x * w x * ratio p g x ^ 2 ∂μ) =
      ∫ x, p x * w x * (ratio p g⁻¹ x)⁻¹ ∂μ := by
  rw [← invariant g (fun x ↦ p x * w x * (ratio p g⁻¹ x)⁻¹)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [ratio]
  rw [hw, mul_inv_cancel_right]
  rw [inv_div, div_pow, ← mul_div_assoc, ← mul_div_assoc]
  have hx := (hp x).ne'
  field_simp

theorem even_square (hc : Continuous p) (hp : ∀ x, 0 < p x)
    {g : X} {k : ℝ} (hk : Bounds p g k) {w : X → ℝ}
    (hw : Continuous w) (hn : ∀ x, 0 ≤ w x) (he : ∀ x, w (x * g) = w x) :
    (∫ x, p x * w x * evenRatio p g x ^ 2 ∂μ) ≤
      (1 + loss k) * ∫ x, p x * w x ∂μ := by
  let v := fun x ↦ p x * w x
  let u := fun x ↦ v x * evenRatio p g x ^ 2
  let a := fun y x ↦ v x * ratio p y x ^ 2
  let b := fun y x ↦ v x * (ratio p y x)⁻¹
  have iv : Integrable v μ := cInt (hc.mul hw)
  have iu : Integrable u μ := cInt ((hc.mul hw).mul ((even_cont hc hp g).pow 2))
  have ia (y) : Integrable (a y) μ := cInt ((hc.mul hw).mul ((ratio_cont hc hp y).pow 2))
  have ib (y) : Integrable (b y) μ :=
    cInt ((hc.mul hw).mul ((ratio_cont hc hp y).inv₀ (fun x ↦ (ratio_pos hp y x).ne')))
  have hm (x) : 4 * u x - (a g x + a g⁻¹ x) + (b g x + b g⁻¹ x) ≤
      u x + (3 * (1 + loss k)) * v x := by
    have hx := scalar (ratio_pos hp g x) (ratio_pos hp g⁻¹ x) (hk x)
    have hv : 0 ≤ v x := mul_nonneg (hp x).le (hn x)
    dsimp only [u, a, b, evenRatio]
    dsimp only at hx
    linarith only [mul_le_mul_of_nonneg_left hx hv]
  have hs := integral_mono (((iu.const_mul 4).sub ((ia g).add (ia g⁻¹))).add
    ((ib g).add (ib g⁻¹))) (iu.add (iv.const_mul (3 * (1 + loss k)))) hm
  have sa : (∫ x, a g x ∂μ) = ∫ x, b g⁻¹ x ∂μ := square_move hp he
  have sb : (∫ x, a g⁻¹ x ∂μ) = ∫ x, b g x ∂μ := by
    simpa only [a, b, v, inv_inv] using square_move (μ := μ) hp (inv_fixed he)
  simp only [Pi.add_apply, Pi.sub_apply] at hs
  have ia' : Integrable (fun x ↦ a g x + a g⁻¹ x) μ := (ia g).add (ia g⁻¹)
  have ib' : Integrable (fun x ↦ b g x + b g⁻¹ x) μ := (ib g).add (ib g⁻¹)
  have ic : Integrable (fun x ↦ 4 * u x - (a g x + a g⁻¹ x)) μ := (iu.const_mul 4).sub ia'
  rw [integral_add ic ib', integral_add iu (iv.const_mul _), integral_sub (iu.const_mul 4) ia',
    integral_add (ia g) (ia g⁻¹), integral_add (ib g) (ib g⁻¹),
    integral_const_mul, integral_const_mul, sa, sb] at hs
  change (∫ x, u x ∂μ) ≤ (1 + loss k) * ∫ x, v x ∂μ
  linarith only [hs]

end One

section Family

variable {X : Type*} [Group X] {ι : Type*} (p : X → ℝ) (g : ι → X)

def tilt (s : Finset ι) (x : X) := ∏ i ∈ s, evenRatio p (g i) x

def Separate (s : Finset ι) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, evenRatio p (g i) (x * g j) = evenRatio p (g i) x

def expense (k : ι → ℝ) (s : Finset ι) := ∏ i ∈ s, (1 + loss (k i))

variable {p g}

theorem tilt_pos (hp : ∀ x, 0 < p x) (s : Finset ι) (x : X) : 0 < tilt p g s x :=
  Finset.prod_pos (fun _ _ ↦ even_pos hp _ _)

theorem tilt_fixed {s : Finset ι} {i : ι} [DecidableEq ι] (hi : i ∉ s)
    (hs : Separate p g (insert i s)) (x : X) :
    tilt p g s (x * g i) = tilt p g s x := by
  refine Finset.prod_congr rfl (fun j hj ↦ hs j (mem_insert_of_mem hj) i
    (mem_insert_self _ _) ?_ x)
  exact ne_of_mem_of_not_mem hj hi

variable [TopologicalSpace X] [IsTopologicalGroup X]

theorem tilt_cont (hc : Continuous p) (hp : ∀ x, 0 < p x) (s : Finset ι) :
    Continuous (tilt p g s) := continuous_finsetProd _ (fun i _ ↦ even_cont hc hp (g i))

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [μ.IsMulRightInvariant] [IsFiniteMeasure μ]

theorem tilt_square (hc : Continuous p) (hp : ∀ x, 0 < p x) (hm : ∫ x, p x ∂μ = 1)
    {k : ι → ℝ} (hk : ∀ i, Bounds p (g i) (k i)) {s : Finset ι} (hs : Separate p g s) :
    ∫ x, p x * tilt p g s x ^ 2 ∂μ ≤ expense k s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tilt, expense, hm]
  | @insert i s hi ih =>
    have hw : Continuous (fun x ↦ tilt p g s x ^ 2) := (tilt_cont hc hp s).pow 2
    have ha := even_square (μ := μ) hc hp (hk i) hw (fun _ ↦ sq_nonneg _)
      (fun x ↦ congrArg (fun u : ℝ ↦ u ^ 2) (tilt_fixed hi hs x))
    have hsub : Separate p g s := fun j hj l hl ↦
      hs j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    have he (x) : p x * tilt p g (insert i s) x ^ 2 =
        p x * tilt p g s x ^ 2 * evenRatio p (g i) x ^ 2 := by
      unfold tilt
      rw [prod_insert hi, mul_pow]
      ring
    simp_rw [he]
    rw [expense, prod_insert hi]
    exact ha.trans (mul_le_mul_of_nonneg_left (ih hsub) (by have := loss_nn (k i); positivity))

theorem even_move (hc : Continuous p) (hp : ∀ x, 0 < p x)
    (a : X) {f : X → ℝ} (hf : Continuous f) :
    (∫ x, p x * (evenRatio p a x * f x) ∂μ) =
      ((∫ x, p x * f (x * a⁻¹) ∂μ) + ∫ x, p x * f (x * a) ∂μ) / 2 := by
  have hi (u : X) : Integrable (fun x ↦ p (x * u) * f x) μ :=
    cInt ((hc.comp (continuous_id'.mul continuous_const)).mul hf)
  have he (x) : p x * (evenRatio p a x * f x) =
      (p (x * a) * f x + p (x * a⁻¹) * f x) / 2 := by
    unfold evenRatio ratio
    field_simp [(hp x).ne']
  simp_rw [he]
  rw [integral_div, integral_add (hi a) (hi a⁻¹), ← pull, ← pull]
  simp only [inv_inv]

theorem product_response (hc : Continuous p) (hp : ∀ x, 0 < p x) (hm : ∫ x, p x ∂μ = 1)
    {k : ι → ℝ} (hk : ∀ i, Bounds p (g i) (k i)) {s : Finset ι} (hs : Separate p g s)
    (hT : ∫ x, p x * tilt p g s x ∂μ = 1) {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    ((∫ x, p x * (tilt p g s x * f x) ∂μ) - ∫ x, p x * f x ∂μ) ^ 2 ≤
      (expense k s - 1) * ∫ x, p x * (f x - c) ^ 2 ∂μ := by
  let T := tilt p g s
  have ht : Continuous T := tilt_cont hc hp s
  have hi : ∫ x, p x * (T x - 1) ^ 2 ∂μ ≤ expense k s - 1 := by
    have he (x) : p x * (T x - 1) ^ 2 = p x * T x ^ 2 - 2 * (p x * T x) + p x := by ring
    simp_rw [he]
    rw [integral_add, integral_sub, integral_const_mul, hm]
    · change (∫ x, p x * T x ∂μ) = 1 at hT
      rw [hT]
      have hu : ∫ x, p x * T x ^ 2 ∂μ ≤ expense k s := tilt_square hc hp hm hk hs
      linarith only [hu]
    all_goals apply cInt; fun_prop
  let z := fun x ↦ p x * (T x - 1) * (f x - c)
  have hz : Continuous z := by unfold z; fun_prop
  have he : ∫ x, z x ∂μ = (∫ x, p x * (T x * f x) ∂μ) - ∫ x, p x * f x ∂μ := by
    have he (x) : z x = p x * (T x * f x) - p x * f x - c * (p x * T x) + c * p x := by
      unfold z
      ring
    simp_rw [he]
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul, hm]
    · change (∫ x, p x * T x ∂μ) = 1 at hT
      rw [hT]
      ring
    all_goals apply cInt; fun_prop
  have hx (x) : Triple (p x * (T x - 1) ^ 2) |z x| (p x * (f x - c) ^ 2) 0 := by
    refine ⟨mul_nonneg (hp x).le (sq_nonneg _), abs_nonneg _,
      mul_nonneg (hp x).le (sq_nonneg _), ?_⟩
    rw [Real.exp_zero, sq_abs]
    unfold z
    exact le_of_eq (by ring)
  have hd := (Triple.average (μ := μ) (by fun_prop) hz.abs (by fun_prop) hx).bound
  rw [Real.exp_zero, one_mul] at hd
  rw [← he, ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs (μ := μ) (f := z)) 2).trans
    (hd.trans (mul_le_mul_of_nonneg_right hi
      (integral_nonneg (fun x ↦ mul_nonneg (hp x).le (sq_nonneg _)))))

end Family

local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R

open Aperanton.SU2RotationVariance (field av)

section Wilson

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => field N
local notation "L" => Link4D N
local notation "A" => wilsonAction4D χ
local notation "Ω" => linkHaar4D G N

theorem ratio_action (t : ℝ) (g U : X) :
    ratio (density t) g U = Real.exp (A t (U * g) - A t U) := by
  rw [ratio, density, density, div_div_div_cancel_right₀
    (wilsonPartition4D_pos G Aperanton.SU2RotationVariance.cs t N).ne', Real.exp_sub]
  rfl

theorem action_bound {t : ℝ} (ht : 0 ≤ t) (g U : X) :
    |A t (U * g) + A t (U * g⁻¹) - 2 * A t U| ≤ price4 t g := by
  let C := frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let D (p : Plaquette4D N) := χ (plaquetteHolonomy4D (U * g) p) +
    χ (plaquetteHolonomy4D (U * g⁻¹) p) - 2 * χ (plaquetteHolonomy4D U p)
  have hp (p) : |D p| ≤ C * plaqTurnDist R g p ^ 2 :=
    (pairClose_charPlaq R (pairClose_plaquetteHolonomy4D_rightMove R g U p)).2
  have hs := (Finset.abs_sum_le_sum_abs D univ).trans (Finset.sum_le_sum fun p _ ↦ hp p)
  rw [← Finset.mul_sum] at hs
  have he : A t (U * g) + A t (U * g⁻¹) - 2 * A t U = t * ∑ p, D p := by
    simp only [wilsonAction4D, D, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [he, abs_mul, abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (plaquette_price g)
    (show 0 ≤ C from frobNorm_nonneg _))) ht).trans_eq ?_
  unfold price4 C
  ring

theorem wilson_bounds {t : ℝ} (ht : 0 ≤ t) (g : X) :
    Bounds (density t) g (price4 t g) := by
  intro U
  rw [ratio_action, ratio_action, ← Real.exp_add, Real.log_exp]
  convert action_bound ht g U using 2
  ring

def target (i : L) := shiftSite4D i.1 i.2

def rotate (g : X) (i : L) : X := fun e ↦ if e = i then g i else 1

def restrictTo (g : X) (S : Finset L) : X := fun e ↦ if e ∈ S then g e else 1

def Incident (p : Plaquette4D N) (e : L) :=
  e = (p.1, p.2.1.1) ∨ e = (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
    e = (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ e = (p.1, p.2.1.2)

def Spaced (S : Finset L) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → target i ≠ target j ∧
    ∀ p, Incident p i → ¬ Incident p j

omit [∀ i, NeZero (N i)] in
theorem restrict_insert (g : X) (S : Finset L) {i : L} (hi : i ∉ S) :
    restrictTo g (insert i S) = restrictTo g S * rotate g i := by
  funext e
  by_cases he : e = i
  · subst e; simp [restrictTo, rotate, hi]
  · simp [restrictTo, rotate, he]

omit [∀ i, NeZero (N i)] in
theorem outside (g : X) {i : L} {p : Plaquette4D N} (hi : ¬ Incident p i) (U : X) :
    plaquetteHolonomy4D (U * rotate g i) p = plaquetteHolonomy4D U p := by
  simp only [Incident, not_or] at hi
  simp only [plaquetteHolonomy4D, Pi.mul_apply, rotate, ite_eq_right (Ne.symm hi.1),
    ite_eq_right (Ne.symm hi.2.1), ite_eq_right (Ne.symm hi.2.2.1),
    ite_eq_right (Ne.symm hi.2.2.2), mul_one]

omit [∀ i, NeZero (N i)] in
theorem inv_rotate (g : X) (i : L) : (rotate g i)⁻¹ = rotate g⁻¹ i := by
  funext e
  by_cases he : e = i <;> simp [rotate, he]

omit [∀ i, NeZero (N i)] in
theorem commute_rotate (g h : X) {i j : L} (hij : i ≠ j) :
    rotate g i * rotate h j = rotate h j * rotate g i := by
  funext e
  by_cases he : e = i
  · subst e; simp [rotate, hij]
  · simp [rotate, he]

theorem ratio_fixed (t : ℝ) (g h : X) {i j : L} (hij : i ≠ j)
    (hp : ∀ p, Incident p i → ¬ Incident p j) (U : X) :
    ratio (density t) (rotate g i) (U * rotate h j) = ratio (density t) (rotate g i) U := by
  rw [ratio_action, ratio_action, wilsonAction4D, wilsonAction4D, wilsonAction4D,
    wilsonAction4D, ← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
  refine congrArg Real.exp (congrArg (t * ·) (Finset.sum_congr rfl ?_))
  intro p _
  by_cases hi : Incident p i
  · rw [mul_assoc, ← commute_rotate g h hij, ← mul_assoc, outside h (hp p hi),
      outside h (hp p hi)]
  · rw [outside g hi, outside g hi, sub_self, sub_self]

theorem wilson_separate (t : ℝ) (g : X) {S : Finset L} (hs : Spaced S) :
    Separate (density t) (rotate g) S := by
  intro i hi j hj hij U
  have h := (hs i hi j hj hij).2
  rw [evenRatio, evenRatio, inv_rotate, ratio_fixed t g g hij h, ratio_fixed t g⁻¹ g hij h]

theorem single_price (t : ℝ) (g : X) (i : L) :
    price4 t (rotate g i) = 24 * t * frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) * turn (g i) ^ 2 := by
  unfold price4 distance4
  rw [Finset.sum_eq_single i]
  · simp only [rotate, ite_true]
  · intro j _ hj
    simp [rotate, hj, turn, su2FundRep.ρ_one, Aperanton.SimpleLieMatrixReduction4D.frobNorm]
  · simp

end Wilson

section Inversion

open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
  (dg rho_dg_explicit exists_conj_dg)

theorem swap_diagonal (θ : ℝ) : su2Swap * dg θ * su2Swap⁻¹ = (dg θ)⁻¹ := by
  suffices su2Swap * dg θ = (dg θ)⁻¹ * su2Swap by rw [this, mul_inv_cancel_right]
  apply su2_ext_iff.mpr
  change su2FundRep.ρ (su2Swap * dg θ) = su2FundRep.ρ ((dg θ)⁻¹ * su2Swap)
  rw [su2FundRep.ρ_mul, su2FundRep.ρ_mul, ρ_inv_eq_conjTranspose, rho_dg_explicit]
  change !![(0 : ℂ), -1; 1, 0] * _ = _ * !![(0 : ℂ), -1; 1, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem reversible_rotation (u : G) : ∃ a : G, a * u * a⁻¹ = u⁻¹ := by
  obtain ⟨v, hv⟩ := exists_conj_dg u
  refine ⟨v * su2Swap * v⁻¹, ?_⟩
  let θ := Real.arccos (χ u / 2)
  change u = v * dg θ * v⁻¹ at hv
  calc
    _ = v * (su2Swap * dg θ * su2Swap⁻¹) * v⁻¹ := by rw [hv]; group
    _ = u⁻¹ := by rw [swap_diagonal θ, hv]; group

variable {N : Fin 4 → ℕ}

local notation "X" => field N
local notation "L" => Link4D N

def frame (g : X) (i : L) (x : Site4D N) : G :=
  if x = target i then Classical.choose (reversible_rotation (g i)) else 1

def flipAt (g : X) (i : L) (U : X) := gaugeTransform4D (frame g i) U

theorem flip_same (g : X) (i : L) (U : X) :
    flipAt g i (U * rotate g i) = flipAt g i U * (rotate g i)⁻¹ := by
  funext e
  simp only [flipAt, gaugeTransform4D, rotate, Pi.mul_apply, Pi.inv_apply]
  by_cases he : e = i
  · subst e
    simp only [ite_true]
    let a := frame g i (target i)
    have hh : a * g i * a⁻¹ = (g i)⁻¹ := by
      unfold a frame
      rw [ite_eq_left rfl]
      exact Classical.choose_spec (reversible_rotation (g i))
    change frame g i i.1 * (U i * g i) * a⁻¹ = frame g i i.1 * U i * a⁻¹ * (g i)⁻¹
    rw [← hh]
    group
  · simp [he]

theorem flip_other (g : X) {i j : L} (h : target i ≠ target j) (U : X) :
    flipAt g i (U * rotate g j) = flipAt g i U * rotate g j := by
  funext e
  simp only [flipAt, gaugeTransform4D, rotate, Pi.mul_apply]
  by_cases he : e = j
  · subst e
    have ha : frame g i (shiftSite4D j.1 j.2) = 1 := ite_eq_right (Ne.symm h)
    simp only [ite_true, ha, inv_one, mul_one, mul_assoc]
  · simp [he]

theorem flip_other_inv (g : X) {i j : L} (h : target i ≠ target j) (U : X) :
    flipAt g i (U * (rotate g j)⁻¹) = flipAt g i U * (rotate g j)⁻¹ := by
  have hm := flip_other g h (U * (rotate g j)⁻¹)
  rw [inv_mul_cancel_right] at hm
  rw [hm, mul_inv_cancel_right]

variable [∀ i, NeZero (N i)]

theorem density_flip (t : ℝ) (g : X) (i : L) (U : X) :
    density t (flipAt g i U) = density t U := by
  unfold density flipAt
  rw [wilsonBoltzmann4D_gauge_invariant _ (charPlaq_conj G R)]

theorem tilt_flip (t : ℝ) (g : X) {i : L} {S : Finset L} (hi : i ∉ S)
    (hs : Spaced (insert i S)) (U : X) :
    tilt (density t) (rotate g) S (flipAt g i U) = tilt (density t) (rotate g) S U := by
  refine Finset.prod_congr rfl ?_
  intro j hj
  have ha := (hs i (mem_insert_self _ _) j (mem_insert_of_mem hj)
    (ne_of_mem_of_not_mem hj hi).symm).1
  unfold evenRatio ratio
  rw [← flip_other g ha, ← flip_other_inv g ha, density_flip, density_flip, density_flip]

end Inversion

section Comparison

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => field N
local notation "L" => Link4D N
local notation "Ω" => linkHaar4D G N

theorem even_removal (t : ℝ) (g : X) (i : L) {f : X → ℝ} (hf : Continuous f)
    (he : ∀ U, f (flipAt g i U) = f U) :
    av t N (fun U ↦ evenRatio (density t) (rotate g i) U * f U) =
      av t N (fun U ↦ f (U * rotate g i)) := by
  have : Measure.IsMulRightInvariant Ω := by unfold linkHaar4D; infer_instance
  have ha : av t N (fun U ↦ f (U * (rotate g i)⁻¹)) =
      av t N (fun U ↦ f (U * rotate g i)) := by
    change ymExpect4D G χ t N (fun U ↦ f (U * (rotate g i)⁻¹)) = _
    rw [← ymExpect4D_gauge_invariant G (charPlaq_conj G R) t N
      (fun U ↦ f (U * (rotate g i)⁻¹)) (frame g i)]
    change av t N (fun U ↦ f (flipAt g i U * (rotate g i)⁻¹)) = _
    simp_rw [← flip_same, he]
  rw [expect_density, even_move (density_cont t) (density_pos t) (rotate g i) hf,
    ← expect_density, ← expect_density, ha]
  ring

theorem removal (t : ℝ) (g : X) {S : Finset L} (hs : Spaced S)
    {f : X → ℝ} (hf : Continuous f)
    (he : ∀ i ∈ S, ∀ U, f (flipAt g i U) = f U) :
    av t N (fun U ↦ tilt (density t) (rotate g) S U * f U) =
      av t N (fun U ↦ f (U * restrictTo g S)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have h : restrictTo g ∅ = 1 := by funext i; simp [restrictTo]
    simp [tilt, h]
  | @insert i S hi ih =>
    let T := tilt (density t) (rotate g) S
    have ht : Continuous T := tilt_cont (density_cont t) (density_pos t) S
    have ht' (U) : T (U * rotate g i) = T U := tilt_fixed hi (wilson_separate t g hs) U
    have hm (U) : tilt (density t) (rotate g) (insert i S) U * f U =
        evenRatio (density t) (rotate g i) U * (T U * f U) := by
      unfold T tilt
      rw [prod_insert hi, mul_assoc]
    have hfix (U) : T (flipAt g i U) * f (flipAt g i U) = T U * f U := by
      unfold T
      rw [tilt_flip t g hi hs, he i (mem_insert_self _ _)]
    have hsub : Spaced S := fun j hj l hl ↦ hs j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    have hq : Continuous (fun U ↦ f (U * rotate g i)) :=
      hf.comp (continuous_id'.mul continuous_const)
    have hq' (j) (hj : j ∈ S) (U) : f (flipAt g j U * rotate g i) = f (U * rotate g i) := by
      have hd := (hs j (mem_insert_of_mem hj) i (mem_insert_self _ _)
        (ne_of_mem_of_not_mem hj hi)).1
      rw [← flip_other g hd, he j (mem_insert_of_mem hj)]
    simp_rw [hm]
    rw [even_removal t g i (f := fun U ↦ T U * f U) (ht.mul hf) hfix]
    simp_rw [ht', restrict_insert g S hi, ← mul_assoc]
    exact ih hsub hq hq'

theorem mass_one (t : ℝ) (g : X) {S : Finset L} (hs : Spaced S) :
    ∫ U, density t U * tilt (density t) (rotate g) S U ∂Ω = 1 := by
  have h := removal t g hs (f := fun _ ↦ 1) continuous_const (fun _ _ _ ↦ rfl)
  simp only [mul_one, Aperanton.SU2RotationVariance.av_const] at h
  rwa [← expect_density]

theorem sign_comparison {t : ℝ} (ht : 0 ≤ t) (g : X) {S : Finset L} (hs : Spaced S)
    {f : X → ℝ} (hf : Continuous f) (hg : ∀ i ∈ S, ∀ U, f (flipAt g i U) = f U) (c : ℝ) :
    (av t N (fun U ↦ f (U * restrictTo g S)) - av t N f) ^ 2 ≤
      (expense (fun i ↦ price4 t (rotate g i)) S - 1) * av t N (fun U ↦ (f U - c) ^ 2) := by
  have : Measure.IsMulRightInvariant Ω := by unfold linkHaar4D; infer_instance
  rw [← removal t g hs hf hg, expect_density, expect_density,
    expect_density]
  exact product_response (density_cont t) (density_pos t) (density_mass t N)
    (fun i ↦ wilson_bounds ht (rotate g i)) (wilson_separate t g hs) (mass_one t g hs) hf c

end Comparison

section FourthPower

theorem small_loss {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1 / 2) :
    loss k ≤ 4 * k ^ 2 := by
  have ht : k < 1 := by linarith only [hu]
  have hh := Real.exp_bound_div_one_sub_of_interval hk ht
  have ha : Real.exp k - 1 ≤ 2 * k := by
    have hb : 1 / (1 - k) ≤ 2 * k + 1 := by
      apply (div_le_iff₀ (sub_pos.mpr ht)).mpr
      nlinarith only [mul_nonneg hk (sub_nonneg.mpr hu)]
    linarith only [hh, hb]
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hk)) ha 2
  unfold loss
  exact hp.trans_eq (by ring)

theorem expense_le {ι : Type*} {k : ι → ℝ} {S : Finset ι}
    (hk : ∀ i ∈ S, 0 ≤ k i) (hu : ∀ i ∈ S, k i ≤ 1 / 2) :
    expense k S ≤ Real.exp (4 * ∑ i ∈ S, k i ^ 2) := by
  unfold expense
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one (loss_nn _)) ?_
  intro i hi
  linarith only [small_loss (hk i hi) (hu i hi), Real.add_one_le_exp (4 * k i ^ 2)]

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => field N
local notation "L" => Link4D N

def rate (t : ℝ) := 24 * t * frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem rate_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rate t :=
  mul_nonneg (by positivity) (frobNorm_nonneg _)

theorem fourth_power {t : ℝ} (ht : 0 ≤ t) (g : X) {S : Finset L} (hs : Spaced S)
    (hu : ∀ i ∈ S, rate t * turn (g i) ^ 2 ≤ 1 / 2) {f : X → ℝ} (hf : Continuous f)
    (hg : ∀ i ∈ S, ∀ U, f (flipAt g i U) = f U) (c : ℝ) :
    (av t N (fun U ↦ f (U * restrictTo g S)) - av t N f) ^ 2 ≤
      (Real.exp (4 * rate t ^ 2 * ∑ i ∈ S, turn (g i) ^ 4) - 1) *
        av t N (fun U ↦ (f U - c) ^ 2) := by
  have hm := sign_comparison ht g hs hf hg c
  let k := fun i ↦ rate t * turn (g i) ^ 2
  have hn (i) (_ : i ∈ S) : 0 ≤ k i := mul_nonneg (rate_nn ht) (sq_nonneg _)
  have ha := expense_le hn hu
  have he : 4 * ∑ i ∈ S, k i ^ 2 = 4 * rate t ^ 2 * ∑ i ∈ S, turn (g i) ^ 4 := by
    rw [mul_assoc]
    refine congrArg (4 * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold k
    ring
  rw [he] at ha
  have hq : (fun i ↦ price4 t (rotate g i)) = k := funext (single_price t g)
  rw [hq] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ha 1) ?_)
  rw [expect_density]
  exact integral_nonneg fun U ↦ mul_nonneg (density_pos t U).le (sq_nonneg _)

end FourthPower

section Classes

variable {N : Fin 4 → ℕ} (hN : ∀ a, 2 ∣ N a)

def parity (x : Site4D N) : ZMod 2 := ∑ i, ZMod.castHom (hN i) (ZMod 2) (x i)

theorem parity_shift (x : Site4D N) (a : Fin 4) :
    parity hN (shiftSite4D x a) = parity hN x + 1 := by
  have h (i : Fin 4) : ZMod.castHom (hN i) (ZMod 2) (shiftSite4D x a i) =
      ZMod.castHom (hN i) (ZMod 2) (x i) + if i = a then 1 else 0 := by
    by_cases hi : i = a
    · subst i
      simp only [shiftSite4D, Function.update_self, map_add, map_one, ite_true]
    · simp [shiftSite4D, hi]
  simp only [parity, h, Finset.sum_add_distrib]
  simp

theorem parallel_targets {i j : Link4D N} (hd : i.2 = j.2) (hn : i ≠ j) :
    target i ≠ target j := by
  rcases i with ⟨x, a⟩
  rcases j with ⟨y, b⟩
  change a = b at hd
  subst b
  intro he
  apply hn
  suffices x = y by rw [this]
  funext r
  have h := congrFun he r
  by_cases hr : r = a
  · subst r
    simp only [target, shiftSite4D, Function.update_self] at h
    exact add_right_cancel h
  simpa only [target, shiftSite4D, Function.update_of_ne hr] using h

theorem parallel_face {i j : Link4D N} (hd : i.2 = j.2) (hp : parity hN i.1 = parity hN j.1)
    (hn : i ≠ j) (p : Plaquette4D N) (hi : Incident p i) (hj : Incident p j) : False := by
  have he := ne_of_lt p.2.2
  have hi' (x : ZMod 2) : x ≠ x + 1 := by
    intro h
    exact zero_ne_one (α := ZMod 2) (add_left_cancel ((add_zero x).trans h))
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    simp only at hd hp <;> first
    | exact hn rfl
    | exact he hd
    | exact he hd.symm
    | rw [parity_shift] at hp; exact hi' _ hp
    | rw [parity_shift] at hp; exact hi' _ hp.symm

theorem color_spaced {S : Finset (Link4D N)} {a : Fin 4} {b : ZMod 2}
    (hS : ∀ i ∈ S, i.2 = a ∧ parity hN i.1 = b) : Spaced S := by
  intro i hi j hj hij
  have hd := (hS i hi).1.trans (hS j hj).1.symm
  have hp := (hS i hi).2.trans (hS j hj).2.symm
  exact ⟨parallel_targets hd hij, parallel_face hN hd hp hij⟩

end Classes

section Parallel

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => field N
local notation "L" => Link4D N

def fourth (g : X) (S : Finset L) := ∑ i ∈ S, turn (g i) ^ 4

omit [∀ i, NeZero (N i)] in
theorem fourth_nn (g : X) (S : Finset L) : 0 ≤ fourth g S :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem bounded_change {t : ℝ} (ht : 0 ≤ t) (g : X) {S : Finset L} (hs : Spaced S)
    (hu : ∀ i ∈ S, rate t * turn (g i) ^ 2 ≤ 1 / 2) {f : X → ℝ} (hf : Continuous f)
    (hg : ∀ i ∈ S, ∀ U, f (flipAt g i U) = f U)
    {r c : ℝ} (hr : ∀ U, |f U - c| ≤ r) :
    (av t N (fun U ↦ f (U * restrictTo g S)) - av t N f) ^ 2 ≤
      (Real.exp (4 * rate t ^ 2 * fourth g S) - 1) * r ^ 2 := by
  have hp : 0 ≤ Real.exp (4 * rate t ^ 2 * fourth g S) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (fourth_nn g S)))
  refine (fourth_power ht g hs hu hf hg c).trans (mul_le_mul_of_nonneg_left ?_ hp)
  have hf' : Continuous (fun U ↦ (f U - c) ^ 2) := (hf.sub continuous_const).pow 2
  have hm := Aperanton.SU2RotationVariance.av_mono t hf' (continuous_const (y := r ^ 2))
    (fun U ↦ by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr U) 2)
  rwa [Aperanton.SU2RotationVariance.av_const] at hm

omit [∀ i, NeZero (N i)] in
theorem flip_external (g : X) {i : L} {S : Finset L} (h : ∀ j ∈ S, target i ≠ target j)
    (U : X) : flipAt g i (U * restrictTo g S) = flipAt g i U * restrictTo g S := by
  funext e
  simp only [flipAt, gaugeTransform4D, Pi.mul_apply, restrictTo]
  by_cases he : e ∈ S
  · have hv : frame g i (shiftSite4D e.1 e.2) = 1 := ite_eq_right (h e he).symm
    simp [hv, mul_assoc]
  · simp [he]

theorem split_change {t : ℝ} (ht : 0 ≤ t) (g : X) {S T : Finset L}
    (hs : Spaced S) (ht' : Spaced T) (hd : ∀ i ∈ S, ∀ j ∈ T, target i ≠ target j)
    (hu : ∀ i ∈ S ∪ T, rate t * turn (g i) ^ 2 ≤ 1 / 2)
    {f : X → ℝ} (hf : Continuous f) (hg : ∀ γ U, f (gaugeTransform4D γ U) = f U)
    {r c : ℝ} (hr : ∀ U, |f U - c| ≤ r) :
    (av t N (fun U ↦ f (U * restrictTo g (S ∪ T))) - av t N f) ^ 2 ≤
      2 * (Real.exp (4 * rate t ^ 2 * fourth g (S ∪ T)) - 1) * r ^ 2 := by
  have hst : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hd i hi i hj rfl
  have hR : restrictTo g (S ∪ T) = restrictTo g S * restrictTo g T := by
    funext i
    by_cases hi : i ∈ S
    · simp [restrictTo, hi, Finset.disjoint_left.mp hst hi]
    · simp [restrictTo, hi]
  let F := fun U ↦ f (U * restrictTo g T)
  have hc : Continuous F := hf.comp (continuous_id'.mul continuous_const)
  have hv (i) (hi : i ∈ S) (U) : F (flipAt g i U) = F U := by
    unfold F
    rw [← flip_external g (hd i hi)]
    exact hg _ _
  have h1 := bounded_change ht g hs (fun i hi ↦ hu i (mem_union_left T hi)) hc hv
    (fun U ↦ hr (U * restrictTo g T))
  have h2 := bounded_change ht g ht' (fun i hi ↦ hu i (mem_union_right S hi)) hf
    (fun i _ ↦ hg (frame g i)) hr
  have h3 : (av t N (fun U ↦ F (U * restrictTo g S)) - av t N f) ^ 2 ≤
      2 * ((Real.exp (4 * rate t ^ 2 * fourth g S) - 1) +
        (Real.exp (4 * rate t ^ 2 * fourth g T) - 1)) * r ^ 2 := by
    change (av t N F - av t N f) ^ 2 ≤ _ at h2
    linarith only [h1, h2, sq_nonneg
      (av t N (fun U ↦ F (U * restrictTo g S)) + av t N f - 2 * av t N F)]
  simp_rw [hR, ← mul_assoc]
  refine h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _))
  have ha (P : Finset L) : 0 ≤ Real.exp (4 * rate t ^ 2 * fourth g P) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (fourth_nn g P)))
  rw [show fourth g (S ∪ T) = fourth g S + fourth g T from Finset.sum_union hst,
    mul_add, Real.exp_add]
  linarith only [mul_nonneg (ha S) (ha T)]

theorem parallel_change (hN : ∀ a, 2 ∣ N a) {t : ℝ} (ht : 0 ≤ t) (g : X)
    {S : Finset L} {a : Fin 4} (hd : ∀ i ∈ S, i.2 = a)
    (hu : ∀ i ∈ S, rate t * turn (g i) ^ 2 ≤ 1 / 2)
    {f : X → ℝ} (hf : Continuous f) (hg : ∀ γ U, f (gaugeTransform4D γ U) = f U)
    {r c : ℝ} (hr : ∀ U, |f U - c| ≤ r) :
    (av t N (fun U ↦ f (U * restrictTo g S)) - av t N f) ^ 2 ≤
      2 * (Real.exp (4 * rate t ^ 2 * fourth g S) - 1) * r ^ 2 := by
  let A := fun b ↦ S.filter (fun i ↦ parity hN i.1 = b)
  have hs (b) : Spaced (A b) := by
    refine color_spaced hN (a := a) (b := b) fun i hi ↦ ?_
    exact ⟨hd i (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  have he : A 0 ∪ A 1 = S := by
    ext i
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    simp only [A, mem_union, mem_filter, ← and_or_left, hz, and_true]
  have hm (i) (hi : i ∈ A 0) (j) (hj : j ∈ A 1) : target i ≠ target j := by
    obtain ⟨hi', hp⟩ := mem_filter.mp hi
    obtain ⟨hj', hq⟩ := mem_filter.mp hj
    refine parallel_targets ((hd i hi').trans (hd j hj').symm) ?_
    rintro rfl
    exact zero_ne_one (α := ZMod 2) (hp.symm.trans hq)
  have hu' : ∀ i ∈ A 0 ∪ A 1, rate t * turn (g i) ^ 2 ≤ 1 / 2 := by rwa [he]
  simpa only [he] using split_change ht g (hs 0) (hs 1) hm hu' hf hg hr

end Parallel

section Intervals

open Filter Topology
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

def cost (A : ℝ) (j : ℕ) :=
  (4 * rate (3 / 20) ^ 2 * A) * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j)

theorem cost_summable (A : ℝ) : Summable (cost A) :=
  (summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left _

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "X" => field N
local notation "L" => Link4D N

omit [∀ i, NeZero (N i)] in
theorem thin {B : ℕ} {j : ℕ} (hB : 2 ^ j ≤ B) {C : ℝ} (g : X)
    {S : Finset L} (hs : S.card ≤ (2 * B) ^ 3) (hd : ∀ i ∈ S, turn (g i) ≤ C / B) :
    fourth g S ≤ 8 * C ^ 4 * (1 / 2 : ℝ) ^ j := by
  have hp : 0 < B := lt_of_lt_of_le (by positivity) hB
  calc
    fourth g S ≤ ∑ _i ∈ S, (C / B) ^ 4 := Finset.sum_le_sum fun i hi ↦
      pow_le_pow_left₀ (frobNorm_nonneg _) (hd i hi) 4
    _ = (S.card : ℝ) * (C / B) ^ 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (B : ℝ)) ^ 3 * (C / B) ^ 4 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = 8 * C ^ 4 * (1 / B) := by field_simp; ring
    _ ≤ _ := by
      rw [div_pow, one_pow]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (show (2 : ℝ) ^ j ≤ B by exact_mod_cast hB)) (by positivity)

theorem interval_change (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ t ∈ band j,
      ∀ (N : Fin 4 → ℕ) [∀ i, NeZero (N i)], (∀ i, 2 ∣ N i) →
      ∀ (g : field N) (S : Finset (Link4D N)) (a : Fin 4), (∀ i ∈ S, i.2 = a) →
      fourth g S ≤ A * (1 / 2 : ℝ) ^ j →
      ∀ (f : field N → ℝ), Continuous f → (∀ γ U, f (gaugeTransform4D γ U) = f U) →
      ∀ r c : ℝ, (∀ U, |f U - c| ≤ r) →
        (av t N (fun U ↦ f (U * restrictTo g S)) - av t N f) ^ 2 ≤
          4 * cost A j * r ^ 2 := by
  filter_upwards [eventually_ge_atTop 120, (cost_summable A).tendsto_atTop_zero.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with j hj hs
  intro t ht N hN hEven g S a hd h4 f hf hg r c hr
  have hp := (band_bound hj ht).1.le
  have hu : rate t ≤ rate (3 / 20) * j := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right (band_bound hj ht).2
      (frobNorm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ))]
  have hq : 4 * rate t ^ 2 * fourth g S ≤ cost A j := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (rate_nn hp) hu 2) (show (0 : ℝ) ≤ 4 by norm_num)) h4 (fourth_nn _ _) (by positivity)
    exact hh.trans_eq (by unfold cost; ring)
  have hi (i) (hi : i ∈ S) : rate t * turn (g i) ^ 2 ≤ 1 / 2 := by
    have he : turn (g i) ^ 4 ≤ fourth g S :=
      Finset.single_le_sum (f := fun i ↦ turn (g i) ^ 4) (fun _ _ ↦ by positivity) hi
    nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (rate t)), hq, hs,
      sq_nonneg (rate t * turn (g i) ^ 2 - 1 / 2)]
  have hn := mul_nonneg (show 0 ≤ 4 * rate t ^ 2 by positivity) (fourth_nn g S)
  have hz := (Real.exp_le_exp.mpr hq).trans
    (Real.exp_bound_div_one_sub_of_interval (hn.trans hq) (by linarith only [hs]))
  have hv : 1 / (1 - cost A j) ≤ 1 + 2 * cost A j := by
    apply (div_le_iff₀ (by linarith only [hs] : 0 < 1 - cost A j)).mpr
    nlinarith only [mul_nonneg (hn.trans hq) (sub_nonneg.mpr hs.le)]
  refine (parallel_change hEven hp g hd hi hf hg hr).trans (mul_le_mul_of_nonneg_right ?_
    (sq_nonneg _))
  linarith only [hz, hv]

end Intervals

end Aperanton.FourthPowerCostOfIndependentRotationsInTheWilsonLaw4D
