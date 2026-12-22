import Aperanton.SU2StapledNormalizer4D

/-!
# A four-step Wilson kernel in external fields

The three intermediate SU(2) spins have four real coordinates. For
each of the two crossed paths choose a common normal to its three
interpolated vectors. Add a signed multiple of the normal at each
site to restore unit length. Averaging the two signs removes every
term linear in the normal, including all external fields. The three
successive angles between the endpoints are π/4, π/2 and 3π/4.

This gives a comparison of maxima for arbitrary linear fields. With
four external staples per spin, a uniform neighborhood of the maximum
then gives a comparison of the integrated kernels.
-/

noncomputable section

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi)

namespace Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D

local notation "G" => SU2Group
abbrev V := EuclideanSpace ℝ (Fin 4)
local notation "D" => inner ℝ

/-- First column in real coordinates. -/
def spin (g : G) : V :=
  WithLp.toLp 2 ![(g.1.1 0 0).re, (g.1.1 0 0).im, (g.1.1 1 0).re, (g.1.1 1 0).im]

theorem spin_unit (g : G) : ‖spin g‖ = 1 := by
  have h := su2_col0_normSq_sum g
  have hs : ‖spin g‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [spin, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    simp only [Complex.normSq_apply] at h
    linarith
  nlinarith [norm_nonneg (spin g)]

theorem spin_onto (v : V) (hv : ‖v‖ = 1) : ∃ g, spin g = v := by
  let a : ℂ := ⟨v 0, v 1⟩
  let b : ℂ := ⟨v 2, v 3⟩
  have h : Complex.normSq a + Complex.normSq b = 1 := by
    have hs : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hs
    simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs] at hs
    simp only [a, b, Complex.normSq_apply]
    linarith
  refine ⟨su2OfPair a b h, ?_⟩
  ext i
  fin_cases i <;> rfl

theorem spin_cont : Continuous spin := by
  have h : Continuous (fun g : G ↦ ![(g.1.1 0 0).re, (g.1.1 0 0).im,
      (g.1.1 1 0).re, (g.1.1 1 0).im]) := by
    apply continuous_pi
    intro i
    have hm : Continuous (fun g : G ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hj (k : Fin 2) : Continuous (fun g : G ↦ g.1.1 k 0) :=
      (continuous_apply 0).comp ((continuous_apply k).comp hm)
    fin_cases i
    · exact Complex.continuous_re.comp (hj 0)
    · exact Complex.continuous_im.comp (hj 0)
    · exact Complex.continuous_re.comp (hj 1)
    · exact Complex.continuous_im.comp (hj 1)
  exact (PiLp.continuous_toLp 2 _).comp h

theorem spin_pair (g h : G) : chi (g⁻¹ * h) = 2 * D (spin g) (spin h) := by
  have hp : chi (g⁻¹ * h) =
      2 * (star (g.1.1 0 0) * h.1.1 0 0 + star (g.1.1 1 0) * h.1.1 1 0).re := by
    change (Matrix.trace (g⁻¹ * h).1.1).re = _
    rw [su2_trace_re_eq_two_halfTrace]
    change 2 * (su2FundRep.ρ (g⁻¹ * h) 0 0).re = _
    rw [su2FundRep.ρ_mul, ρ_inv_eq_conjTranspose SU2Group su2FundRep g,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    rfl
  rw [hp, EuclideanSpace.inner_eq_star_dotProduct]
  simp [spin, dotProduct, Fin.sum_univ_succ, Complex.mul_re]
  ring

theorem normal (x y z : V) :
    ∃ u : V, ‖u‖ = 1 ∧ D x u = 0 ∧ D y u = 0 ∧ D z u = 0 := by
  let v : Fin 3 → V := ![x,y,z]
  let f : V →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun a i ↦ D (v i) a
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have hk : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [V]
  obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he (i : Fin 3) : D (v i) a = 0 := congrFun (LinearMap.mem_ker.mp ha) i
  have hh (i : Fin 3) : D (v i) (‖a‖⁻¹ • a) = 0 := by rw [real_inner_smul_right, he, mul_zero]
  exact ⟨‖a‖⁻¹ • a, by simp [norm_smul, norm_ne_zero_iff.mpr hn], hh 0, hh 1, hh 2⟩

def mid (x y : V) := (1 / 2 : ℝ) • (x + y)
def arm (x y : V) := (1 / 2 : ℝ) • (x - y)
def blend (c : ℝ) (x y : V) := mid x y + c • arm x y
def lift (c s : ℝ) (x y u : V) := blend c x y + (s * ‖arm x y‖) • u

theorem arm_unit {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖arm x y‖ ≤ 1 := by
  rw [arm, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith only [norm_sub_le x y, hx, hy]

theorem blend_first (x y : V) : blend 1 x y = x := by
  unfold blend mid arm
  module

theorem blend_last (x y : V) : blend (-1) x y = y := by
  unfold blend mid arm
  module

theorem lift_unit {x y u : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1)
    {c s : ℝ} (hc : c ^ 2 + s ^ 2 = 1) (ho : D (blend c x y) u = 0) :
    ‖lift c s x y u‖ = 1 := by
  have hm : D (mid x y) (arm x y) = 0 := by
    simp only [mid, arm, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm y x]
    ring
  have ha : ‖mid x y‖ ^ 2 + ‖arm x y‖ ^ 2 = 1 := by
    simp only [mid, arm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_add_sq_real, norm_sub_sq_real, hx, hy]
    ring
  have hb : ‖blend c x y‖ ^ 2 = ‖mid x y‖ ^ 2 + c ^ 2 * ‖arm x y‖ ^ 2 := by
    rw [blend, norm_add_sq_real, real_inner_smul_right, hm, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hh : ‖lift c s x y u‖ ^ 2 = 1 := by
    rw [lift, norm_add_sq_real, real_inner_smul_right, ho, hb, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, hu]
    linarith only [ha, congrArg (fun p ↦ p * ‖arm x y‖ ^ 2) hc]
  nlinarith [norm_nonneg (lift c s x y u)]

theorem endpoints (x y u : V) :
    lift 1 0 x y u = x ∧ lift (-1) 0 x y u = y := by
  simp [lift, blend_first, blend_last]

/-- Averaging the two possible normals preserves every linear term. -/
theorem linear (h x y u v : V) (c s : ℝ) :
    D h (lift c s x y u) + D h (lift c s x y (-u)) +
      D h (lift (-c) s x y v) + D h (lift (-c) s x y (-v)) =
        2 * (D h x + D h y) := by
  simp only [lift, blend, mid, inner_add_right, real_inner_smul_right, inner_neg_right]
  ring

theorem two_lifts (x y a b : V) {u : V} (hu : ‖u‖ = 1) (c s d r : ℝ) :
    D (lift c s x y u) (lift d r a b u) +
      D (lift c s x y (-u)) (lift d r a b (-u)) =
      2 * (D (blend c x y) (blend d a b) + s * r * (‖arm x y‖ * ‖arm a b‖)) := by
  simp only [lift, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem two_blends (x y a b : V) (c d : ℝ) :
    D (blend c x y) (blend d a b) + D (blend (-c) x y) (blend (-d) a b) =
      2 * (D (mid x y) (mid a b) + c * d * D (arm x y) (arm a b)) := by
  simp only [blend, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

theorem edge_lower {x y a b u v : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {c s d r : ℝ} (hcd : c * d ≤ 1) (h : 7 / 10 ≤ c * d + s * r) :
    2 * (D x a + D y b) - 6 / 5 ≤
      D (lift c s x y u) (lift d r a b u) +
      D (lift c s x y (-u)) (lift d r a b (-u)) +
      D (lift (-c) s x y v) (lift (-d) r a b v) +
      D (lift (-c) s x y (-v)) (lift (-d) r a b (-v)) := by
  have he : D x a + D y b = 2 * (D (mid x y) (mid a b) + D (arm x y) (arm a b)) := by
    simp only [mid, arm, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have he₁ : D (arm x y) (arm a b) ≤ ‖arm x y‖ * ‖arm a b‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have he₂ : ‖arm x y‖ * ‖arm a b‖ ≤ 1 := by
    simpa using mul_le_mul (arm_unit hx hy) (arm_unit ha hb) (norm_nonneg _) zero_le_one
  have he₃ : 0 ≤ ‖arm x y‖ * ‖arm a b‖ := by positivity
  rw [he, add_assoc (_ + _), two_lifts _ _ _ _ hu, two_lifts _ _ _ _ hv]
  linarith only [two_blends x y a b c d, he₂,
    mul_le_mul_of_nonneg_right h he₃, mul_le_mul_of_nonneg_left he₁ (sub_nonneg.mpr hcd)]

def angle : ℝ := Real.sqrt (1 / 2)

theorem angle_sq : angle ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

theorem angle_bound : 7 / 10 ≤ angle ∧ angle ≤ 1 := by
  have ha : 0 ≤ angle := Real.sqrt_nonneg _
  constructor <;> nlinarith only [ha, angle_sq]

abbrev Triple := Fin 3 → G
abbrev Field := Fin 3 → V

def read (p : Triple) : Field := fun i ↦ spin (p i)

def path (h : Field) (x z : V) (p : Field) :=
  D x (p 0) + D (p 0) (p 1) + D (p 1) (p 2) + D (p 2) z +
    D (h 0) (p 0) + D (h 1) (p 1) + D (h 2) (p 2)

def arc (c : ℝ) (p q : Field) (u : V) : Field :=
  ![lift c angle (p 0) (q 0) u, lift 0 1 (p 1) (q 1) u, lift (-c) angle (p 2) (q 2) u]

theorem normal_pair (p q : Triple) {c : ℝ} (hc : c ^ 2 = 1 / 2) :
    ∃ (u : V) (a b : Triple), ‖u‖ = 1 ∧ read a = arc c (read p) (read q) u ∧
      read b = arc c (read p) (read q) (-u) := by
  obtain ⟨u,hu,h₀,h₁,h₂⟩ := normal (blend c (spin (p 0)) (spin (q 0)))
    (blend 0 (spin (p 1)) (spin (q 1))) (blend (-c) (spin (p 2)) (spin (q 2)))
  have he (v : V) (hv : ‖v‖ = 1)
      (ha : D (blend c (spin (p 0)) (spin (q 0))) v = 0)
      (hb : D (blend 0 (spin (p 1)) (spin (q 1))) v = 0)
      (hd : D (blend (-c) (spin (p 2)) (spin (q 2))) v = 0) :
      ∃ a, read a = arc c (read p) (read q) v := by
    have h (i : Fin 3) : ‖arc c (read p) (read q) v i‖ = 1 := by
      fin_cases i
      · exact lift_unit (spin_unit _) (spin_unit _) hv
          (show c ^ 2 + angle ^ 2 = 1 by rw [hc, angle_sq]; norm_num) ha
      · exact lift_unit (spin_unit _) (spin_unit _) hv
          (show (0 : ℝ) ^ 2 + 1 ^ 2 = 1 by norm_num) hb
      · exact lift_unit (spin_unit _) (spin_unit _) hv
          (show (-c) ^ 2 + angle ^ 2 = 1 by rw [neg_sq, hc, angle_sq]; norm_num) hd
    choose a ha' using fun i ↦ spin_onto _ (h i)
    exact ⟨a, funext ha'⟩
  obtain ⟨a,ha⟩ := he u hu h₀ h₁ h₂
  obtain ⟨b,hb⟩ := he (-u) (by rw [norm_neg, hu]) (by rw [inner_neg_right, h₀, neg_zero])
    (by rw [inner_neg_right, h₁, neg_zero]) (by rw [inner_neg_right, h₂, neg_zero])
  exact ⟨u,a,b,hu,ha,hb⟩

set_option maxHeartbeats 800000 in
-- Combine the four edge estimates and the three vector identities in a single inequality.
theorem path_exchange (h : Field) (x y z w : G) (p q : Triple) :
    ∃ a b c d : Triple,
    2 * (path h (spin x) (spin z) (read p) + path h (spin y) (spin w) (read q)) - 24 / 5 ≤
      path h (spin x) (spin w) (read a) + path h (spin x) (spin w) (read b) +
      path h (spin y) (spin z) (read c) + path h (spin y) (spin z) (read d) := by
  obtain ⟨u,a,b,hu,ha,hb⟩ := normal_pair p q angle_sq
  obtain ⟨v,c,d,hv,hc,hd⟩ := normal_pair p q (c := -angle) (by rw [neg_sq, angle_sq])
  refine ⟨a,b,c,d,?_⟩
  rw [ha,hb,hc,hd]
  have H (x y a b : G) (c s d r : ℝ) := edge_lower (spin_unit x) (spin_unit y)
    (spin_unit a) (spin_unit b) hu hv (c := c) (s := s) (d := d) (r := r)
  have e₀ := H x y (p 0) (q 0) (c := 1) (s := 0) (d := angle) (r := angle)
    (by simpa using angle_bound.2) (by simpa using angle_bound.1)
  have e₁ := H (p 0) (q 0) (p 1) (q 1) (c := angle) (s := angle) (d := 0) (r := 1)
    (by norm_num) (by simpa using angle_bound.1)
  have e₂ := H (p 1) (q 1) (p 2) (q 2) (c := 0) (s := 1) (d := -angle) (r := angle)
    (by norm_num) (by simpa using angle_bound.1)
  have e₃ := H (p 2) (q 2) z w (c := -angle) (s := angle) (d := -1) (r := 0)
    (by simpa using angle_bound.2) (by simpa using angle_bound.1)
  have l₀ := linear (h 0) (spin (p 0)) (spin (q 0)) u v angle angle
  have l₁ := linear (h 1) (spin (p 1)) (spin (q 1)) u v 0 1
  have l₂ := linear (h 2) (spin (p 2)) (spin (q 2)) u v (-angle) angle
  have hf (x y u : V) : lift 1 0 x y u = x := (endpoints x y u).1
  have hl (x y u : V) : lift (-1) 0 x y u = y := (endpoints x y u).2
  simp only [hf, hl, neg_neg, neg_zero] at e₀ e₁ e₂ e₃ l₀ l₁ l₂
  have a₀ (r : ℝ) (t : V) :
      arc r (read p) (read q) t 0 = lift r angle (spin (p 0)) (spin (q 0)) t := rfl
  have a₁ (r : ℝ) (t : V) :
      arc r (read p) (read q) t 1 = lift 0 1 (spin (p 1)) (spin (q 1)) t := rfl
  have a₂ (r : ℝ) (t : V) :
      arc r (read p) (read q) t 2 = lift (-r) angle (spin (p 2)) (spin (q 2)) t := rfl
  simp only [path, a₀, a₁, a₂, neg_neg]
  simp only [read]
  linarith only [e₀, e₁, e₂, e₃, l₀, l₁, l₂]

/-- Each spin has an external linear field in real quaternion coordinates. -/
def value (h : Field) (x z : G) (p : Triple) :=
  2 * path h (spin x) (spin z) (read p)

theorem value_cont (h : Field) (x z : G) : Continuous (value h x z) := by
  have hc (i : Fin 3) : Continuous (fun p : Triple ↦ read p i) :=
    spin_cont.comp (continuous_apply _)
  unfold value path
  apply continuous_const.mul
  fun_prop

theorem value_exchange (h : Field) (x y z w : G) (p q : Triple) :
    ∃ a c : Triple, value h x z p + value h y w q ≤ value h x w a + value h y z c + 24 / 5 := by
  obtain ⟨a,b,c,d,hh⟩ := path_exchange h x y z w p q
  obtain ⟨a',ha⟩ : ∃ a', value h x w a + value h x w b ≤ 2 * value h x w a' := by
    rcases le_total (value h x w a) (value h x w b) with hab|hab
    · exact ⟨b, by linarith⟩
    · exact ⟨a, by linarith⟩
  obtain ⟨c',hc⟩ : ∃ c', value h y z c + value h y z d ≤ 2 * value h y z c' := by
    rcases le_total (value h y z c) (value h y z d) with hcd|hcd
    · exact ⟨d, by linarith⟩
    · exact ⟨c, by linarith⟩
  refine ⟨a',c',?_⟩
  unfold value at *
  linarith only [hh, ha, hc]

theorem spin_shift (x g : G) : ‖spin (x * g) - spin x‖ = ‖spin g - spin 1‖ := by
  have he : D (spin x) (spin (x * g)) = D (spin 1) (spin g) := by
    have h := spin_pair x (x * g)
    rw [inv_mul_cancel_left] at h
    have h' := spin_pair 1 g
    rw [inv_one, one_mul] at h'
    linarith only [h,h']
  rw [norm_sub_rev, norm_sub_rev (spin g)]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real, he]
  simp only [spin_unit]

theorem close_edge (x y g k : G) (hg : ‖spin g - spin 1‖ ≤ 1 / 400)
    (hk : ‖spin k - spin 1‖ ≤ 1 / 400) :
    D (spin x) (spin y) ≤ D (spin (x * g)) (spin (y * k)) + 1 / 200 := by
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm (spin x - spin (x * g)) (spin y))
  have h₂ := (le_abs_self _).trans
    (abs_real_inner_le_norm (spin (x * g)) (spin y - spin (y * k)))
  rw [inner_sub_left, norm_sub_rev, spin_shift, spin_unit, mul_one] at h₁
  rw [inner_sub_right, norm_sub_rev, spin_shift, spin_unit, one_mul] at h₂
  linarith only [h₁, h₂, hg, hk]

theorem close_field (h : V) (hh : ‖h‖ ≤ 4) (x g : G)
    (hg : ‖spin g - spin 1‖ ≤ 1 / 400) :
    D h (spin x) ≤ D h (spin (x * g)) + 1 / 100 := by
  have he := (le_abs_self _).trans (abs_real_inner_le_norm h (spin x - spin (x * g)))
  rw [inner_sub_right, norm_sub_rev, spin_shift] at he
  linarith only [he, mul_le_mul hh hg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]

theorem close_value (h : Field) (hh : ∀ i, ‖h i‖ ≤ 4) (x z : G) (p q : Triple)
    (hq : ∀ i, ‖spin (q i) - spin 1‖ ≤ 1 / 400) :
    value h x z p ≤ value h x z (p * q) + 1 / 10 := by
  have ho : ‖spin 1 - spin 1‖ ≤ 1 / 400 := by norm_num
  have e₀ := close_edge x (p 0) 1 (q 0) ho (hq 0)
  have e₃ := close_edge (p 2) z (q 2) 1 (hq 2) ho
  rw [mul_one] at e₀ e₃
  have H (i) := close_field (h i) (hh i) (p i) (q i) (hq i)
  simp only [value, path, read, Pi.mul_apply]
  linarith only [e₀, e₃, close_edge (p 0) (p 1) _ _ (hq 0) (hq 1),
    close_edge (p 1) (p 2) _ _ (hq 1) (hq 2), H 0, H 1, H 2]

local notation "μ" => (Measure.pi fun _ : Fin 3 ↦ probHaar G)

private lemma cInt {f : Triple → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def bump (q : Triple) := max 0 (1 - 400 * ∑ i, ‖spin (q i) - spin 1‖)
def mass := ∫ q, bump q ∂μ

theorem bump_cont : Continuous bump := by
  have h (i : Fin 3) : Continuous (fun q : Triple ↦ ‖spin (q i) - spin 1‖) :=
    ((spin_cont.comp (continuous_apply i)).sub continuous_const).norm
  exact continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ h i)))

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero bump_cont (cInt bump_cont)
    (fun _ ↦ le_max_left _ _) (show bump 1 ≠ 0 by simp [bump])

theorem bump_cost {q : Triple} (hq : 0 < bump q) :
    bump q ≤ 1 ∧ ∀ i, ‖spin (q i) - spin 1‖ ≤ 1 / 400 := by
  have hh := (lt_max_iff.mp hq).resolve_left (lt_irrefl _)
  refine ⟨max_le zero_le_one (sub_le_self _ (by positivity)), ?_⟩
  intro i
  have h := Finset.single_le_sum (f := fun j ↦ ‖spin (q j) - spin 1‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  linarith only [hh, h]

def kernel (t : ℝ) (h : Field) (x z : G) :=
  ∫ p, Real.exp (t * value h x z p) ∂μ

theorem kernel_pos (t : ℝ) (h : Field) (x z : G) : 0 < kernel t h x z := by
  have he : Continuous (fun p ↦ Real.exp (t * value h x z p)) :=
    (continuous_const.mul (value_cont h x z)).rexp
  exact integral_pos_of_integrable_nonneg_nonzero he (cInt he)
    (fun _ ↦ (Real.exp_pos _).le) (show Real.exp (t * value h x z 1) ≠ 0 from (Real.exp_pos _).ne')

theorem kernel_upper (t : ℝ) (h : Field) (x z : G) :
    ∃ p, kernel t h x z ≤ Real.exp (t * value h x z p) := by
  have he : Continuous (fun p ↦ Real.exp (t * value h x z p)) :=
    (continuous_const.mul (value_cont h x z)).rexp
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty he.continuousOn
  refine ⟨p, ?_⟩
  have hc : Continuous (fun _ : Triple ↦ Real.exp (t * value h x z p)) := continuous_const
  have hi := integral_mono (cInt he) (cInt hc)
    (fun q ↦ hp (Set.mem_univ q))
  simpa only [kernel, integral_const, probReal_univ, one_smul] using hi

theorem kernel_lower {t : ℝ} (ht : 0 ≤ t) (h : Field) (hh : ∀ i, ‖h i‖ ≤ 4)
    (x z : G) (p : Triple) :
    mass * Real.exp (t * value h x z p) ≤ Real.exp (t / 10) * kernel t h x z := by
  let f (q : Triple) := Real.exp (t * value h x z q)
  have hf : Continuous f := (continuous_const.mul (value_cont h x z)).rexp
  have hg : Continuous (fun q ↦ f (p * q)) := hf.comp (continuous_const.mul continuous_id)
  have he : (∫ q, f (p * q) ∂μ) = kernel t h x z := integral_mul_left_eq_self f p
  rw [← he, mass, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono (cInt (bump_cont.mul continuous_const)) (cInt (continuous_const.mul hg))
    fun q ↦ ?_
  dsimp only [f]
  rcases le_or_gt (bump q) 0 with hq|hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hq (Real.exp_pos _).le).trans (by positivity)
  obtain ⟨hb,hq'⟩ := bump_cost hq
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hb).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (close_value h hh x z p q hq') ht]

theorem cross_ratio {t : ℝ} (ht : 0 ≤ t) (h : Field) (hh : ∀ i, ‖h i‖ ≤ 4)
    (x y z w : G) :
    mass ^ 2 * (kernel t h x z * kernel t h y w) ≤
      Real.exp (5 * t) * (kernel t h x w * kernel t h y z) := by
  obtain ⟨p,hp⟩ := kernel_upper t h x z
  obtain ⟨q,hq⟩ := kernel_upper t h y w
  obtain ⟨a,c,he⟩ := value_exchange h x y z w p q
  have ha := kernel_lower ht h hh x w a
  have hc := kernel_lower ht h hh y z c
  have hm := mass_pos
  have hu : Real.exp (t * value h x z p) * Real.exp (t * value h y w q) ≤
      Real.exp (24 / 5 * t) * (Real.exp (t * value h x w a) * Real.exp (t * value h y z c)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left he ht]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul hp hq (kernel_pos _ _ _ _).le
    (Real.exp_pos _).le).trans hu) (sq_nonneg mass)).trans ?_
  rw [mul_left_comm, sq, mul_mul_mul_comm mass mass]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ha hc (by positivity)
    (mul_pos (Real.exp_pos _) (kernel_pos _ _ _ _)).le) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_mul_mul_comm (Real.exp (t / 10)), ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show 24 / 5 * t + (t / 10 + t / 10) = 5 * t by ring]

abbrev Frame := G × G
abbrev Gauge := Fin 4 → Frame
abbrev Staples := Fin 3 → Fin 4 → G

def act (a : Frame) (x : G) := a.1 * x * a.2⁻¹

theorem act_mul (a b : Frame) (x : G) : act (a * b) x = act a (act b x) := by
  simp only [act, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, mul_assoc]

theorem pair_value (x y : G) : 2 * D (spin x) (spin y) = chi (x * y⁻¹) := by
  rw [← spin_pair]
  have h := charPlaq_conj G su2FundRep x (x⁻¹ * y)
  rw [mul_inv_cancel_left] at h
  unfold chi
  rw [← h, ← charPlaq_inv G su2FundRep (y * x⁻¹), mul_inv_rev, inv_inv]

theorem act_value (a : Frame) (x y : G) :
    2 * D (spin (act a x)) (spin (act a y)) = chi (x * y⁻¹) := by
  rw [pair_value, show act a x * (act a y)⁻¹ = a.1 * (x * y⁻¹) * a.1⁻¹ by unfold act; group]
  exact charPlaq_conj G su2FundRep _ _

theorem transport (a b : Frame) (x y : G) :
    2 * D (spin (act (a * b) x)) (spin (act a y)) = chi (act b x * y⁻¹) := by
  rw [act_mul, act_value]

def frames (d : Gauge) : Fin 3 → Frame :=
  ![d 3 * d 2 * d 1, d 3 * d 2, d 3]

def align (d : Gauge) (p : Triple) : Triple := fun i ↦ act (frames d i) (p i)
def start (d : Gauge) (x : G) := act (d 3 * d 2 * d 1 * d 0) x
def external (d : Gauge) (s : Staples) : Field :=
  fun i ↦ ∑ k, spin (act (frames d i) (s i k))

theorem external_bound (d : Gauge) (s : Staples) (i) : ‖external d s i‖ ≤ 4 := by
  unfold external
  refine (norm_sum_le _ _).trans ?_
  simp [spin_unit]

def side (s : Staples) (p : Triple) (i : Fin 3) :=
  ∑ k, chi (s i k * (p i)⁻¹)

def line (d : Gauge) (s : Staples) (x z : G) (p : Triple) :=
  chi (act (d 0) x * (p 0)⁻¹) + chi (act (d 1) (p 0) * (p 1)⁻¹) +
    chi (act (d 2) (p 1) * (p 2)⁻¹) + chi (act (d 3) (p 2) * z⁻¹) +
    side s p 0 + side s p 1 + side s p 2

theorem external_side (d : Gauge) (s : Staples) (p : Triple) (i : Fin 3) :
    2 * D (external d s i) (read (align d p) i) = side s p i := by
  simp only [external, read, align, sum_inner, Finset.mul_sum, act_value, side]

theorem line_value (d : Gauge) (s : Staples) (x z : G) (p : Triple) :
    value (external d s) (start d x) z (align d p) = line d s x z p := by
  unfold value path line
  simp only [mul_add, external_side]
  have h₀ : 2 * D (spin (start d x)) (read (align d p) 0) = chi (act (d 0) x * (p 0)⁻¹) :=
    transport (d 3 * d 2 * d 1) (d 0) x (p 0)
  have h₁ : 2 * D (read (align d p) 0) (read (align d p) 1) =
      chi (act (d 1) (p 0) * (p 1)⁻¹) := transport (d 3 * d 2) (d 1) (p 0) (p 1)
  have h₂ : 2 * D (read (align d p) 1) (read (align d p) 2) =
      chi (act (d 2) (p 1) * (p 2)⁻¹) := transport (d 3) (d 2) (p 1) (p 2)
  have h₃ : 2 * D (read (align d p) 2) (spin z) = chi (act (d 3) (p 2) * z⁻¹) :=
    pair_value (act (d 3) (p 2)) z
  rw [h₀, h₁, h₂, h₃]

def lineKernel (t : ℝ) (d : Gauge) (s : Staples) (x z : G) :=
  ∫ p, Real.exp (t * line d s x z p) ∂μ

theorem haar_align (d : Gauge) (f : Triple → ℝ) :
    (∫ p, f (align d p) ∂μ) = ∫ p, f p ∂μ := by
  let l : Triple := fun i ↦ (frames d i).1
  let r : Triple := fun i ↦ (frames d i).2⁻¹
  change (∫ p, f (l * p * r) ∂μ) = _
  exact (integral_mul_left_eq_self (fun p ↦ f (p * r)) l).trans
    (integral_mul_right_eq_self f r)

theorem line_kernel (t : ℝ) (d : Gauge) (s : Staples) (x z : G) :
    lineKernel t d s x z = kernel t (external d s) (start d x) z := by
  unfold lineKernel kernel
  rw [← haar_align d (fun p ↦ Real.exp (t * value (external d s) (start d x) z p))]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [line_value])

/-- Uniform over all four temporal transports, all twelve exterior staples
and all endpoints. The constant mass is independent of the coupling. -/
theorem wilson_cross_ratio {t : ℝ} (ht : 0 ≤ t) (d : Gauge) (s : Staples) (x y z w : G) :
    mass ^ 2 * (lineKernel t d s x z * lineKernel t d s y w) ≤
      Real.exp (5 * t) * (lineKernel t d s x w * lineKernel t d s y z) := by
  simp only [line_kernel]
  exact cross_ratio ht _ (external_bound d s) _ _ _ _

theorem line_pos (t : ℝ) (d : Gauge) (s : Staples) (x z : G) : 0 < lineKernel t d s x z :=
  (kernel_pos t _ _ _).trans_eq (line_kernel t d s x z).symm

theorem line_cont (t : ℝ) (d : Gauge) (s : Staples) :
    Continuous (Function.uncurry (lineKernel t d s)) := by
  apply continuous_integral_compact μ
    (fun y : G × G ↦ fun p ↦ Real.exp (t * line d s y.1 y.2 p))
  have h : Continuous chi := continuous_charPlaq G su2FundRep
  have he (i : Fin 3) : Continuous (fun p : Triple ↦ side s p i) :=
    continuous_finsetSum _ fun k _ ↦
      h.comp (continuous_const.mul ((continuous_apply i).inv))
  have hd (i : Fin 4) : Continuous (act (d i)) :=
    (continuous_const.mul continuous_id).mul continuous_const
  unfold line
  fun_prop

theorem mass_le : mass ≤ 1 := by
  have h : ∀ q, bump q ≤ 1 := fun _ ↦ max_le zero_le_one (sub_le_self _ (by positivity))
  have hh := integral_mono (cInt bump_cont) (cInt (continuous_const (y := (1 : ℝ)))) h
  simpa only [mass, integral_const, probReal_univ, one_smul] using hh

end Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
