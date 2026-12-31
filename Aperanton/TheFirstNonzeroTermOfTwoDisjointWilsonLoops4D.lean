import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The first nonzero term of two disjoint Wilson loops

The even and odd parts of each exponential give a finite sum over sets
of odd faces, exact at every coupling. On a compact configuration space
the remaining integrals are continuous, including at zero.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset Filter Topology

namespace Aperanton.WilsonLoopLeadingTerm4D

def expRate (x : ℝ) : ℝ := if x = 0 then 1 else (Real.exp x - 1) / x

theorem continuous_expRate : Continuous expRate := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  by_cases ha : a = 0
  · subst a
    refine Metric.continuousAt_iff.mpr fun eps he => ⟨min 1 eps, lt_min zero_lt_one he, ?_⟩
    intro x hx
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, show expRate 0 = 1 by simp [expRate]]
    by_cases hz : x = 0
    · simpa [hz, expRate]
    have h := Real.abs_exp_sub_one_sub_id_le (lt_min_iff.mp hx).1.le
    rw [expRate, ite_eq_right hz, div_sub_one hz, abs_div]
    exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr hz)).mpr
      (by rw [← sq, sq_abs] ; exact h)) (lt_min_iff.mp hx).2
  · have h : ContinuousAt (fun x => (Real.exp x - 1) / x) a :=
      (Real.continuous_exp.continuousAt.sub continuousAt_const).div continuousAt_id ha
    exact h.congr ((eventually_ne_nhds ha).mono fun x hx => (ite_eq_right hx).symm)

def evenPart (b x : ℝ) : ℝ := (Real.exp (b * x) + Real.exp (-(b * x))) / 2

def oddRate (b x : ℝ) : ℝ := x * ((expRate (b * x) + expRate (-(b * x))) / 2)

theorem exp_split (b x : ℝ) : Real.exp (b * x) = b * oddRate b x + evenPart b x := by
  have h (t : ℝ) : t * expRate t = Real.exp t - 1 := by
    by_cases ht : t = 0
    · simp [ht]
    simp [expRate, ht, mul_div_cancel₀]
  unfold oddRate evenPart
  linear_combination -(h (b * x)) / 2 + (h (-(b * x))) / 2

variable {Face Space Edge : Type*} [Fintype Face] [DecidableEq Face]

def sector (face : Face → Space → ℝ) (obs : Space → ℝ) (s : Finset Face)
    (b : ℝ) (u : Space) : ℝ :=
  obs u * ((∏ f ∈ s, oddRate b (face f u)) * ∏ f ∈ sᶜ, evenPart b (face f u))

theorem exp_sectors (face : Face → Space → ℝ) (obs : Space → ℝ) (b : ℝ) (u : Space) :
    obs u * Real.exp (b * ∑ f, face f u) =
      ∑ s : Finset Face, b ^ s.card * sector face obs s b u := by
  rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [exp_split]
  rw [Fintype.prod_add, Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const]
  unfold sector
  ring

variable [TopologicalSpace Space] [CompactSpace Space] [MeasurableSpace Space]
  [OpensMeasurableSpace Space] {law : Measure Space} [IsProbabilityMeasure law]
  {face : Face → Space → ℝ} {obs : Space → ℝ}

omit [CompactSpace Space] [MeasurableSpace Space] [OpensMeasurableSpace Space] in
theorem continuous_sector (hf : ∀ f, Continuous (face f)) (ho : Continuous obs)
    (s : Finset Face) : Continuous (Function.uncurry (sector face obs s)) := by
  unfold Function.uncurry sector oddRate evenPart
  apply (ho.comp continuous_snd).mul
  apply Continuous.mul
  · refine continuous_finsetProd _ fun f _ => ?_
    have h := continuous_fst.mul ((hf f).comp (continuous_snd (X := ℝ)))
    exact ((hf f).comp continuous_snd).mul
      (((continuous_expRate.comp h).add (continuous_expRate.comp h.neg)).div_const _)
  · refine continuous_finsetProd _ fun f _ => ?_
    have h := continuous_fst.mul ((hf f).comp (continuous_snd (X := ℝ)))
    exact ((Real.continuous_exp.comp h).add (Real.continuous_exp.comp h.neg)).div_const _

def moment (law : Measure Space) (face : Face → Space → ℝ) (obs : Space → ℝ) (b : ℝ) :=
  ∫ u, obs u * Real.exp (b * ∑ f, face f u) ∂law

theorem moment_expansion (law : Measure Space) [IsProbabilityMeasure law]
    (hf : ∀ f, Continuous (face f)) (ho : Continuous obs) (b : ℝ) :
    moment law face obs b =
      ∑ s : Finset Face, b ^ s.card * ∫ u, sector face obs s b u ∂law := by
  unfold moment
  simp_rw [exp_sectors]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  · intro s _
    have h : Continuous (sector face obs s b) :=
      (continuous_sector hf ho s).comp (continuous_const.prodMk continuous_id)
    exact (continuous_const.mul h).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- A symmetry of the reference probability with the indicated signs on the faces. -/
structure Flips (law : Measure Space) (face : Face → Space → ℝ)
    (signs : Edge → Face → ℝ) where
  act : Edge → Space → Space
  preserve : ∀ e, MeasurePreserving (act e) law law
  sign : ∀ e f, signs e f = 1 ∨ signs e f = -1
  change : ∀ e f u, face f (act e u) = signs e f * face f u

variable {signs : Edge → Face → ℝ} (flips : Flips law face signs)

def Matches (signs : Edge → Face → ℝ) (target : Edge → ℝ) (s : Finset Face) :=
  ∀ e, target e * ∏ f ∈ s, signs e f = 1

def Transforms (flips : Flips law face signs) (obs : Space → ℝ) (target : Edge → ℝ) :=
  ∀ e u, obs (flips.act e u) = target e * obs u

omit [CompactSpace Space] [IsProbabilityMeasure law] in
theorem vanishes_of_mismatch (hf : ∀ f, Continuous (face f)) (ho : Continuous obs)
    {target : Edge → ℝ} (ht : Transforms flips obs target) {s : Finset Face}
    (hn : ¬ Matches signs target s) (b : ℝ) :
    (∫ u, sector face obs s b u ∂law) = 0 := by
  obtain ⟨e, he⟩ := not_forall.mp hn
  have heven (f : Face) (u : Space) :
      evenPart b (face f (flips.act e u)) = evenPart b (face f u) := by
    rw [flips.change]
    rcases flips.sign e f with h | h <;> simp [h, evenPart, add_comm]
  have hodd (f : Face) (u : Space) :
      oddRate b (face f (flips.act e u)) = signs e f * oddRate b (face f u) := by
    rw [flips.change]
    rcases flips.sign e f with h | h <;> simp [h, oddRate, add_comm]
  have hsec (u : Space) : sector face obs s b (flips.act e u) =
      (target e * ∏ f ∈ s, signs e f) * sector face obs s b u := by
    unfold sector
    simp_rw [ht e, hodd, heven, prod_mul_distrib]
    ring
  have h : Continuous (sector face obs s b) :=
    (continuous_sector hf ho s).comp (continuous_const.prodMk continuous_id)
  have hi := integral_map (μ := law) (flips.preserve e).measurable.aemeasurable
    h.aestronglyMeasurable
  rw [(flips.preserve e).map_eq] at hi
  simp_rw [hsec, integral_const_mul] at hi
  exact (mul_eq_zero.mp (show (target e * ∏ f ∈ s, signs e f - 1) *
      (∫ u, sector face obs s b u ∂law) = 0 by rw [sub_mul, one_mul, ← hi, sub_self])).resolve_left
    (sub_ne_zero.mpr he)

def rawWeight (law : Measure Space) (face : Face → Space → ℝ) (obs : Space → ℝ)
    (s : Finset Face) := ∫ u, obs u * ∏ f ∈ s, face f u ∂law

omit [DecidableEq Face] in
theorem factor_moment (hf : ∀ f, Continuous (face f)) (ho : Continuous obs)
    {target : Edge → ℝ} (ht : Transforms flips obs target) {n : ℕ}
    (lower : ∀ s, Matches signs target s → n ≤ s.card) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ b, moment law face obs b = b ^ n * g b) ∧
      ∀ best : Finset (Finset Face),
        (∀ s, s ∈ best ↔ Matches signs target s ∧ s.card = n) →
        g 0 = ∑ s ∈ best, rawWeight law face obs s := by
  classical
  let good := univ.filter (Matches signs target)
  let k (s : Finset Face) (b : ℝ) := ∫ u, sector face obs s b u ∂law
  have hk (s : Finset Face) : Continuous (k s) := by
    simpa [k] using continuous_parametric_integral_of_continuous
      (μ := law) (continuous_sector hf ho s) isCompact_univ
  refine ⟨fun b => ∑ s ∈ good, b ^ (s.card - n) * k s b, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun s _ => (continuous_id.pow _).mul (hk s)
  · intro b
    rw [moment_expansion law hf ho, Finset.mul_sum]
    unfold good
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hm : Matches signs target s
    · rw [ite_eq_left hm, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (lower s hm)]
    · rw [ite_eq_right hm, vanishes_of_mismatch flips hf ho ht hm b, mul_zero]
  · intro best hb
    have eq : best = good.filter (fun s => s.card = n) := by
      ext s
      simp [hb, good]
    rw [eq, sum_filter]
    refine sum_congr rfl fun s hs => ?_
    have h := lower s (mem_filter.mp hs).2
    rcases h.eq_or_lt with h | h
    · rw [ite_eq_left h.symm, h, Nat.sub_self, pow_zero, one_mul]
      have he (x : ℝ) : evenPart 0 x = 1 := by norm_num [evenPart]
      have hd (x : ℝ) : oddRate 0 x = x := by norm_num [oddRate, expRate]
      simp [k, rawWeight, sector, he, hd]
    · rw [ite_eq_right h.ne', zero_pow (Nat.sub_ne_zero_of_lt h), zero_mul]

def covariance (law : Measure Space) (face : Face → Space → ℝ) (x y : Space → ℝ)
    (coupling : ℝ) : ℝ :=
  let b := coupling / 2
  let z := moment law face (fun _ => 1) b
  moment law face (fun u => x u * y u) b / z -
    moment law face x b / z * (moment law face y b / z)

omit [DecidableEq Face] in
theorem continuous_partition (law : Measure Space) [IsProbabilityMeasure law]
    (hf : ∀ f, Continuous (face f)) : Continuous (moment law face (fun _ => 1)) := by
  have h : Continuous (Function.uncurry fun b : ℝ => fun u : Space =>
      (1 : ℝ) * Real.exp (b * ∑ f, face f u)) := by
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_fst.mul
      ((continuous_finsetSum _ fun f _ => hf f).comp continuous_snd)))
  have hh := continuous_parametric_integral_of_continuous
    (μ := law) h isCompact_univ
  rw [show (fun x => ∫ y in Set.univ, (1 : ℝ) * Real.exp (x * ∑ f, face f y) ∂law) =
    moment law face (fun _ => 1) by funext x; rw [setIntegral_univ]; rfl] at hh
  exact hh

theorem order_fifteen {x y : Space → ℝ} (hf : ∀ f, Continuous (face f))
    (hx : Continuous x) (hy : Continuous y)
    {tx ty : Edge → ℝ} (fx : Transforms flips x tx) (fy : Transforms flips y ty)
    (lx : ∀ s, Matches signs tx s → 8 ≤ s.card)
    (ly : ∀ s, Matches signs ty s → 8 ≤ s.card)
    (lj : ∀ s, Matches signs (fun e => tx e * ty e) s → 15 ≤ s.card)
    {a d : Finset Face} (hne : a ≠ d)
    (best : ∀ s, s ∈ ({a, d} : Finset (Finset Face)) ↔
      Matches signs (fun e => tx e * ty e) s ∧ s.card = 15)
    (wa : rawWeight law face (fun u => x u * y u) a = -(1 / 65536))
    (wd : rawWeight law face (fun u => x u * y u) d = -(1 / 65536)) :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0 = -(1 / 2 ^ 30) ∧
      ∀ t, covariance law face x y t = t ^ 15 * g t := by
  have fj : Transforms flips (fun u => x u * y u) (fun e => tx e * ty e) := by
    intro e u
    dsimp only
    rw [fx e u, fy e u]
    ring
  obtain ⟨X, cx, ex, _⟩ := factor_moment flips hf hx fx lx
  obtain ⟨Y, cy, ey, _⟩ := factor_moment flips hf hy fy ly
  obtain ⟨J, cj, ej, bj⟩ := factor_moment (obs := fun u => x u * y u) flips hf (hx.mul hy) fj lj
  have hj := bj {a,d} best
  rw [sum_pair hne, wa, wd] at hj
  let Z := moment law face (fun _ => 1)
  have hZ : Continuous Z := continuous_partition law hf
  have h0 : Z 0 = 1 := by simp [Z, moment]
  let g (b : ℝ) := (J b / Z b - b * (X b / Z b) * (Y b / Z b)) / 2^15
  have cg : ContinuousAt g 0 := by
    have hz : Z 0 ≠ 0 := by rw [h0]; norm_num
    exact ((cj.continuousAt.div hZ.continuousAt hz).sub
      ((continuousAt_id.mul (cx.continuousAt.div hZ.continuousAt hz)).mul
        (cy.continuousAt.div hZ.continuousAt hz))).div_const _
  refine ⟨fun t => g (t/2), ?_, ?_, ?_⟩
  · have hh : ContinuousAt g ((0 : ℝ)/2) := by simpa using cg
    exact hh.comp (f := fun t : ℝ => t / 2) (continuousAt_id.div_const 2)
  · norm_num [g, hj, h0]
  · intro t
    unfold covariance g Z
    dsimp only
    rw [ej, ex, ey]
    ring

theorem negative_for_small_positive_coupling {c g : ℝ → ℝ}
    (cg : ContinuousAt g 0) (hg : g 0 = -(1 / 2 ^ 30))
    (hc : ∀ t, c t = t ^ 15 * g t) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ t, 0 < t → t < radius → c t < 0 := by
  have neg : g 0 < 0 := by rw [hg]; norm_num
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (cg.eventually (gt_mem_nhds neg))
  refine ⟨r, hr, fun t pos ht => ?_⟩
  rw [hc]
  exact mul_neg_of_pos_of_neg (pow_pos pos _) (h (by simpa [Real.dist_eq, abs_of_pos pos]))

end Aperanton.WilsonLoopLeadingTerm4D
