import Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

/-!
# Independent Wilson starts and the affinity of the opposite slice

For the exact Wilson slab of length m + 1 the two probability laws used below
have periods 2(m+1) and 4(m+1). Product Haar is the reference measure.
The independent starts are drawn from the first law. A single likelihood
turns them into the opposite pair of the second law. This comparison uses
no truncation, transfer eigenvalue matching or vacuum replacement.
-/

noncomputable section

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D

namespace Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D

section Slabs

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (w : X → X → ℝ)

/-- Unnormalized diagonal of the glued short circle. -/
def rowMass (x : X) : ℝ := ∫ y, w x y ^ 2 ∂μ

def transition (x y : X) : ℝ := w x y ^ 2 / rowMass μ w x

def start (x : X) : ℝ := rowMass μ w x / mass μ w

/-- Independent starts, before any full-circle weighting. -/
def starts : Measure (X × X) :=
  (μ.prod μ).withDensity fun p ↦ ENNReal.ofReal (start μ w p.1 * start μ w p.2)

def affinity (p : X × X) : ℝ :=
  joinSlabs μ w w p.1 p.2 / Real.sqrt (rowMass μ w p.1 * rowMass μ w p.2)

end Slabs

section Laws

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {w : X → X → ℝ}

omit [SecondCountableTopology X] in
theorem rowMass_pos (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (x : X) : 0 < rowMass μ w x := by
  have hc : Continuous (fun y ↦ w x y ^ 2) :=
    (hw.comp (continuous_const.prodMk continuous_id)).pow 2
  apply (integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg (w x y))
    (integrable_of_continuous_compact μ hc)).mpr
  have h : Function.support (fun y ↦ w x y ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ (pow_pos (hp x y) 2).ne'
  rw [h, measure_univ]
  exact zero_lt_one

theorem continuous_rowMass (hw : Continuous (Function.uncurry w)) :
    Continuous (rowMass μ w) :=
  continuous_integral_compact μ (fun x y ↦ w x y ^ 2) (hw.pow 2)

omit [SecondCountableTopology X] in
theorem transition_total (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (x : X) : (∫ y, transition μ w x y ∂μ) = 1 := by
  unfold transition
  rw [integral_div]
  exact div_self (rowMass_pos μ hw hp x).ne'

theorem start_total (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    (∫ x, start μ w x ∂μ) = 1 := by
  have h : (∫ x, rowMass μ w x ∂μ) = mass μ w :=
    (integral_prod (fun p : X × X ↦ w p.1 p.2 ^ 2)
      (integrable_of_continuous_compact (μ.prod μ) (hw.pow 2))).symm
  unfold start
  rw [integral_div, h, div_self (mass_pos μ hw hp).ne']

theorem short_density (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (x y : X) : start μ w x * transition μ w x y = w x y ^ 2 / mass μ w := by
  unfold start transition
  have hr := rowMass_pos μ hw hp x
  have hm := mass_pos μ hw hp
  field_simp

theorem starts_probability (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    IsProbabilityMeasure (starts μ w) := by
  have hc : Continuous (start μ w) := (continuous_rowMass μ hw).div_const _
  have hs (x : X) : 0 < start μ w x := div_pos (rowMass_pos μ hw hp x) (mass_pos μ hw hp)
  have hd : Continuous (fun p : X × X ↦ start μ w p.1 * start μ w p.2) :=
    (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  constructor
  rw [starts, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_compact _ hd)
      (Filter.Eventually.of_forall fun p ↦ (mul_pos (hs p.1) (hs p.2)).le),
    integral_prod_mul, start_total μ hw hp, one_mul, ENNReal.ofReal_one]

theorem continuous_affinity (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    Continuous (affinity μ w) := by
  have hc := continuous_rowMass μ hw
  have hj : Continuous (Function.uncurry (joinSlabs μ w w)) := by
    refine continuous_integral_compact μ
      (fun p : X × X ↦ fun y ↦ w p.1 y * w y p.2) ?_
    exact (hw.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hw.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  exact hj.div ((hc.comp continuous_fst).mul (hc.comp continuous_snd)).sqrt
    fun p ↦ (Real.sqrt_pos.mpr
      (mul_pos (rowMass_pos μ hw hp p.1) (rowMass_pos μ hw hp p.2))).ne'

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsProbabilityMeasure μ] in
theorem affinity_eq_integral (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (p : X × X) :
    affinity μ w p =
      ∫ y, Real.sqrt (transition μ w p.1 y * transition μ w p.2 y) ∂μ := by
  unfold affinity joinSlabs
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change w p.1 y * w y p.2 / Real.sqrt (rowMass μ w p.1 * rowMass μ w p.2) =
    Real.sqrt (transition μ w p.1 y * transition μ w p.2 y)
  unfold transition
  rw [hs y p.2, div_mul_div_comm, ← mul_pow,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos (hp _ _) (hp _ _)).le]

omit [SecondCountableTopology X] in
theorem affinity_le_one (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (hs : ∀ x y, w x y = w y x) (p : X × X) : affinity μ w p ≤ 1 := by
  have hc (x : X) : Continuous (transition μ w x) :=
    ((hw.comp (continuous_const.prodMk continuous_id)).pow 2).div_const _
  have hi (x : X) := integrable_of_continuous_compact μ (hc x)
  have hn (x y : X) : 0 ≤ transition μ w x y :=
    div_nonneg (sq_nonneg _) (rowMass_pos μ hw hp x).le
  rw [affinity_eq_integral μ hp hs]
  calc
    _ ≤ ∫ y, (transition μ w p.1 y + transition μ w p.2 y) / 2 ∂μ := by
      refine integral_mono (integrable_of_continuous_compact μ ((hc p.1).mul (hc p.2)).sqrt)
        (((hi p.1).add (hi p.2)).div_const 2) (fun y ↦ ?_)
      change Real.sqrt (transition μ w p.1 y * transition μ w p.2 y) ≤
        (transition μ w p.1 y + transition μ w p.2 y) / 2
      rw [Real.sqrt_mul (hn p.1 y)]
      nlinarith [sq_nonneg (Real.sqrt (transition μ w p.1 y) -
        Real.sqrt (transition μ w p.2 y)), Real.sq_sqrt (hn p.1 y), Real.sq_sqrt (hn p.2 y)]
    _ = 1 := by
      rw [integral_div, integral_add (hi p.1) (hi p.2), transition_total μ hw hp,
        transition_total μ hw hp]
      norm_num

/-- Local change of density before multiplication by the ratio of partition functions. -/
theorem density_times_affinity_sq (hw : Continuous (Function.uncurry w))
    (hp : ∀ x y, 0 < w x y) (p : X × X) :
    (start μ w p.1 * start μ w p.2) * affinity μ w p ^ 2 =
      joinSlabs μ w w p.1 p.2 ^ 2 / mass μ w ^ 2 := by
  have hx := rowMass_pos μ hw hp p.1
  have hz := rowMass_pos μ hw hp p.2
  have hm := mass_pos μ hw hp
  unfold start affinity
  rw [div_pow, Real.sq_sqrt (mul_pos hx hz).le]
  field_simp

theorem integral_affinity_sq (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y) :
    (∫ p, affinity μ w p ^ 2 ∂starts μ w) =
      mass μ (joinSlabs μ w w) / mass μ w ^ 2 := by
  have hc : Continuous (start μ w) := (continuous_rowMass μ hw).div_const _
  have hd : Continuous (fun p : X × X ↦ start μ w p.1 * start μ w p.2) :=
    (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  have hs (x : X) : 0 < start μ w x := div_pos (rowMass_pos μ hw hp x) (mass_pos μ hw hp)
  rw [starts, integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  unfold mass
  rw [← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  change (ENNReal.ofReal (start μ w p.1 * start μ w p.2)).toReal • affinity μ w p ^ 2 =
    joinSlabs μ w w p.1 p.2 ^ 2 / mass μ w ^ 2
  rw [ENNReal.toReal_ofReal (mul_pos (hs p.1) (hs p.2)).le, smul_eq_mul]
  exact density_times_affinity_sq μ hw hp p

/-- With the signs fixed by the opposite full pair, this is its density. -/
theorem full_density (hw : Continuous (Function.uncurry w)) (hp : ∀ x y, 0 < w x y)
    (p : X × X) :
    (start μ w p.1 * start μ w p.2) *
        (mass μ w ^ 2 / mass μ (joinSlabs μ w w) * affinity μ w p ^ 2) =
      joinSlabs μ w w p.1 p.2 ^ 2 / mass μ (joinSlabs μ w w) := by
  have hm := mass_pos μ hw hp
  rw [mul_left_comm, density_times_affinity_sq μ hw hp]
  rw [div_mul_div_comm, mul_comm (mass μ w ^ 2) (joinSlabs μ w w p.1 p.2 ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hm.ne')]

end Laws

section Wilson

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
  (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (m : ℕ)

/-- Both starts have the short-period marginal. -/
def wilsonStarts := starts (sliceHaar3D G M) (wilsonSlab C β M m)

/-- Conditional overlap at the opposite slice, on the same spatial box. -/
def wilsonAffinity := affinity (sliceHaar3D G M) (wilsonSlab C β M m)

theorem wilsonStarts_probability : IsProbabilityMeasure (wilsonStarts C β M m) :=
  starts_probability _ (continuous_slab _ (wilsonLayer_continuous C β M) m)
    (slab_pos _ (wilsonLayer_continuous C β M) (wilsonLayer_pos C β M) m)

theorem wilsonAffinity_continuous : Continuous (wilsonAffinity C β M m) :=
  continuous_affinity _ (continuous_slab _ (wilsonLayer_continuous C β M) m)
    (slab_pos _ (wilsonLayer_continuous C β M) (wilsonLayer_pos C β M) m)

theorem wilsonAffinity_range (p : (Link3D M → G) × (Link3D M → G)) :
    0 ≤ wilsonAffinity C β M m p ∧ wilsonAffinity C β M m p ≤ 1 := by
  have hc := wilsonLayer_continuous C β M
  have hw := continuous_slab (sliceHaar3D G M) hc m
  have hp := slab_pos (sliceHaar3D G M) hc (wilsonLayer_pos C β M) m
  have hs := slab_symm (sliceHaar3D G M) hc (wilsonLayer_symm C β M) m
  refine ⟨?_, affinity_le_one _ hw hp hs p⟩
  change 0 ≤ affinity (sliceHaar3D G M) (slab (sliceHaar3D G M) (wilsonLayer C β M) m) p
  rw [affinity_eq_integral _ hp hs p]
  exact integral_nonneg (fun _ ↦ Real.sqrt_nonneg _)

/-- The mass ratio uses two whole Wilson partition functions at the same coupling. -/
theorem wilson_integral_affinity_sq :
    (∫ p, wilsonAffinity C β M m p ^ 2 ∂wilsonStarts C β M m) =
      Real.exp (-exactAxis0Defect G C.rep β (2 * (m + 1)) M) := by
  have hc := wilsonLayer_continuous C β M
  have hw := continuous_slab (sliceHaar3D G M) hc m
  have hp := slab_pos (sliceHaar3D G M) hc (wilsonLayer_pos C β M) m
  refine (integral_affinity_sq _ hw hp).trans ?_
  have hC : Continuous C.wilsonPlaq := continuous_charPlaq G C.rep
  have hh := wilsonPartition4D_pos G hC β (cons4 (2 * (m + 1)) M)
  have hf := wilsonPartition4D_pos G hC β (cons4 (2 * (2 * (m + 1))) M)
  change mass (sliceHaar3D G M) (joinSlabs (sliceHaar3D G M)
    (wilsonSlab C β M m) (wilsonSlab C β M m)) /
    mass (sliceHaar3D G M) (wilsonSlab C β M m) ^ 2 = _
  rw [← wilson_doubled_partition_eq_mass C β M m, ← wilson_partition_eq_mass C β M m]
  change _ = Real.exp (-(2 * Real.log (wilsonPartition4D G C.wilsonPlaq β
    (cons4 (2 * (m + 1)) M)) - Real.log (wilsonPartition4D G C.wilsonPlaq β
    (cons4 (2 * (2 * (m + 1))) M))))
  rw [neg_sub, Real.exp_sub, two_mul (Real.log _), Real.exp_add,
    Real.exp_log hf, Real.exp_log hh, sq]

theorem wilsonAffinity_pos (p : (Link3D M → G) × (Link3D M → G)) :
    0 < wilsonAffinity C β M m p := by
  let μ := sliceHaar3D G M
  let k := wilsonLayer C β M
  have hc := wilsonLayer_continuous C β M
  have hk := wilsonLayer_pos C β M
  have hw := continuous_slab μ hc m
  have hp := slab_pos μ hc hk m
  change 0 < joinSlabs μ (slab μ k m) (slab μ k m) p.1 p.2 /
    Real.sqrt (rowMass μ (slab μ k m) p.1 * rowMass μ (slab μ k m) p.2)
  rw [join_slab μ hc]
  exact div_pos (slab_pos μ hc hk _ _ _) (Real.sqrt_pos.mpr
    (mul_pos (rowMass_pos μ hw hp p.1) (rowMass_pos μ hw hp p.2)))

end Wilson

section Correction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

/-- The subtracted term is the reverse relative entropy against the reweighted law. -/
theorem full_correction {c : X → ℝ} (hc : Continuous c) (hp : ∀ p, 0 < c p)
    {A : ℝ} (hm : (∫ p, c p ^ 2 ∂ν) = Real.exp (-A)) :
    (0 ≤ ∫ p, -Real.log (Real.exp A * c p ^ 2) ∂ν) ∧
      A = 2 * (∫ p, -Real.log (c p) ∂ν) -
        ∫ p, -Real.log (Real.exp A * c p ^ 2) ∂ν := by
  have hd : Continuous (fun p ↦ Real.exp A * c p ^ 2) := continuous_const.mul (hc.pow 2)
  have hpos (p : X) : 0 < Real.exp A * c p ^ 2 := mul_pos (Real.exp_pos _) (pow_pos (hp p) 2)
  have hi := integrable_of_continuous_compact ν hd
  have hl := integrable_of_continuous_compact ν (hd.log fun p ↦ (hpos p).ne')
  constructor
  · have h := integral_mono hl (hi.sub (integrable_const 1))
      (fun p ↦ Real.log_le_sub_one_of_pos (hpos p))
    change (∫ p, Real.log (Real.exp A * c p ^ 2) ∂ν) ≤
      ∫ p, Real.exp A * c p ^ 2 - 1 ∂ν at h
    rw [integral_sub hi (integrable_const 1), integral_const_mul, hm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, integral_const, probReal_univ, one_smul, sub_self] at h
    rw [integral_neg]
    exact neg_nonneg.mpr h
  · have h (p : X) : -Real.log (Real.exp A * c p ^ 2) = 2 * (-Real.log (c p)) - A := by
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (hp p) 2).ne', Real.log_exp, Real.log_pow]
      push_cast
      ring
    have hi' : Integrable (fun p ↦ 2 * (-Real.log (c p))) ν :=
      integrable_of_continuous_compact ν
        (continuous_const.mul (hc.log fun p ↦ (hp p).ne').neg)
    simp_rw [h]
    rw [integral_sub hi' (integrable_const A), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    ring

end Correction

end Aperanton.IndependentWilsonStartsAndTheOppositeCutAffinity4D
