/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Second logarithmic derivative of the Wilson transfer matrix

At positive coupling the spatial product has a first and a second logarithmic-time
derivative bounded relative to the weight independently of the polynomial cutoff.
We differentiate the transfer entries on the path β exp t. The degree factors act
on both sides. Their mixed spatial term has no presumed sign.
-/

set_option autoImplicit false

namespace Aperanton.WilsonContact

open Filter Set Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

noncomputable section

variable {Y : Type*} [TopologicalSpace Y]

private def Moments (W : ℝ → Y → ℝ) (L : ℝ) : Prop :=
  ∃ S H : ℝ → Y → ℝ,
    Continuous (fun p : ℝ × Y ↦ W p.1 p.2) ∧
    Continuous (fun p : ℝ × Y ↦ S p.1 p.2) ∧
    Continuous (fun p : ℝ × Y ↦ H p.1 p.2) ∧
    (∀ t y, HasDerivAt (fun r ↦ W r y) (S t y) t) ∧
    (∀ t y, HasDerivAt (fun r ↦ S r y) (H t y) t) ∧
    ∀ y, 0 < W 0 y ∧ 0 ≤ S 0 y ∧ S 0 y ≤ L * W 0 y ∧
      (S 0 y) ^ 2 ≤ W 0 y * H 0 y ∧ H 0 y ≤ (L ^ 2 + L) * W 0 y

private lemma moments_unit : Moments (fun (_ : ℝ) (_ : Y) ↦ (1 : ℝ)) 0 := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, continuous_const, continuous_const, continuous_const,
    fun t _ ↦ hasDerivAt_const t _, fun t _ ↦ hasDerivAt_const t _, ?_⟩
  simp

private lemma moments_mul {V W : ℝ → Y → ℝ} {A B : ℝ}
    (hV : Moments V A) (hW : Moments W B) :
    Moments (fun t y ↦ V t y * W t y) (A + B) := by
  obtain ⟨S,H,hv,hs,hh,vd,sd,vb⟩ := hV
  obtain ⟨T,J,hw,ht,hj,wd,td,wb⟩ := hW
  refine ⟨fun t y ↦ S t y * W t y + V t y * T t y,
    fun t y ↦ H t y * W t y + S t y * T t y + (S t y * T t y + V t y * J t y),
    hv.mul hw, (hs.mul hw).add (hv.mul ht),
    ((hh.mul hw).add (hs.mul ht)).add ((hs.mul ht).add (hv.mul hj)),
    fun t y ↦ (vd t y).mul (wd t y),
    fun t y ↦ ((sd t y).mul (wd t y)).add ((vd t y).mul (td t y)), ?_⟩
  intro y
  obtain ⟨v,s,sa,h,ha⟩ := vb y
  obtain ⟨w,t,tb,j,jb⟩ := wb y
  have st := mul_le_mul sa tb t (s.trans sa)
  refine ⟨mul_pos v w, by positivity, ?_, ?_, ?_⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_right sa w.le)
      (mul_le_mul_of_nonneg_left tb v.le)).trans_eq (by ring)
  · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (W 0 y)),
      mul_le_mul_of_nonneg_right j (sq_nonneg (V 0 y))]
  · exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha w.le) st)
      (add_le_add st (mul_le_mul_of_nonneg_left jb v.le))).trans_eq (by ring)

private lemma moments_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → Y → ℝ)
    {A : ℝ} (h : ∀ i, Moments (f i) A) :
    Moments (fun t y ↦ ∏ i ∈ s, f i t y) (A * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (moments_unit (Y := Y))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one, add_comm (A * _)]
    exact moments_mul (h i) ih

private def term (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

private lemma weighted {x : ℝ} (f : ℕ → ℝ) (k : ℕ) :
    (∑ n ∈ Finset.range (k+1+1), f n * ((n : ℝ) * term x n)) =
      x * ∑ n ∈ Finset.range (k+1), f (n+1) * term x n := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  unfold term
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

private lemma raw_bounds {x A : ℝ} (hx : 0 ≤ x) (ha : x ≤ A) (k : ℕ) :
    0 < (∑ n ∈ Finset.range (k+1), term x n) ∧
    (∑ n ∈ Finset.range (k+1), (n : ℝ) * term x n) ≤
      A * ∑ n ∈ Finset.range (k+1), term x n ∧
    (∑ n ∈ Finset.range (k+1), (n : ℝ) * ((n : ℝ) * term x n)) ≤
      (A^2 + A) * ∑ n ∈ Finset.range (k+1), term x n := by
  have a := hx.trans ha
  induction k with
  | zero => simp [term, a, show 0 ≤ A^2 + A by positivity]
  | succ k ih =>
    obtain ⟨w,l,_⟩ := ih
    have hw : (∑ n ∈ Finset.range (k+1), term x n) ≤
        ∑ n ∈ Finset.range (k+1+1), term x n := by
      conv_rhs => rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (by unfold term; positivity)
    refine ⟨w.trans_le hw, ?_, ?_⟩
    · have e := weighted (x := x) (fun _ ↦ 1) k
      simp only [one_mul] at e
      rw [e]
      exact mul_le_mul ha hw w.le a
    · rw [weighted (fun n ↦ (n : ℝ)) k]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
      have ub := add_le_add (l.trans (mul_le_mul_of_nonneg_left hw a)) hw
      exact (mul_le_mul_of_nonneg_left ub hx).trans
        ((mul_le_mul_of_nonneg_right ha (add_nonneg
          (mul_nonneg a (w.le.trans hw)) (w.le.trans hw))).trans_eq (by ring))

private lemma moments_sum {x : ℝ → Y → ℝ} {A : ℝ}
    (hc : Continuous (fun p : ℝ × Y ↦ x p.1 p.2))
    (hd : ∀ t y, HasDerivAt (fun r ↦ x r y) (x t y) t)
    (hb : ∀ y, 0 ≤ x 0 y ∧ x 0 y ≤ A) (K : ℕ) :
    Moments (fun t y ↦ ∑ n ∈ Finset.range (K + 1), term (x t y) n) A := by
  have tc (n : ℕ) : Continuous (fun p : ℝ × Y ↦ term (x p.1 p.2) n) :=
    (hc.pow n).div_const _
  have td (t : ℝ) (y : Y) (n : ℕ) :
      HasDerivAt (fun r ↦ term (x r y) n) ((n : ℝ) * term (x t y) n) t := by
    have hp := ((hd t y).pow n).div_const (n.factorial : ℝ)
    unfold term
    convert hp using 1
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
  refine ⟨fun t y ↦ ∑ n ∈ Finset.range (K+1), (n : ℝ) * term (x t y) n,
    fun t y ↦ ∑ n ∈ Finset.range (K+1), (n : ℝ) * ((n : ℝ) * term (x t y) n),
    continuous_finsetSum _ fun n _ ↦ tc n,
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (tc n),
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_const.mul (tc n)),
    fun t y ↦ HasDerivAt.fun_sum fun n _ ↦ td t y n,
    fun t y ↦ HasDerivAt.fun_sum fun n _ ↦ (td t y n).const_mul _, ?_⟩
  intro y
  obtain ⟨xx,xa⟩ := hb y
  obtain ⟨w,l,u⟩ := raw_bounds xx xa K
  refine ⟨w, Finset.sum_nonneg fun n _ ↦ by unfold term; positivity, l, ?_, u⟩
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ ↦ by unfold term; positivity) (fun i _ ↦ by unfold term; positivity)
    (fun i _ ↦ le_of_eq (by ring))

private lemma integral_deriv {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F F' : ℝ → Y → ℝ) (β : ℝ)
    (hF_cont : Continuous (fun p : ℝ × Y ↦ F p.1 p.2))
    (hF'_cont : Continuous (fun p : ℝ × Y ↦ F' p.1 p.2))
    (hF_deriv : ∀ (b : ℝ) (y : Y), HasDerivAt (fun t ↦ F t y) (F' b y) b) :
    HasDerivAt (fun b ↦ ∫ y : Y, F b y ∂μ) (∫ y : Y, F' β y ∂μ) β := by
  have hK : IsCompact (Metric.closedBall β 1 ×ˢ (Set.univ : Set Y)) :=
    (isCompact_closedBall β 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hFy : ∀ b : ℝ, Continuous (F b) := fun b ↦
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have hF'y : Continuous (F' β) :=
    hF'_cont.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := β) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b ↦ (hFy b).aestronglyMeasurable)
    ((hFy β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'y.aestronglyMeasurable
    (Filter.Eventually.of_forall fun (y : Y) (b : ℝ) (hb : b ∈ Metric.ball β 1) ↦
      hC (b, y) ⟨Metric.ball_subset_closedBall hb, Set.mem_univ y⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun (y : Y) (b : ℝ) (_ : b ∈ Metric.ball β 1) ↦
      hF_deriv b y)).2

private lemma unit_cont (G : Type*) [Group G] [TopologicalSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    Continuous (unitSliceLinkProd G R Γ) := by
  unfold unitSliceLinkProd
  refine continuous_finsetProd _ fun e _ ↦ continuous_const.mul ?_
  exact continuous_finsetProd _ fun r _ ↦
    (continuous_baseModeFn G R ((Γ e).modes r)).comp (continuous_apply e)

private lemma core_cont (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (Γ : SliceMode M d K) :
    Continuous (avgUnitSliceLink G R Γ) := by
  have hcomp : Continuous (fun p : (Link3D M → G) × (Site3D M → G) ↦
      unitSliceLinkProd G R Γ (gauge3D p.2 p.1)) :=
    (unit_cont G R Γ).comp
      ((continuous_gauge3D_pair G (M := M)).comp (continuous_snd.prodMk continuous_fst))
  have hint := continuous_integral_compact (siteHaar3D G M)
    (fun V g ↦ unitSliceLinkProd G R Γ (gauge3D g V)) hcomp
  unfold avgUnitSliceLink
  exact hint


private lemma radial {β : ℝ} (hβ : 0 < β) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r ↦ (Real.sqrt (β * Real.exp r)) ^ n)
      ((n : ℝ) / 2 * Real.sqrt (β * Real.exp t) ^ n) t := by
  have hb := mul_pos hβ (Real.exp_pos t)
  have h := ((Real.hasDerivAt_exp t).const_mul β).sqrt hb.ne'
  have e : β * Real.exp t / (2 * Real.sqrt (β * Real.exp t)) =
      Real.sqrt (β * Real.exp t) / 2 := by
    have hp := Real.sqrt_pos.mpr hb
    field_simp
    nlinarith [Real.sq_sqrt hb.le]
  rw [e] at h
  have hp := h.pow n
  cases n with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℝ) / 2 * Real.sqrt (β * Real.exp t) ^ (n + 1) =
        ((n + 1 : ℕ) : ℝ) * Real.sqrt (β * Real.exp t) ^ (n + 1 - 1) *
          (Real.sqrt (β * Real.exp t) / 2) by rw [Nat.add_sub_cancel, pow_succ]; ring]
    exact hp

private lemma integral_second [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {P W S H : ℝ → Y → ℝ} {m : ℝ}
    (cp : Continuous (fun p : ℝ × Y ↦ P p.1 p.2))
    (cw : Continuous (fun p : ℝ × Y ↦ W p.1 p.2))
    (cs : Continuous (fun p : ℝ × Y ↦ S p.1 p.2))
    (ch : Continuous (fun p : ℝ × Y ↦ H p.1 p.2))
    (dp : ∀ t y, HasDerivAt (fun r ↦ P r y) (m * P t y) t)
    (dw : ∀ t y, HasDerivAt (fun r ↦ W r y) (S t y) t)
    (ds : ∀ t y, HasDerivAt (fun r ↦ S r y) (H t y) t)
    {D : ℝ → ℝ} (hD : ∀ t, HasDerivAt (fun r ↦ ∫ y, W r y * P r y ∂μ) (D t) t) :
    HasDerivAt D (∫ y, (H 0 y + 2 * m * S 0 y + m ^ 2 * W 0 y) * P 0 y ∂μ) 0 := by
  let F := fun t y ↦ S t y * P t y + W t y * (m * P t y)
  have cf : Continuous (fun p : ℝ × Y ↦ F p.1 p.2) :=
    (cs.mul cp).add (cw.mul (continuous_const.mul cp))
  have eq : D = fun t ↦ ∫ y, F t y ∂μ := funext fun t ↦
    (hD t).unique (integral_deriv μ (fun r y ↦ W r y * P r y) F t
      (cw.mul cp) cf fun r y ↦ (dw r y).mul (dp r y))
  rw [eq]
  refine integral_deriv μ F (fun r y ↦ (H r y + 2 * m * S r y + m ^ 2 * W r y) * P r y)
    0 cf (((ch.add (continuous_const.mul cs)).add (continuous_const.mul cw)).mul cp) ?_
  intro t y
  have der := ((ds t y).mul (dp t y)).add ((dw t y).mul ((dp t y).const_mul m))
  convert der using 1
  ring

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (K : ℕ) {β : ℝ}

/-- Spatial bound independent of the cutoff. -/
def ceiling (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) : ℝ :=
  β * (2 * (d : ℝ) + 1) * Fintype.card (Plaquette3D M)

private lemma spatial (hβ : 0 < β) :
    Moments (fun t (V : Link3D M → G) ↦ spatWeight3D G R (β * Real.exp t) K V)
      (ceiling M d β) := by
  unfold ceiling spatWeight3D
  rw [← Finset.card_univ]
  refine moments_prod Finset.univ
    (fun p t V ↦ wPoly G R (β * Real.exp t) K (plaquetteHolonomy3D V p)) ?_
  intro p
  have hhol : Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
    (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  refine moments_sum (x := fun t V ↦ β * Real.exp t * shiftedChar G R (plaquetteHolonomy3D V p))
    ?_ (fun t V ↦ ((Real.hasDerivAt_exp t).const_mul β).mul_const _) ?_ K
  · exact (continuous_const.mul (Real.continuous_exp.comp continuous_fst)).mul
      ((continuous_const.add (continuous_charPlaq G R)).comp (hhol.comp continuous_snd))
  · intro V
    rw [Real.exp_zero, mul_one]
    obtain ⟨l,h⟩ := shiftedChar_bounds G R (plaquetteHolonomy3D V p)
    exact ⟨mul_nonneg hβ.le (zero_le_one.trans l), mul_le_mul_of_nonneg_left h hβ.le⟩

variable [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Entrywise insertion of the first and second raw spatial moments. -/
def contact (β : ℝ) (s h : (Link3D M → G) → ℝ) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun i j ↦ ∫ V : Link3D M → G,
    (h V + ((sliceModeDeg i : ℝ) + sliceModeDeg j) * s V +
      (((sliceModeDeg i : ℝ) + sliceModeDeg j) / 2) ^ 2) *
        (avgSliceFeat G R β i V * avgSliceFeat G R β j V) ∂(sliceHaar3D G M)

private lemma normalize (s h w p m : ℝ) (hw : w ≠ 0) :
    (h / w + m * (s / w) + (m / 2) ^ 2) * (w * p) =
      (h + 2 * (m / 2) * s + (m / 2) ^ 2 * w) * p := by
  field_simp

set_option maxHeartbeats 2600000 in
-- The two differentiations share a full gauge projection and the dependent slice indices.
/-- The two moments in every entry come from the same spatial weight. -/
theorem contact_formula (hβ : 0 < β) :
    ∃ s h : (Link3D M → G) → ℝ, Continuous s ∧ Continuous h ∧
      (∀ V, 0 ≤ s V ∧ s V ≤ ceiling M d β ∧ s V ^ 2 ≤ h V ∧
        h V ≤ (ceiling M d β) ^ 2 + ceiling M d β) ∧
      ∀ i j : SliceMode M d K, HasDerivAt
        (fun t ↦ (β * Real.exp t) * gramFactoredDeriv G M R (β * Real.exp t) K i j)
        (contact G M R K β s h i j) 0 := by
  let W := fun t (V : Link3D M → G) ↦ spatWeight3D G R (β * Real.exp t) K V
  obtain ⟨S,H,cw,cs,ch,dw,ds,bounds⟩ := spatial G M R K hβ
  have wc : Continuous (W 0) := cw.comp (continuous_const.prodMk continuous_id)
  have sc : Continuous (S 0) := cs.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (H 0) := ch.comp (continuous_const.prodMk continuous_id)
  have wp : ∀ V, 0 < W 0 V := fun V ↦ (bounds V).1
  refine ⟨fun V ↦ S 0 V / W 0 V, fun V ↦ H 0 V / W 0 V,
    sc.div wc fun V ↦ (wp V).ne', hc.div wc fun V ↦ (wp V).ne', ?_, ?_⟩
  · intro V
    obtain ⟨w,s,l,h,u⟩ := bounds V
    refine ⟨div_nonneg s w.le, (div_le_iff₀ w).mpr l, ?_, (div_le_iff₀ w).mpr u⟩
    change S 0 V ^ 2 ≤ W 0 V * H 0 V at h
    have p := wp V
    rw [div_pow, div_le_div_iff₀ (pow_pos p 2) p]
    exact (mul_le_mul_of_nonneg_right h p.le).trans_eq (by ring)
  intro i j
  let n := sliceModeDeg i + sliceModeDeg j
  let P := fun t V ↦ Real.sqrt (β * Real.exp t) ^ n *
    (avgUnitSliceLink G R i V * avgUnitSliceLink G R j V)
  have cp : Continuous (fun p : ℝ × (Link3D M → G) ↦ P p.1 p.2) :=
    ((Real.continuous_sqrt.comp (continuous_const.mul
      (Real.continuous_exp.comp continuous_fst))).pow n).mul
      (((core_cont G R i).mul (core_cont G R j)).comp continuous_snd)
  have eq (t : ℝ) (V : Link3D M → G) :
      avgSliceFeat G R (β * Real.exp t) i V * avgSliceFeat G R (β * Real.exp t) j V =
        W t V * P t V := by
    have p := mul_pos hβ (Real.exp_pos t)
    have fac := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M (K := K) R p).1
    rw [fac i V, fac j V]
    unfold W P n
    rw [pow_add, ← halfSpat3D_sq G R p.le K V]
    ring
  have der (t : ℝ) : HasDerivAt (fun r ↦ ∫ V, W r V * P r V ∂(sliceHaar3D G M))
      ((β * Real.exp t) * gramFactoredDeriv G M R (β * Real.exp t) K i j) t := by
    have hd := (avgSliceFeat_factored_and_hasDerivAt_gramSlice_factored G M (K := K) R
      (mul_pos hβ (Real.exp_pos t))).2.2.2 i j
    have hh := hd.comp t ((Real.hasDerivAt_exp t).const_mul β)
    rw [mul_comm (β * Real.exp t) (gramFactoredDeriv G M R (β * Real.exp t) K i j)]
    apply hh.congr_of_eventuallyEq
    filter_upwards with r
    change (∫ V, W r V * P r V ∂(sliceHaar3D G M)) =
      gramSlice G M R (β * Real.exp r) i j
    unfold gramSlice
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ (eq r V).symm)
  have hd := integral_second (sliceHaar3D G M) (P := P) (W := W) (S := S) (H := H)
    (D := fun t ↦ (β * Real.exp t) * gramFactoredDeriv G M R (β * Real.exp t) K i j)
    (m := (n : ℝ) / 2)
    cp cw cs ch (fun t V ↦ by
      simpa only [P, mul_assoc] using (radial hβ n t).mul_const
        (avgUnitSliceLink G R i V * avgUnitSliceLink G R j V)) dw ds der
  unfold contact
  apply hd.congr_deriv
  symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have he := eq 0 V
  rw [Real.exp_zero, mul_one] at he
  dsimp only [n]
  rw [he, Nat.cast_add]
  exact normalize (S 0 V) (H 0 V) (W 0 V) (P 0 V)
    ((sliceModeDeg i : ℝ) + sliceModeDeg j) (wp V).ne'


variable {I : Type*} [Fintype I]

/-- A real bilinear form in coordinates. -/
def pairing (u : I → ℝ) (T : Matrix I I ℝ) (v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * T i j * v j

private lemma pair_integral [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (u v : I → ℝ) (F : I → I → Y → ℝ)
    (c : ∀ i j, Continuous (F i j)) :
    pairing u (fun i j ↦ ∫ y, F i j y ∂μ) v =
      ∫ y, ∑ i, ∑ j, u i * F i j y * v j ∂μ := by
  have h (i j : I) : Integrable (fun y ↦ u i * F i j y * v j) μ :=
    ((continuous_const.mul (c i j)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ (fun j _ ↦ h i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ h i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

private lemma factor (u v f : I → ℝ) :
    (∑ i, ∑ j, u i * (f i * f j) * v j) = (∑ i, u i * f i) * ∑ j, v j * f j := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

set_option maxHeartbeats 600000 in
-- Expand the six double sums before closing the coefficient identity by ring.
private lemma square_split (u D f : I → ℝ) (s h : ℝ) :
    (∑ i, ∑ j, u i * ((h + (D i + D j) * s + ((D i + D j) / 2) ^ 2) *
      (f i * f j)) * u j) =
      h * (∑ i, u i * f i) ^ 2 +
      2 * s * (∑ i, u i * f i) * (∑ i, D i * u i * f i) +
      (∑ i, D i * u i * f i) ^ 2 / 2 +
      (∑ i, D i ^ 2 * u i * f i) * (∑ i, u i * f i) / 2 := by
  let a := ∑ i, u i * f i
  let b := ∑ i, D i * u i * f i
  let c := ∑ i, D i ^ 2 * u i * f i
  calc
    _ = h * (a*a) + s * (b*a) + s * (a*b) + (b*b) / 2 + (c*a) / 4 + (a*c) / 4 := by
      unfold a b c
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = _ := by unfold a b c; ring

private lemma scalar_bounds {s h L : ℝ} (hs : 0 ≤ s) (hl : s ≤ L)
    (hv : s ^ 2 ≤ h) (hu : h ≤ L ^ 2 + L) (a b c : ℝ) :
    -(L ^ 2) * a ^ 2 + c * a / 2 ≤ h * a ^ 2 + 2*s*a*b + b^2/2 + c*a/2 ∧
    h * a ^ 2 + 2*s*a*b + b^2/2 + c*a/2 ≤ (2*L^2+L)*a^2 + 3/2*b^2 + c*a/2 := by
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hl 2) (sq_nonneg a)
  constructor
  · nlinarith only [h2, mul_le_mul_of_nonneg_right hv (sq_nonneg a), sq_nonneg (2*s*a+b)]
  · nlinarith only [h2, mul_le_mul_of_nonneg_right hu (sq_nonneg a), sq_nonneg (s*a-b)]

set_option maxHeartbeats 1000000 in
-- Simultaneous integration of the lower and upper forms uses three different waves.
private lemma contact_bounds [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (f : I → Y → ℝ) (cf : ∀ i, Continuous (f i))
    (D u : I → ℝ) (s h : Y → ℝ) (cs : Continuous s) (ch : Continuous h)
    (L : ℝ) (hb : ∀ y, 0 ≤ s y ∧ s y ≤ L ∧ s y ^ 2 ≤ h y ∧ h y ≤ L ^ 2 + L)
    (T C : Matrix I I ℝ) (ht : T = fun i j ↦ ∫ y, f i y * f j y ∂μ)
    (hc : C = fun i j ↦ ∫ y,
      (h y + (D i + D j) * s y + ((D i + D j) / 2) ^ 2) * (f i y * f j y) ∂μ) :
    -(L ^ 2) * pairing u T u + pairing (fun i ↦ D i ^ 2 * u i) T u / 2 ≤ pairing u C u ∧
    pairing u C u ≤ (2*L^2+L) * pairing u T u +
      3/2 * pairing (fun i ↦ D i * u i) T (fun i ↦ D i * u i) +
        pairing (fun i ↦ D i ^ 2 * u i) T u / 2 := by
  let wave := fun (v : I → ℝ) y ↦ ∑ i, v i * f i y
  have cw (v : I → ℝ) : Continuous (wave v) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (cf i)
  let a := wave u
  let b := wave (fun i ↦ D i * u i)
  let c := wave (fun i ↦ D i ^ 2 * u i)
  have pt (v w : I → ℝ) : pairing v T w = ∫ y, wave v y * wave w y ∂μ := by
    rw [ht, pair_integral μ v w (fun i j y ↦ f i y * f j y) (fun i j ↦ (cf i).mul (cf j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ factor v w (fun i ↦ f i y))
  let q := fun y ↦ h y * a y ^ 2 + 2*s y*a y*b y + b y^2/2 + c y*a y/2
  have pc : pairing u C u = ∫ y, q y ∂μ := by
    rw [hc, pair_integral μ u u
      (fun i j y ↦ (h y + (D i + D j) * s y + ((D i + D j) / 2) ^ 2) * (f i y * f j y))
      (fun i j ↦ ((ch.add (continuous_const.mul cs)).add continuous_const).mul
        ((cf i).mul (cf j)))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      square_split u D (fun i ↦ f i y) (s y) (h y))
  have ca : Continuous a := cw _
  have cb : Continuous b := cw _
  have cc : Continuous c := cw _
  have cq : Continuous q := (((ch.mul (ca.pow 2)).add
    (((continuous_const.mul cs).mul ca).mul cb)).add
      ((cb.pow 2).div_const _)).add ((cc.mul ca).div_const _)
  have integ {g : Y → ℝ} (cg : Continuous g) : Integrable g μ :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia : Integrable (fun y ↦ -(L^2) * (a y * a y)) μ := integ (continuous_const.mul (ca.mul ca))
  have ia' : Integrable (fun y ↦ (2*L^2+L) * (a y * a y)) μ :=
    integ (continuous_const.mul (ca.mul ca))
  have ib : Integrable (fun y ↦ 3/2 * (b y * b y)) μ := integ (continuous_const.mul (cb.mul cb))
  have ic : Integrable (fun y ↦ c y * a y / 2) μ := integ ((cc.mul ca).div_const _)
  have iab : Integrable (fun y ↦ (2*L^2+L) * (a y * a y) + 3/2 * (b y * b y)) μ :=
    ia'.add ib
  rw [pc, pt, pt, pt]
  change -(L^2) * (∫ y, a y * a y ∂μ) + (∫ y, c y * a y ∂μ)/2 ≤ _ ∧
    _ ≤ (2*L^2+L) * (∫ y, a y * a y ∂μ) + 3/2 * (∫ y, b y * b y ∂μ) +
      (∫ y, c y * a y ∂μ)/2
  rw [← integral_const_mul, ← integral_div, ← integral_add ia ic,
    ← integral_const_mul, ← integral_const_mul, ← integral_add ia' ib, ← integral_add iab ic]
  have point (y : Y) := scalar_bounds (hb y).1 (hb y).2.1 (hb y).2.2.1 (hb y).2.2.2
    (a y) (b y) (c y)
  constructor
  · exact integral_mono (ia.add ic) (integ cq) fun y ↦ by simpa only [q, sq] using (point y).1
  · exact integral_mono (integ cq) ((ia'.add ib).add ic) fun y ↦ by
      simpa only [q, sq] using (point y).2

private lemma eigen_pair {T : Matrix I I ℝ} {u : I → ℝ} {x : ℝ} (e : T *ᵥ u = x • u)
    (v : I → ℝ) : pairing v T u = x * ∑ i, v i * u i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrFun e i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [mul_assoc, ← Finset.mul_sum, h]
  ring

/-- In any normalized eigenvector, the only extra positive cost beyond the
spatial ceiling and the diagonal second degree is the transfer of the degree-weighted vector. -/
theorem exists_contact (hβ : 0 < β) :
    ∃ C : Matrix (SliceMode M d K) (SliceMode M d K) ℝ, C.IsHermitian ∧
      (∀ i j, HasDerivAt (fun t ↦ (β * Real.exp t) *
        gramFactoredDeriv G M R (β * Real.exp t) K i j) (C i j) 0) ∧
      ∀ (u : SliceMode M d K → ℝ) (x : ℝ), (∑ i, u i ^ 2) = 1 →
        gramSlice G M R β *ᵥ u = x • u →
        let L := ceiling M d β
        let D := fun i : SliceMode M d K ↦ (sliceModeDeg i : ℝ);
        -(L ^ 2) * x + x / 2 * (∑ i, D i ^ 2 * u i ^ 2) ≤ pairing u C u ∧
        pairing u C u ≤ (2*L^2+L)*x +
          3/2 * pairing (fun i ↦ D i * u i) (gramSlice G M R β) (fun i ↦ D i * u i) +
          x / 2 * (∑ i, D i ^ 2 * u i ^ 2) := by
  obtain ⟨s,h,cs,ch,hb,hd⟩ := contact_formula G M R K hβ
  refine ⟨contact G M R K β s h, ?_, hd, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, contact]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by ring)
  intro u x hu he L D
  have e := contact_bounds (sliceHaar3D G M) (fun i ↦ avgSliceFeat G R β i)
    (fun i ↦ continuous_avgSliceFeat G R β i) D u s h cs ch L hb
    (gramSlice G M R β) (contact G M R K β s h) rfl rfl
  have norm : pairing u (gramSlice G M R β) u = x := by
    rw [eigen_pair he]
    simp only [← sq, hu, mul_one]
  have dg : pairing (fun i ↦ D i ^ 2 * u i) (gramSlice G M R β) u / 2 =
      x / 2 * (∑ i, D i ^ 2 * u i ^ 2) := by
    rw [eigen_pair he]
    simp only [mul_assoc, ← sq]
    ring
  rw [norm, dg] at e
  exact e

/-- Change the second derivative along the exponential path back to ordinary coupling.
Apply this entrywise to the first derivative matrix in `exists_contact`. -/
theorem ordinary_derivative {F : ℝ → ℝ} {c : ℝ} (hβ : 0 < β)
    (hc : HasDerivAt (fun t ↦ (β * Real.exp t) * F (β * Real.exp t)) c 0) :
    HasDerivAt F ((c - β * F β) / β ^ 2) β := by
  have he : HasDerivAt (fun t ↦ (β * Real.exp t) * F (β * Real.exp t))
      c (Real.log β - Real.log β) := by rw [sub_self]; exact hc
  have hp : HasDerivAt (fun r ↦ r * F r) (c * β⁻¹) β := by
    apply (he.comp β ((Real.hasDerivAt_log hβ.ne').sub_const (Real.log β))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hβ] with r hr
    have eq : β * Real.exp (Real.log r - Real.log β) = r := by
      rw [Real.exp_sub, Real.exp_log hr, Real.exp_log hβ]
      field_simp
    simp only [Function.comp_apply, eq]
  have h := hp.fun_div (hasDerivAt_id β) hβ.ne'
  dsimp only [id_eq] at h
  rw [mul_assoc c, inv_mul_cancel₀ hβ.ne', mul_one, mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hβ] with r hr
  exact (mul_div_cancel_left₀ (F r) (ne_of_gt (show 0 < r from hr))).symm

end
end Aperanton.WilsonContact
