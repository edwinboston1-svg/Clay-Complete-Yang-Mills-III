import Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
import Aperanton.SignedArea
import Aperanton.ClaySpecCellReflection4D
import Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D
import Aperanton.SU2CentredStapleCoercivity4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D

/-!
# Axial integration in the signed SU(2) Wilson comparison

Cut each line in direction 3 once. On the open lines, integrate one gauge
variable per edge, or three transverse link variables per site. These two
triangular changes of variables give opposite bounds on the same partition
function with matching coefficients of the one-link logarithm.
-/

noncomputable section

open MeasureTheory Filter Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2StapledNormalizer4D (chi peak)
open Aperanton.SU2CentredStapleCoercivity4D (peak_ratio)
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (integral_eq_integral_integral_update)
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open Aperanton.SignedWilson (loss)

namespace Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D

local notation "G" => SU2Group
local notation "μ₀" => probHaar SU2Group

private lemma cchi : Continuous chi := continuous_charPlaq G su2FundRep

def linkWeight (t : ℝ) (g : G) := Real.exp (-t * (2 - chi g))

theorem link_integral (t : ℝ) :
    ∫ g, linkWeight t g ∂μ₀ = Real.exp (-peak t) := by
  have h : 0 < ∫ g : G, Real.exp (t * chi g) ∂μ₀ := by
    have hc : Continuous fun g ↦ Real.exp (t * chi g) :=
      Real.continuous_exp.comp (continuous_const.mul cchi)
    have hmin : ∀ g : G, Real.exp (-(|t| * 2)) ≤ Real.exp (t * chi g) := by
      intro g
      apply Real.exp_le_exp.mpr
      have he : |chi g| ≤ 2 := by simpa using abs_charPlaq_le_dim G su2FundRep g
      have ht := mul_le_mul_of_nonneg_left he (abs_nonneg t)
      rw [← abs_mul] at ht
      exact (abs_le.mp ht).1
    have hh := integral_mono (integrable_const _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        (μ := μ₀)) hmin
    rw [integral_const, probReal_univ, one_smul] at hh
    exact lt_of_lt_of_le (Real.exp_pos _) hh
  have eq : linkWeight t = fun g ↦ Real.exp (-(2 * t)) * Real.exp (t * chi g) := by
    funext g
    rw [linkWeight, ← Real.exp_add]
    congr 1
    ring
  rw [eq, integral_const_mul, peak, neg_sub, sub_eq_neg_add, Real.exp_add]
  rw [Real.exp_log h]

private theorem triangular {I J : Type} [Fintype I] [DecidableEq I]
    (s : Finset J) (rank : J → ℕ) (pivot : J → I)
    (w : J → (I → G) → ℝ) (hc : ∀ j, Continuous (w j)) (z : ℝ)
    (hint : ∀ j ∈ s, ∀ U, ∫ g, w j (Function.update U (pivot j) g) ∂μ₀ = z)
    (hfix : ∀ i ∈ s, ∀ j ∈ s, rank i ≤ rank j → j ≠ i →
      ∀ U g, w j (Function.update U (pivot i) g) = w j U) :
    ∫ U, ∏ j ∈ s, w j U ∂(Measure.pi fun _ : I ↦ μ₀) = z ^ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i, hi, hmin⟩ := exists_min_image s rank hs
    have hrec := ih (s.erase i) (erase_ssubset hi)
      (fun j hj ↦ hint j (mem_of_mem_erase hj))
      (fun a ha b hb ↦ hfix a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    have h : Continuous fun U ↦ ∏ j ∈ s, w j U :=
      continuous_finsetProd _ fun j _ ↦ hc j
    rw [integral_eq_integral_integral_update μ₀ (pivot i) h.measurable
      (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hn : s.card = (s.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [hn, pow_succ', ← hrec, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    have he (g : G) : ∏ j ∈ s, w j (Function.update U (pivot i) g) =
        w i (Function.update U (pivot i) g) * ∏ j ∈ s.erase i, w j U := by
      rw [← mul_prod_erase s _ hi]
      congr 1
      exact prod_congr rfl fun j hj ↦ hfix i hi j (mem_of_mem_erase hj)
        (hmin j (mem_of_mem_erase hj)) (ne_of_mem_erase hj) U g
    simp_rw [he, integral_mul_const, hint i hi]

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

def linesOpen (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : Finset (Site4D N) :=
  univ.filter fun x ↦ (x 3).val + 1 < N 3

private lemma later {x y : Site4D N} (hy : y ∈ linesOpen N) (h : (x 3).val ≤ (y 3).val) :
    shiftSite4D y 3 ≠ x := by
  have hy' := (mem_filter.mp hy).2
  intro he
  subst x
  have ho := ZMod.val_one'' (show N 3 ≠ 1 by omega)
  have hl : (y 3).val + (1 : ZMod (N 3)).val < N 3 := by omega
  simp only [shiftSite4D, Function.update_self, ZMod.val_add_of_lt hl, ho] at h
  omega

private def axial (t : ℝ) (U : Link4D N → G) :=
  ∏ x ∈ linesOpen N, linkWeight t (U (x, 3))

theorem gauge_product (t : ℝ) (U : Link4D N → G) :
    gaugeAveraged G (Measure.pi fun _ : Site4D N ↦ μ₀) (axial t) U =
      Real.exp (-peak t) ^ (linesOpen N).card := by
  let w := fun (x : Site4D N) (g : Site4D N → G) ↦
    linkWeight t ((g x)⁻¹ * U (x, 3) * g (shiftSite4D x 3))
  have hc : ∀ x, Continuous (w x) := by
    intro x
    unfold w linkWeight
    apply Real.continuous_exp.comp
    exact continuous_const.mul (continuous_const.sub (cchi.comp (by fun_prop)))
  unfold gaugeAveraged axial
  simp only [gaugeTransform4D, Pi.inv_apply, inv_inv]
  apply triangular (linesOpen N) (fun x ↦ (x 3).val) id w hc
  · intro x hx g
    simp only [w, id_eq, Function.update_self, Function.update_of_ne (later hx le_rfl)]
    simp_rw [mul_assoc]
    rw [integral_inv_eq_self (fun v ↦ linkWeight t (v * (U (x, 3) * g (shiftSite4D x 3)))) μ₀,
      integral_mul_right_eq_self, link_integral]
  · intro x _ y hy h hne g v
    simp only [w, id_eq, Function.update_of_ne hne, Function.update_of_ne (later hy h)]

private def tile (u : Site4D N × Fin 3) : Plaquette4D N :=
  (u.1, ⟨(u.2.castSucc, 3), u.2.isLt⟩)

omit [∀ i, NeZero (N i)] in
private lemma tile_injective : Function.Injective (@tile N) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  exact Prod.ext (congrArg (fun z : Plaquette4D N ↦ z.1) h)
    (Fin.ext (congrArg (fun z : Plaquette4D N ↦ z.2.1.1.val) h))

private def openTiles (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :=
  linesOpen N ×ˢ (univ : Finset (Fin 3))

private def sheet (t : ℝ) (U : Link4D N → G) : ℝ :=
  ∏ u ∈ openTiles N, linkWeight t (plaquetteHolonomy4D U (tile u))

private lemma cweight (t : ℝ) : Continuous (linkWeight t) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub cchi))

private lemma sheet_cont (t : ℝ) : Continuous (sheet (N := N) t) :=
  continuous_finsetProd _ fun u _ ↦ (cweight t).comp (continuous_plaquetteHolonomy4D G (tile u))

omit [∀ i, NeZero (N i)] in
private lemma axis_ne (x y : Site4D N) (i : Fin 3) :
    (y, (3 : Fin 4)) ≠ (x, i.castSucc) := by
  intro h
  have hh : (3 : Fin 4) = i.castSucc := congrArg Prod.snd h
  exact (show i.castSucc < 3 from i.isLt).ne hh.symm

private theorem sheet_integral (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    ∫ U, sheet t U ∂linkHaar4D G N =
      Real.exp (-peak t) ^ ((linesOpen N).card * 3) := by
  let w := fun (u : Site4D N × Fin 3) (U : Link4D N → G) ↦
    linkWeight t (plaquetteHolonomy4D U (tile u))
  have hc : ∀ u, Continuous (w u) :=
    fun u ↦ (cweight t).comp (continuous_plaquetteHolonomy4D G _)
  have hn : (openTiles N).card = (linesOpen N).card * 3 := by simp [openTiles]
  rw [← hn]
  apply triangular (openTiles N) (fun u ↦ (u.1 3).val) (fun u ↦ (u.1, u.2.castSucc)) w hc
  · rintro ⟨x, i⟩ h U
    have hx := (mem_product.mp h).1
    have hd : (shiftSite4D x 3, i.castSucc) ≠ (x, i.castSucc) :=
      fun he ↦ later hx le_rfl (congrArg Prod.fst he)
    simp only [w, tile, plaquetteHolonomy4D, Function.update_self,
      Function.update_of_ne (axis_ne x _ i), Function.update_of_ne hd]
    simp_rw [mul_assoc]
    rw [integral_mul_right_eq_self, link_integral]
  · rintro ⟨x, i⟩ _ ⟨y, k⟩ hy hr hn U v
    have hd : (shiftSite4D y 3, k.castSucc) ≠ (x, i.castSucc) :=
      fun he ↦ later (mem_product.mp hy).1 hr (congrArg Prod.fst he)
    have he : (y, k.castSucc) ≠ (x, i.castSucc) := by
      intro h
      apply hn
      exact Prod.ext (congrArg (fun z : Link4D N ↦ z.1) h)
        (Fin.ext (congrArg (fun z : Link4D N ↦ z.2.val) h))
    simp only [w, tile, plaquetteHolonomy4D, Function.update_of_ne he,
      Function.update_of_ne (axis_ne x _ i), Function.update_of_ne hd]

private def delta (g : G) := 2 - chi g

private lemma dpos (g : G) : 0 ≤ delta g := by
  have h := (le_abs_self _).trans (abs_charPlaq_le_dim G su2FundRep g)
  exact sub_nonneg.mpr (by simpa using h)

private def action (U : Link4D N → G) := ∑ p : Plaquette4D N, delta (plaquetteHolonomy4D U p)

private def bulk (t : ℝ) (U : Link4D N → G) := Real.exp (-t * action U)

private lemma bulk_cont (t : ℝ) : Continuous (bulk (N := N) t) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    continuous_const.sub (cchi.comp (continuous_plaquetteHolonomy4D G p))))

private lemma bulk_eq (t : ℝ) (U : Link4D N → G) :
    bulk t U = Real.exp (-(t * (2 * Fintype.card (Plaquette4D N)))) *
      wilsonBoltzmann4D chi t U := by
  unfold bulk action delta wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  ring

private lemma bulk_integral (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    ∫ U, bulk t U ∂linkHaar4D G N = Real.exp (-loss su2F N t) := by
  simp_rw [bulk_eq, integral_const_mul]
  have hz := wilsonPartition4D_pos G cchi t N
  unfold loss
  change _ = Real.exp (-(t * (↑(2 : ℕ) * Fintype.card (Plaquette4D N)) -
    Real.log (wilsonPartition4D G chi t N)))
  rw [neg_sub, sub_eq_neg_add, Real.exp_add, Real.exp_log hz]
  norm_num [wilsonPartition4D]

theorem lower_loss (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] {t : ℝ} (ht : 0 ≤ t) :
    (linesOpen N).card * 3 * peak t ≤ loss su2F N t := by
  have hh : ∀ U : Link4D N → G, bulk t U ≤ sheet t U := by
    intro U
    let f := fun p : Plaquette4D N ↦ delta (plaquetteHolonomy4D U p)
    have h := sum_le_sum_of_subset_of_nonneg
      (subset_univ ((openTiles N).image tile)) (fun p _ _ ↦ show 0 ≤ f p from dpos _)
    rw [sum_image (tile_injective.injOn)] at h
    change Real.exp (-t * ∑ p, f p) ≤ ∏ u ∈ openTiles N, Real.exp (-t * f (tile u))
    rw [← Real.exp_sum, ← mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht))
  have h := integral_mono (integrable_continuous_linkHaar4D G (bulk_cont t))
    (integrable_continuous_linkHaar4D G (sheet_cont t)) hh
  rw [bulk_integral, sheet_integral, ← Real.exp_nat_mul, Real.exp_le_exp] at h
  push_cast at h
  linarith only [h]

private lemma four (a b c e : G) :
    delta (a * b * c⁻¹ * e⁻¹) ≤ 4 * (delta a + delta b + delta c + delta e) := by
  have h₁ := deficit_mul_le su2FundRep (a * b) (c⁻¹ * e⁻¹)
  have h₂ := deficit_mul_le su2FundRep a b
  have h₃ := deficit_mul_le su2FundRep c⁻¹ e⁻¹
  rw [charPlaq_inv G su2FundRep c, charPlaq_inv G su2FundRep e] at h₃
  unfold delta chi
  rw [mul_assoc (a * b) c⁻¹ e⁻¹]
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

private lemma incidence (f : Link4D N → ℝ) :
    (∑ p : Plaquette4D N, (f (p.1, p.2.1.1) + f (shiftSite4D p.1 p.2.1.1, p.2.1.2) +
      f (shiftSite4D p.1 p.2.1.2, p.2.1.1) + f (p.1, p.2.1.2))) = 6 * ∑ e, f e := by
  have hs (i k : Fin 4) : (∑ x : Site4D N, f (shiftSite4D x i, k)) = ∑ y, f (y, k) :=
    Equiv.sum_comp
      (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
        (Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D.shiftSite4D_left_injective
          (N := N) i))) (fun y ↦ f (y, k))
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    Aperanton.ClaySpecCellReflection4D.sum_planes, Fin.sum_univ_four]
  simp only [sum_add_distrib, hs]
  ring

private lemma action_le (U : Link4D N → G) :
    action U ≤ 24 * ∑ e, delta (U e) := by
  unfold action
  have h := sum_le_sum (s := univ) fun p (_ : p ∈ (univ : Finset (Plaquette4D N))) ↦
    four (U (p.1, p.2.1.1)) (U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (U (p.1, p.2.1.2))
  rw [← mul_sum, incidence (fun e ↦ delta (U e))] at h
  exact h.trans_eq (by ring)

private lemma axial_le (U : Link4D N → G) :
    ∑ x ∈ linesOpen N, delta (U (x, 3)) ≤ ∑ e, delta (U e) := by
  rw [Fintype.sum_prod_type_right]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ dpos _)).trans
    (single_le_sum (fun i _ ↦ sum_nonneg fun x _ ↦ dpos (U (x, i))) (mem_univ 3))

private lemma axial_cont (t : ℝ) : Continuous (axial (N := N) t) :=
  continuous_finsetProd _ fun x _ ↦ (cweight t).comp (continuous_apply (x, 3))

private theorem weighted_integral (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (t : ℝ) :
    ∫ U, axial t U * bulk t U ∂linkHaar4D G N =
      Real.exp (-peak t) ^ (linesOpen N).card * Real.exp (-loss su2F N t) := by
  have hinv : ∀ g : Site4D N → G, ∀ U, bulk t (gaugeTransform4D g U) = bulk t U := by
    intro g U
    rw [bulk_eq, bulk_eq,
      wilsonBoltzmann4D_gauge_invariant chi (charPlaq_conj G su2FundRep)]
  have h := integral_gaugeAveraged_mul_eq G (Measure.pi fun _ : Site4D N ↦ μ₀)
    (axial_cont t) (bulk_cont t) (continuous_const (y := (1 : ℝ))) hinv (fun _ _ ↦ rfl)
  simp only [mul_one, gauge_product, integral_const_mul, bulk_integral] at h
  exact h.symm

theorem upper_loss (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] {t : ℝ} (ht : 0 ≤ t) :
    loss su2F N t + (linesOpen N).card * peak t ≤
      Fintype.card (Link4D N) * peak (25 * t) := by
  let f := fun U : Link4D N → G ↦ ∏ e, linkWeight (25 * t) (U e)
  have hc : Continuous f :=
    continuous_finsetProd _ fun i _ ↦ (cweight _).comp (continuous_apply i)
  have hh : ∀ U, f U ≤ axial t U * bulk t U := by
    intro U
    change (∏ e, Real.exp (-(25 * t) * delta (U e))) ≤
      (∏ x ∈ linesOpen N, Real.exp (-t * delta (U (x, 3)))) * Real.exp (-t * action U)
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← mul_sum, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (action_le U) ht,
      mul_le_mul_of_nonneg_left (axial_le U) ht]
  have hf : ∫ U, f U ∂linkHaar4D G N =
      Real.exp (-peak (25 * t)) ^ Fintype.card (Link4D N) := by
    unfold f linkHaar4D
    rw [integral_fintype_prod_eq_prod (fun (_ : Link4D N) ↦ linkWeight (25 * t))]
    simp only [link_integral, prod_const, card_univ]
  have h := integral_mono (integrable_continuous_linkHaar4D G hc)
    (integrable_continuous_linkHaar4D G ((axial_cont t).mul (bulk_cont t))) hh
  simp only [Pi.mul_apply] at h
  rw [hf, weighted_integral, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_le_exp] at h
  linarith only [h]

theorem open_count (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] :
    Fintype.card (Site4D N) * N 3 ≤
      (linesOpen N).card * N 3 + Fintype.card (Site4D N) := by
  let B := (linesOpen N)ᶜ
  let f := fun p : ↥B × ZMod (N 3) ↦ Function.update p.1.val 3 p.2
  have he (x : ↥B) : (x.val 3).val + 1 = N 3 := by
    have hn := x.property
    simp only [B, mem_compl, linesOpen, mem_filter, mem_univ, true_and, not_lt] at hn
    have hl := ZMod.val_lt (x.val 3)
    omega
  have hi : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, k⟩ h
    change Function.update x.val 3 i = Function.update y.val 3 k at h
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext d
      by_cases hd : d = 3
      · subst d
        exact ZMod.val_injective _ (Nat.succ.inj ((he x).trans (he y).symm))
      · simpa only [Function.update_of_ne hd] using congrFun h d
    · simpa only [Function.update_self] using congrFun h 3
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hc
  have h : (linesOpen N).card + B.card = Fintype.card (Site4D N) :=
    card_add_card_compl (linesOpen N)
  calc
    _ = ((linesOpen N).card + B.card) * N 3 := congrArg (· * N 3) h.symm
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left hc _

private lemma peak_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ peak t ∧ peak t ≤ 4 * t := by
  have hi := (cweight t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := μ₀)
  have hu : ∀ g, linkWeight t g ≤ (1 : ℝ) := fun g ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (dpos g))
  have hl : ∀ g, Real.exp (-(4 * t)) ≤ linkWeight t g := by
    intro g
    have hb : |chi g| ≤ 2 := by simpa using abs_charPlaq_le_dim G su2FundRep g
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht])
  have h₁ := integral_mono hi (integrable_const _) hu
  have h₂ := integral_mono (integrable_const _) hi hl
  rw [integral_const, probReal_univ, one_smul, link_integral, Real.exp_le_one_iff] at h₁
  rw [integral_const, probReal_univ, one_smul, link_integral, Real.exp_le_exp] at h₂
  exact ⟨neg_nonpos.mp h₁, neg_le_neg_iff.mp h₂⟩

private lemma peak_diff {t : ℝ} (ht : 0 < t) :
    peak (25 * t) - peak t ≤ 3 / 2 * Real.log 25 := by
  have h := peak_ratio (by norm_num : (0 : ℝ) ≤ 1) ht (show t ≤ 25 * t by linarith)
  rwa [mul_one, mul_one, Real.log_mul (by norm_num) ht.ne', add_sub_cancel_right] at h

open Aperanton.ColdCubeVarianceRate4D Aperanton.BalabanSeamCancellation4D
open Aperanton.WilsonTimeSymmetries4D

private lemma sliced_count (k n : ℕ) [NeZero k] [NeZero n] :
    (k : ℝ) * (n : ℝ) ^ 3 ≤
      (linesOpen (cons4 k (fun _ ↦ n))).card + (k : ℝ) * n ^ 2 := by
  let N := cons4 k (fun _ ↦ n)
  have hs : Fintype.card (Site4D N) = k * n ^ 3 := by
    rw [card_site4D, Fin.prod_univ_succ]
    simp [N, cons4_zero, cons4_succ]
  have h := open_count N
  rw [hs, show N 3 = n by rfl] at h
  have hr : (k : ℝ) * (n : ℝ) ^ 3 * n ≤
      (linesOpen N).card * (n : ℝ) + k * (n : ℝ) ^ 3 := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) by exact_mod_cast NeZero.pos n)
  change _ ≤ ((linesOpen N).card + (k : ℝ) * n ^ 2) * (n : ℝ)
  linarith only [hr]

/-- On the one-layer and two-layer boxes the leading Haar costs cancel.
Only the open-line endpoints keep a coefficient of the link height. -/
theorem axial_difference (n : ℕ) [NeZero n] {t : ℝ} (ht : 0 < t) :
    loss su2F (cons4 2 (fun _ ↦ n)) t - 2 * loss su2F (cons4 1 (fun _ ↦ n)) t ≤
      12 * Real.log 25 * (n : ℝ) ^ 3 + 8 * peak t * (n : ℝ) ^ 2 := by
  have h₁ := lower_loss (cons4 1 (fun _ ↦ n)) ht.le
  have h₂ := upper_loss (cons4 2 (fun _ ↦ n)) ht.le
  have h₃ := mul_le_mul_of_nonneg_right (sliced_count 1 n) (peak_bounds ht.le).1
  have h₄ := mul_le_mul_of_nonneg_right (sliced_count 2 n) (peak_bounds ht.le).1
  have h₅ := mul_le_mul_of_nonneg_right (peak_diff ht) (pow_nonneg (Nat.cast_nonneg n) 3)
  rw [card_link4D, Fin.prod_univ_succ] at h₂
  simp only [cons4_zero, cons4_succ, prod_const, card_univ, Fintype.card_fin] at h₂
  push_cast at h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem wilson_surface (m : ℕ) [NeZero m] {t : ℝ} (ht : 0 < t) :
    swapDefect4D G su2GaugeCarrier.wilsonPlaq t m ≤
      12 * Real.log 25 * (2 * (m : ℝ)) ^ 3 + 8 * peak t * (2 * (m : ℝ)) ^ 2 := by
  let S := fun _ : Fin 3 ↦ 2 * m
  have hs : ∀ i, NeZero (S i) := fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h := exactAxis0Defect_antitone G su2F.rep ht.le 1 m one_pos (NeZero.pos m) S
  change swapDefect4D G (charPlaq G su2F.rep) t m ≤ _
  rw [swapDefect4D_eq_exactAxis0Defect_cubeRep G su2F.rep ht.le]
  refine h.trans ?_
  rw [Aperanton.SignedWilson.axis_loss]
  simpa using axial_difference (2 * m) ht

open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
open Aperanton.ColdOrbitOfTheWilsonComparison4D
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D

private lemma coupled {j : ℕ} {t : ℝ} (ht : t ∈ band j) :
    0 < t ∧ t ≤ (j : ℝ) + 2 := by
  have hc := faithfulOneLoopSlope_pos su2F
  have hs := faithfulOneLoopSlope_le_window su2F rfl
  have hp : 0 < speed := mul_pos hc (Real.log_pos (by norm_num))
  have hu : speed ≤ 1 / 2 := by
    unfold speed
    linarith only [hc, hs, mul_lt_mul_of_pos_left Real.log_two_lt_d9 hc]
  have step (i : ℕ) : target (reference i) ≤ reference i + 1 := by
    have hr : logWeight ≤ reference i := by
      unfold logWeight
      linarith only [hc, reference_floor i]
    have h : speed * logWeight / reference i ≤ speed :=
      (div_le_iff₀ (reference_pos i)).mpr (mul_le_mul_of_nonneg_left hr hp.le)
    rw [target_eq]
    linarith only [h, hu]
  have hh (i : ℕ) : reference i ≤ (i : ℝ) + 1 := by
    induction i with
    | zero => norm_num [reference]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih, interval_strict i, step i]
  exact ⟨(reference_pos _).trans_le ht.1, ht.2.trans ((step j).trans
    (by linarith only [hh j]))⟩

/-- Uniform on the entire coupling interval. The logarithmic growth of
the Haar height appears only with the square of the side. -/
theorem retained_surface (p B : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ j in atTop, ∀ t ∈ band j, ∀ (L : ℕ) [NeZero L], Even L → L ≤ 2 ^ j * B →
      retained p q j L t ≤
        12 * Real.log 25 * (2 * (L : ℝ)) ^ 3 + 32 * ((j : ℝ) + 2) * (2 * (L : ℝ)) ^ 2 +
        4 * tailCost B q j := by
  filter_upwards [uniform_signed_error p B hq] with j he
  intro t ht L _ hel hl
  obtain ⟨ht₁, ht₂⟩ := coupled ht
  have h := (abs_le.mp (he t ht L hel hl).2.2).1
  have hb : peak t ≤ 4 * ((j : ℝ) + 2) :=
    (peak_bounds ht₁.le).2.trans (by linarith only [ht₂])
  linarith only [h, wilson_surface L ht₁, mul_le_mul_of_nonneg_right hb (sq_nonneg (2 * (L : ℝ)))]

end Aperanton.AxialHaarCancellationInTheSignedWilsonComparison4D
