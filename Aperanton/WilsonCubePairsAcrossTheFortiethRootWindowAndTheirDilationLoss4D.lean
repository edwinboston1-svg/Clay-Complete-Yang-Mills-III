/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D
import Aperanton.DisplacedWilsonPairAtThePriceOfTwoPowers4D
import Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D

/-!
# The scalar Wilson covariance throughout an inner fraction of the fortieth-root window

First keep the actual word lengths in the cut moment bound.
Combine the displaced two-radius estimate with the limit of the global projection.
The fraction depends on the requested accuracy. The estimate for signed sums
charges the total variation of the weights. On dyadic annuli the errors cost
at most 16/15 times the last budget. A fixed physical distance is outside
this window on the proposed logarithmic coupling schedule.
-/

namespace Aperanton.WilsonCubePairsAcrossTheFortiethRootWindowAndTheirDilationLoss4D

open Filter
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (pairKernel)
open Aperanton.DisplacedWilsonPairAtThePriceOfTwoPowers4D (all_pairs pairPrice)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le normSq_nonneg)
open Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D (tendsto_pairKernel)
open scoped Real Topology

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

section Paths

open MeasureTheory Filter Topology
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D
open Aperanton.LayerReflectionConfig4D Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D Aperanton.CarrierSmallBallRate4D
open Aperanton.ReflectionEstimateForMovingWilsonDirections4D

open Aperanton.PauliCurrentsAndTheConditionalWilsonCubeEnergy4D
open Aperanton.ExponentialMomentsOfTransportedWilsonCurrents4D
open Aperanton.ClayYangMillsDefs Aperanton
open Aperanton.UniformFourthMomentOfTransportedPauliCurrentsOnACut4D

variable {Ms : Fin 3 → ℕ} [∀ i, NeZero (Ms i)] {m T J : ℕ} {β Q : ℝ}
local notation "N" => cons4 (2 * (m + 1)) Ms
local notation "Ω" => (Link4D N → G₂)

/-- Keep the path length J separate from the number T of distinct cut links.
The extension and normalization follow the cut proof of
`UniformFourthMomentOfTransportedPauliCurrentsOnACut4D`. -/
theorem transport_budget {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (hw : ∑ t, w t ^ 2 ≤ 1)
    (hL : ∀ t, (l t).length ≤ J) :
    budget (spread e w 0) (spread e l []) ^ 2 ≤ (T : ℝ) * (J : ℝ) ^ 2 := by
  have hu := budget_sq (spread e w 0) (spread e l [])
  have hf : (fun x ↦ ((spread e l [] x).length : ℝ)) =
      spread e (fun t ↦ ((l t).length : ℝ)) 0 := by
    funext x
    by_cases hx : x ∈ Finset.univ.image e
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      simp only [spread,he.extend_apply]
    rw [spread_off _ _ hx,spread_off _ _ hx]
    simp
  simp_rw [spread_sq he,show ∀ x, ((spread e l [] x).length : ℝ) =
    spread e (fun t ↦ ((l t).length : ℝ)) 0 x from congrFun hf,spread_sq he] at hu
  have hh : (∑ t, ((l t).length : ℝ) ^ 2) ≤ (T : ℝ) * (J : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hL t) : ((l t).length : ℝ) ≤ J)
        2)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact hu.trans ((mul_le_of_le_one_left
    (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) hw).trans hh)

/-- The normalized cut estimate at any fixed positive order. -/
theorem cut_moment_by_length (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (i : Fin 3)
    (hw : ∑ t, w t ^ 2 ≤ 1) (hL : ∀ t, (l t).length ≤ J)
    (k : ℕ) (hk : 0 < k) (ht : 16 * (k : ℝ) * ((T : ℝ) * (J : ℝ) ^ 2) ≤ β) :
    ymExpect4D G₂ χ β N (fun U ↦ (β * cutSum m e w l i U ^ 2) ^ k) ≤
      2 * Real.exp 50 * (2 * Real.exp 2) ^ k * k.factorial := by
  have hu := transport_budget he w l hw hL
  have ha := (mul_le_mul_of_nonneg_left hu
    (by positivity : (0 : ℝ) ≤ 16 * (k : ℝ))).trans ht
  simp_rw [sum_spread he]
  exact su2_moderate hm hM hb _ _ _ (by rwa [spread_sq he]) k hk ha

/-- The fourth moment costs 32 T J² in coupling, hence order R⁵ for a
three-dimensional slice of side order R and paths of length order R. -/
theorem cut_fourth_by_length (hm : 0 < m) (hM : ∀ i, ∃ k, Ms i = 2 * k ∧ 2 ≤ k)
    (hb : 0 < β) {e : Fin T → Link3D Ms} (he : Function.Injective e)
    (w : Fin T → ℝ) (l : Fin T → Word Ms) (i : Fin 3)
    (hq : 0 < Q) (hw : ∑ t, w t ^ 2 ≤ Q) (hL : ∀ t, (l t).length ≤ J)
    (ht : 32 * ((T : ℝ) * (J : ℝ) ^ 2) ≤ β) :
    β ^ 2 * ymExpect4D G₂ χ β N (fun U ↦ cutSum m e w l i U ^ 4) ≤
      Q ^ 2 * cutConstant := by
  let v (t) := w t / Real.sqrt Q
  have hv : ∑ t, v t ^ 2 ≤ 1 := by
    simp only [v,div_pow,Real.sq_sqrt hq.le,← Finset.sum_div]
    exact (div_le_one hq).mpr hw
  have hh := cut_moment_by_length hm hM hb he v l i hv hL 2 (by decide) (by
    push_cast
    linarith only [ht])
  have heq (U : Ω) : cutSum m e w l i U = Real.sqrt Q * cutSum m e v l i U := by
    rw [cutSum,cutSum,readSum,readSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold v
    rw [← mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
  have hf : (fun U ↦ β ^ 2 * cutSum m e w l i U ^ 4) =
      fun U ↦ Q ^ 2 * (β * cutSum m e v l i U ^ 2) ^ 2 := by
    funext U
    rw [heq,mul_pow,show (4 : ℕ) = 2 * 2 from rfl,pow_mul,Real.sq_sqrt hq.le]
    ring
  rw [← ymExpect4D_const_mul,hf,ymExpect4D_const_mul]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg Q)

end Paths

variable {M m s t : ℕ} [NeZero M] {β : ℝ}

def residual (M : ℕ) [NeZero M] (β : ℝ) (x : SiteZ4) : ℝ :=
  β ^ 2 * cubeCubeCov G₂ χ β (0 : Site4D (cube4 M)) (atSite 0 x) - pairKernel x

/-- The enclosing radius is shared by all separations. -/
theorem inner_bound (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β)
    {x : SiteZ4} (hx : 4 * s + 3 ≤ infNormZ4 x) (ht : 2 * (infNormZ4 x + 1) ≤ t) :
    (t : ℝ) ^ 4 * ((s : ℝ) ^ 8 * |residual M β x|) ≤ (s : ℝ) ^ 4 * |pairPrice| := by
  have h : ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * |residual M β x| ≤ |pairPrice| :=
    (all_pairs he hm hs hx ht hM hb).trans (le_abs_self _)
  calc
    _ = (s : ℝ) ^ 4 * (((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * |residual M β x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- Finite cell integrals of either sign, with repetitions of displacements. -/
theorem signed_sum {ι : Type*} (u : Finset ι) (w : ι → ℝ) (x : ι → SiteZ4)
    (he : M = 2 * m) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β)
    (hx : ∀ i ∈ u, 4 * s + 3 ≤ infNormZ4 (x i))
    (ht : ∀ i ∈ u, 2 * (infNormZ4 (x i) + 1) ≤ t) :
    (t : ℝ) ^ 4 * ((s : ℝ) ^ 8 * |∑ i ∈ u, w i * residual M β (x i)|) ≤
      (s : ℝ) ^ 4 * |pairPrice| * ∑ i ∈ u, |w i| := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.abs_sum_le_sum_abs _ _) (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 8))
    (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ 4)).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [abs_mul]
  have h := inner_bound he hm hs hM hb (hx i hi) (ht i hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (abs_nonneg (w i)))
  exact le_of_eq (by ring)

/-- The fourth-power budgets add geometrically, with no factor counting the annuli. -/
theorem dyadic_cost (B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    15 * ∑ j ∈ Finset.range (n + 1), B * ((2 : ℝ) ^ j) ^ 4 ≤
      16 * (B * ((2 : ℝ) ^ n) ^ 4) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ (2 : ℝ) n]
    linear_combination ih

/-- All directions, with a threshold and enlargement independent of the torus and coupling. -/
theorem inner_law {ε : ℝ} (hε : 0 < ε) :
    ∃ S A : ℕ, ∀ {M m s t : ℕ} [NeZero M] {β : ℝ}, M = 2 * m → 2 ≤ m →
      S ≤ s → A * s ≤ t → 16 * t ^ 4 ≤ M → (t : ℝ) ^ 40 ≤ β → ∀ {x : SiteZ4},
      4 * s + 3 ≤ infNormZ4 x → infNormZ4 x ≤ 32 * s →
      |normSq x ^ 4 * (β ^ 2 * cubeCubeCov G₂ χ β
        (0 : Site4D (cube4 M)) (atSite 0 x)) - 1 / (16 * π ^ 4)| ≤ ε := by
  have hk := (Metric.tendsto_nhds.mp tendsto_pairKernel) (ε / 2) (half_pos hε)
  rw [Filter.eventually_cofinite] at hk
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ x ∈ hk.toFinset, infNormZ4 x ≤ K :=
    ⟨hk.toFinset.sup infNormZ4, fun x hx ↦ Finset.le_sup hx⟩
  obtain ⟨A, hA⟩ := exists_nat_gt ((4096 : ℝ) ^ 4 * |pairPrice| / (ε / 2))
  refine ⟨K + 1, max 66 A, ?_⟩
  intro M m s t _ β he hm hS hat hM hb x hx hx'
  have hs : 1 ≤ s := by omega
  have ht := (Nat.mul_le_mul_right s (le_max_left 66 A)).trans hat
  have ht' : 2 * (infNormZ4 x + 1) ≤ t := by omega
  have ht0 : 0 < t := by omega
  have hlim : dist (normSq x ^ 4 * pairKernel x) (1 / (16 * π ^ 4)) < ε / 2 := by
    by_contra hcon
    have := hK x (hk.mem_toFinset.mpr hcon)
    omega
  rw [Real.dist_eq] at hlim
  have hscale : (A : ℝ) * s ≤ t := by
    exact_mod_cast (Nat.mul_le_mul_right s (le_max_right 66 A)).trans hat
  have ha : 0 < A := by
    have hz : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
    exact_mod_cast hz
  have ha' : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
  have hprice : (4096 : ℝ) ^ 4 * |pairPrice| ≤ (ε / 2) * (A : ℝ) ^ 4 := by
    have h := (div_lt_iff₀ (half_pos hε)).mp hA
    exact h.le.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ ha' (by decide : 4 ≠ 0))
      (half_pos hε).le).trans_eq (mul_comm _ _))
  have hq : normSq x ≤ 4096 * (s : ℝ) ^ 2 := by
    have hcast : (infNormZ4 x : ℝ) ≤ 32 * (s : ℝ) := by exact_mod_cast hx'
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2
    nlinarith only [hsq, normSq_le x]
  have hq4 : normSq x ^ 4 ≤ 4096 ^ 4 * (s : ℝ) ^ 8 := by
    refine (pow_le_pow_left₀ (normSq_nonneg x) hq 4).trans_eq ?_
    ring
  have hres : normSq x ^ 4 * |residual M β x| ≤ ε / 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (t : ℝ) ^ 4)
    calc
      _ ≤ (t : ℝ) ^ 4 * ((4096 ^ 4 * (s : ℝ) ^ 8) * |residual M β x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq4 (abs_nonneg _)) (by positivity)
      _ = 4096 ^ 4 * ((t : ℝ) ^ 4 * ((s : ℝ) ^ 8 * |residual M β x|)) := by ring
      _ ≤ 4096 ^ 4 * ((s : ℝ) ^ 4 * |pairPrice|) :=
        mul_le_mul_of_nonneg_left (inner_bound he hm hs hM hb hx ht') (by norm_num)
      _ = (4096 ^ 4 * |pairPrice|) * (s : ℝ) ^ 4 := by ring
      _ ≤ (ε / 2 * (A : ℝ) ^ 4) * (s : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hprice (by positivity)
      _ = ((A : ℝ) * s) ^ 4 * (ε / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale 4)
        (half_pos hε).le
  have hres' : |normSq x ^ 4 * residual M β x| ≤ ε / 2 := by
    rwa [abs_mul, abs_of_nonneg (pow_nonneg (normSq_nonneg x) 4)]
  have htri := (abs_add_le (normSq x ^ 4 * residual M β x)
    (normSq x ^ 4 * pairKernel x - 1 / (16 * π ^ 4))).trans (add_le_add hres' hlim.le)
  unfold residual at htri
  rw [add_halves] at htri
  convert htri using 2
  ring

/-! ## Finite differences in the second mirror -/

/-- Discrete convexity propagates an initial lower bound on a finite interval. -/
theorem convex_steps (f : ℕ → ℝ) (H : ℕ) (hz : 0 ≤ f 0) (ho : f 0 ≤ f 1)
    (hs : ∀ n : ℕ, n + 2 ≤ H → 0 ≤ f (n + 2) - 2 * f (n + 1) + f n) :
    ∀ n : ℕ, n ≤ H → 0 ≤ f n := by
  have hd (n : ℕ) (hn : n + 1 ≤ H) : f n ≤ f (n + 1) := by
    induction n with
    | zero => exact ho
    | succ n ih =>
      have hu := ih (by omega)
      have hv := hs n (by omega)
      change f (n + 1) ≤ f (n + 2)
      linarith only [hu, hv]
  intro n hn
  induction n with
  | zero => exact hz
  | succ n ih => exact (ih (by omega)).trans (hd n hn)

/-- S(n) is the symmetric second increment of the diagonal covariance at radius n,
b is S(1), and B(n) is the sum of the two unit curvatures at offsets ±n.
A fourth-difference lower bound of -ε controls b. -/
theorem mirror_curvature (S B : ℕ → ℝ) (b ε M₀ : ℝ) (H : ℕ)
    (hz : S 0 = 0) (ho : S 1 = b) (hu : S H ≤ 4 * M₀)
    (hb : B 0 = 2 * b) (hb' : 2 * b - ε ≤ B 1)
    (hs : ∀ n : ℕ, n + 2 ≤ H → S (n + 2) - 2 * S (n + 1) + S n = B (n + 1))
    (hc : ∀ n : ℕ, n + 2 ≤ H → -2 * ε ≤ B (n + 2) - 2 * B (n + 1) + B n) :
    (H : ℝ) ^ 2 * (b - ε * ((H : ℝ) ^ 2 - 1) / 12) ≤ 4 * M₀ := by
  have lower := convex_steps (fun n ↦ B n - 2 * b + ε * (n : ℝ) ^ 2) H
    (by simp [hb]) (by simp only [hb, Nat.cast_zero, Nat.cast_one]; linear_combination hb')
    (by
      intro n hn
      push_cast
      linear_combination hc n hn)
  have bound := convex_steps
    (fun n ↦ S n - b * (n : ℝ) ^ 2 + ε * ((n : ℝ) ^ 4 - (n : ℝ) ^ 2) / 12) H
    (by simp [hz]) (by simp [hz, ho])
    (by
      intro n hn
      have h := lower (n + 1) (by omega)
      push_cast at h ⊢
      linear_combination h - hs n hn) H le_rfl
  linear_combination bound + hu

/-- Loss for a positive normalized average in a common space of reflected states. -/
theorem smear_floor {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : Finset ι) (w d : ι → ℝ) (v : V) (X : ι → V)
    (hw : ∀ i ∈ u, 0 ≤ w i) (hm : ∑ i ∈ u, w i = 1)
    (hd : ∀ i ∈ u, ‖X i - v‖ ≤ d i) :
    ‖v‖ - ∑ i ∈ u, w i * d i ≤ ‖∑ i ∈ u, w i • X i‖ := by
  have he : ∑ i ∈ u, w i • (X i - v) = (∑ i ∈ u, w i • X i) - v := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hm, one_smul]
  have h : ‖(∑ i ∈ u, w i • X i) - v‖ ≤ ∑ i ∈ u, w i * d i := by
    rw [← he]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hd i hi) (hw i hi)
  rw [norm_sub_rev] at h
  have hn := (norm_sub_norm_le v _).trans h
  linarith only [hn]

end
end Aperanton.WilsonCubePairsAcrossTheFortiethRootWindowAndTheirDilationLoss4D
