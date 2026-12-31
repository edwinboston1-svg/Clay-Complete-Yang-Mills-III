/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D

/-!
# Relative Wilson pair steps across a growing number of physical rungs

Use the same two spacetime points at each level. The fields, both cell indices,
the spacing, the full expectation and the running pseudoscalar correction are
kept in the identity. Summing the absolute increments of the scaled quantities
first supplies the denominator for the relative estimate.
-/

namespace Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open scoped Real
open Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (pseudoPair stressPair PairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D (schedule_step)

set_option autoImplicit false
noncomputable section

theorem decay_limit : Tendsto decay atTop (𝓝 0) := by
  unfold decay
  simpa only [one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem radii_sum {w : ℕ} (hw : 0 < w) (k : ℕ) :
    ∑ i ∈ Finset.range k, decay (radius w i) ≤ 4 * decay (128*w) := by
  apply mask_cost hw (by positivity) (Finset.Subset.refl _)
  intro i _
  exact Nat.mul_le_mul_left 128 (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i))

theorem physical_change {U V F G A B B' γ δ c L : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hf : U = -(A * B * F)) (hg : V = -(A * B' * G)) (hγ : γ * B' = B)
    (hd : 0 ≤ δ) (hl : 0 ≤ L) (h₀ : 0 ≤ γ) (h₁ : 1 - δ ≤ γ) (h₂ : γ ≤ 1)
    (hc : 0 < c) (hu : c ≤ U) (hv : |V - U| ≤ L * δ) :
    F < 0 ∧ |G-F| ≤ (L/c+1)*δ*|F| := by
  have hp := mul_pos ha hb
  have hU := hc.trans_le hu
  have hn : F < 0 := neg_of_mul_neg_right (by linarith only [hf,hU] : A*B*F < 0) hp.le
  have hx : |γ*V-U| ≤ L*δ + δ*U := by
    rw [show γ*V-U = γ*(V-U) + (γ-1)*U by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg h₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans hv
    · rw [abs_mul, abs_of_nonpos (by linarith : γ-1 ≤ 0), abs_of_pos hU]
      exact mul_le_mul_of_nonneg_right (by linarith) hU.le
  have hy : L*δ + δ*U ≤ (L/c+1)*δ*U := by
    have hL : L ≤ L/c*U := by
      calc
        _ = L/c*c := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hL hd]
  have hz := hx.trans hy
  rw [show γ*V-U = -(A*B*(G-F)) by rw [hf,hg,← hγ]; ring, abs_neg, abs_mul, abs_of_pos hp] at hz
  refine ⟨hn, le_of_mul_le_mul_left (hz.trans_eq ?_) hp⟩
  rw [abs_of_neg hn,hf]
  ring

def physical (o : Channel) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ) :=
  match o with
  | .pseudo => pseudoPair ℓ M K β
  | .stress => stressPair ℓ M K β

def correction (o : Channel) (β : ℝ) : ℝ :=
  match o with
  | .pseudo => β^2
  | .stress => 1

variable {M : ℕ} [NeZero M]

def scaled (o : Channel) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (x : SpacetimeN 2) (r m : ℕ) :=
  let a := twoLoopSpacing ℓ M m
  (r:ℝ)^8 * signal o (β m) (idxSite (cube4 (twoLoopTorusSide M K m)) (cellIdx a 2 x 0))
    (cellGap a x)

theorem scaled_eq (o : Channel) {ℓ : ℝ} (hℓ : 0 < ℓ) (K : ℕ → ℕ)
    (β : ℕ → ℝ) (x : SpacetimeN 2) (r m : ℕ) :
    scaled o ℓ M K β x r m =
      -(((r:ℝ) * twoLoopSpacing ℓ M m)^8 * correction o (β m) * physical o ℓ M K β m x) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 m
  have hc : ((r:ℝ)*twoLoopSpacing ℓ M m)^8 * (twoLoopSpacing ℓ M m)⁻¹^8 = (r:ℝ)^8 := by
    rw [← mul_pow, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  cases o <;>
    simp only [scaled,signal,mark,physical,pseudoPair,stressPair,correction,idxSite_one_eq] <;>
    rw [← hc] <;> ring

def prefixFits (side : ℕ → ℕ) (β : ℕ → ℝ) (j w d : ℕ) : Prop :=
  ∀ i ≤ d, fits (side (j+i)) (β (j+i)) (radius w i)

theorem prefix_control {w d : ℕ} (hw : 0 < w) (o : Channel) {v p : ℕ → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hc : (1 + 4 * (K + 2)) * decay (128 * w) ≤ base o)
    (hl : 2 * base o ≤ p 0)
    (hv : ∀ i ≤ d, |v i - p i| ≤ decay (radius w i))
    (hp : ∀ i < d, |p (i + 1) - p i| ≤ K * decay (radius w i)) :
    (∀ i ≤ d, base o ≤ v i) ∧
    (∀ i < d, |v (i+1)-v i| ≤ (K+2) * decay (radius w i)) := by
  have H (i : ℕ) (hi : i < d) : |v (i+1)-v i| ≤ (K+2) * decay (radius w i) := by
    have h₁ := abs_le.mp (hv i hi.le)
    have h₂ := abs_le.mp (hp i hi)
    have h₃ := abs_le.mp (hv (i+1) hi)
    have h₄ : decay (radius w (i+1)) ≤ decay (radius w i) := by
      rw [radius_step]
      exact decay_anti (radius_pos hw _) (by omega)
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄]
  refine ⟨?_, H⟩
  intro i hi
  have h₁ : |v i-v 0| ≤ (K+2)*(4 * decay (128*w)) := by
    rw [← Finset.sum_range_sub v i]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k h ↦ H k ((Finset.mem_range.mp h).trans_le hi)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (radii_sum hw i) (by positivity)
  have h₂ := (abs_le.mp (hv 0 (Nat.zero_le _))).1
  rw [show radius w 0 = 128*w by simp [radius]] at h₂
  linarith only [hc,hl,(abs_le.mp h₁).1,h₂]


theorem actual_change {ℓ : ℝ} (hℓ : 0 < ℓ) (K : ℕ → ℕ) (o : Channel)
    {β : ℕ → ℝ} (hβ : ∀ m, 0 < β m)
    {C : ℝ} (hc : 0 ≤ C) {J : ℕ} (hs : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C)
    {m r : ℕ} (hm : J ≤ m) (hr : 0 < r) (hrC : 2 * C ≤ r)
    (hf : fits (twoLoopTorusSide M K (m + 1)) (β (m + 1)) (2 * r))
    (x : SpacetimeN 2) {L : ℝ} (hl : 0 ≤ L)
    (hu : base o ≤ scaled o ℓ M K β x r m)
    (hv : |scaled o ℓ M K β x (2 * r) (m + 1) - scaled o ℓ M K β x r m| ≤ L * decay r) :
    physical o ℓ M K β m x < 0 ∧
    |physical o ℓ M K β (m+1) x - physical o ℓ M K β m x| ≤
      (L/base o+1)*decay r*|physical o ℓ M K β m x| := by
  have hh := twoLoopSpacing_properties hℓ (NeZero.pos M)
  have h₁ := scaled_eq (M := M) o hℓ K β x r m
  have h₂ := scaled_eq (M := M) o hℓ K β x (2*r) (m+1)
  rw [hh.2.2.1 m,Nat.cast_mul,Nat.cast_ofNat,
    show 2*(r:ℝ)*(twoLoopSpacing ℓ M m / 2) = (r:ℝ)*twoLoopSpacing ℓ M m by ring] at h₂
  have hd := decay_pos hr
  have hd' := drift_price hβ hc hs hm (Nat.lt_succ_self m) (by omega : m+1-m ≤ r) hr hrC
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega : r ≤ 16*(2*r)))
      300).trans hf.2)
  have hp := hh.1 m
  have hb : 0 < correction o (β m) := by
    cases o with
    | pseudo => exact pow_pos (hβ m) 2
    | stress => exact zero_lt_one
  cases o with
  | stress =>
    exact physical_change (γ := 1) (by positivity) hb h₁ h₂ (by simp [correction])
      hd.le hl zero_le_one (by linarith) le_rfl (base_pos _) hu hv
  | pseudo =>
    apply physical_change (γ := (β m / β (m+1))^2) (by positivity) hb h₁ h₂ _ hd.le hl
      (sq_nonneg _) hd'.1 hd'.2 (base_pos _) hu hv
    simp only [correction, ← mul_pow, div_mul_cancel₀ _ (hβ (m+1)).ne']

set_option maxHeartbeats 1400000 in
-- The estimate is uniform in the dependent sides, every prefix, and the complete initial cone.
/-- A relative estimate through every rung of the joint power window. The depth is
quantified after the constants. No lower signal is assumed. -/
theorem growing_steps (o : Channel) {β : ℕ → ℝ} (hβ : ∀ m, 0 < β m)
    {C : ℝ} (hc : 0 ≤ C) {J : ℕ} (hs : ∀ n ≥ J, β n ≤ β (n + 1) ∧ β (n + 1) ≤ β n + C) :
    ∃ T : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {M : ℕ} [NeZero M] (K : ℕ → ℕ)
      (j w d : ℕ), J ≤ j → 0 < w → T ≤ 128*w →
      prefixFits (twoLoopTorusSide M K) β j w d →
      ∀ x : SpacetimeN 2, shell w (cellGap (twoLoopSpacing ℓ M j) x) →
        cone o (cellGap (twoLoopSpacing ℓ M j) x) → ∀ i < d,
          let S := physical o ℓ M K β
          S (j+i) x < 0 ∧ |S (j+i+1) x - S (j+i) x| ≤ D*decay (radius w i)*|S (j+i) x| := by
  obtain ⟨T,hT⟩ := profile_price o
  obtain ⟨L,hL,hlip⟩ := profile_lip o
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C)
  have hp := base_pos o
  have hh := decay_limit.const_mul (1+4*(L+2))
  rw [mul_zero] at hh
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds hp))
  refine ⟨max T (max P B),(L+2)/base o+1,by positivity,?_⟩
  intro ℓ hℓ M _ K j w d hj hw ht hf x h₀ hcone i hi
  let a := twoLoopSpacing ℓ M
  let y (k : ℕ) := cellGap (a (j+k)) x
  let u (k : ℕ) := unitGap (radius w k) (y k)
  let v (k : ℕ) := scaled o ℓ M K β x (radius w k) (j+k)
  let p (k : ℕ) := profile o (u k)
  have ha : ∀ k, a (k+1) = a k / 2 := (twoLoopSpacing_properties hℓ (NeZero.pos M)).2.2.1
  have hr (k : ℕ) : 128*w ≤ radius w k :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^k))
  have hy (k : ℕ) : radius w k + 1 ≤ infNormZ4 (y k) ∧ infNormZ4 (y k) + 1 ≤ 16*radius w k :=
    gaps hw ha h₀ k
  have hu (k : ℕ) : u k ∈ region :=
    unit_mem (radius_pos hw k) (by have := hy k; omega) (by have := hy k; omega)
  have hl : 2*base o ≤ p 0 := profile_lower o (radius_pos hw 0)
    (Nat.le_of_succ_le (hy 0).1) (Nat.le_of_succ_le (hy 0).2) hcone
  have hv (k : ℕ) (hk : k ≤ d) : |v k - p k| ≤ decay (radius w k) :=
    hT (twoLoopTorusSide_even M K (j+k)) (radius_pos hw k) ((by omega : T ≤ 128*w).trans (hr k))
      (hf k hk) (idxSite _ (cellIdx (a (j+k)) 2 x 0)) (y k) (Nat.le_of_succ_le (hy k).1)
      (Nat.le_of_succ_le (hy k).2)
  have hq (k : ℕ) (_hk : k < d) : |p (k+1)-p k| ≤ L*decay (radius w k) := by
    refine (hlip _ (hu (k+1)) _ (hu k)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    unfold u y
    rw [← Nat.add_assoc, ha, radius_step]
    exact unit_step (radius_pos hw k) _ _
  have h := prefix_control hw o hL (hP (128*w) (by omega)).le hl hv hq
  have h₂ := h.2 i hi
  unfold v at h₂
  rw [radius_step, ← Nat.add_assoc] at h₂
  have h₃ := hf (i+1) hi
  rw [radius_step, ← Nat.add_assoc] at h₃
  have hC : 2*C ≤ (radius w i:ℝ) :=
    hB.le.trans (by exact_mod_cast (by have := hr i; omega : B ≤ radius w i))
  exact actual_change hℓ K o hβ hc hs (by omega : J ≤ j+i) (radius_pos hw i) hC h₃ x
    (by positivity : 0 ≤ L+2) (h.1 i hi.le) h₂

end
end Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D
