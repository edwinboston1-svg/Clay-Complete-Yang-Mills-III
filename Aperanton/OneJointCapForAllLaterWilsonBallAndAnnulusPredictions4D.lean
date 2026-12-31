/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheJointExponentialMomentForAdaptivelyChosenWilsonHeadRadii4D
import Aperanton.FarGeometryOneLemmaHmgfHoffB4D
import Aperanton.TheTiedRowTargetOfSU2FromOneExteriorTestPerChannel4D
import Aperanton.ColdWilsonSchedulesFromFiniteWindowsAtArbitraryPositiveSides4D
import Aperanton.IntegratingTheSignedWilsonStarExchange4D
import Aperanton.AUniformInitialIntervalBeforeAnySignedWilsonStarCrossing4D
import Aperanton.ReflectedWilsonCarriesAfterTheGrowingWindow4D

/-!
# One capped exponential on the smallest balls controls all later choices

The cap is on the sum over the tuple, before taking the expectation.
Propagate every affine lower support through the conditional projections.
The iterated square maximal estimate has cost four per centre and no
radius count. The logarithm of the cap is halved once, irrespective of
the number of centres. A physical bound on the input integral is open.
-/

namespace Aperanton.WilsonOneJointCap
noncomputable section

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

open Aperanton.WilsonHeadMaxima
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
  (ballCondExpect_congr_fibre patchBallLinks_eq_of_not_ball)
open Real (exp exp_le_exp exp_pos)

def line (a x : ℝ) : ℝ := exp (a / 2) * (1 + (x - a) / 2)

theorem below {a T x : ℝ} (ha : 0 ≤ a) (ht : a ≤ T)
    (hx : 1 + x / 2 ≤ exp (T / 2)) :
    line a x ≤ exp (min x (2 * T) / 2) := by
  unfold line
  rcases le_total x (2 * T) with hxT | hxT
  · rw [min_eq_left hxT]
    have h : 1 + (x - a) / 2 ≤ exp ((x - a) / 2) :=
      (add_comm _ _).trans_le (Real.add_one_le_exp ((x - a) / 2))
    refine (mul_le_mul_of_nonneg_left h (exp_pos (a / 2)).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [min_eq_right hxT, show 2 * T / 2 = T by ring]
    refine (mul_le_mul_of_nonneg_left (show 1 + (x-a)/2 ≤ exp (T / 2) by linarith)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact exp_le_exp.mpr (by linarith)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "S" => Site4D (cube4 M)
variable {s : G → ℝ} {β : ℝ} {b d : ℕ} {J : Type} [Fintype J]

theorem one_step (hs : Continuous s) (β : ℝ) (z : S) (hr : b ≤ d)
    {f H : Ω → ℝ} (hf : Continuous f) (hH : Continuous H)
    (a C : ℝ) (U : Ω)
    (h : ∀ V : Ω, (∀ e, ¬ ballLinkPred M d z e → V e = U e) →
      line a (|ballCondExpect G s β M b z f V| + C) ≤ H V) :
    line a (|ballCondExpect G s β M d z f U| + C) ≤ ballCondExpect G s β M d z H U := by
  let q := ballCondExpect G s β M b z f
  have hq := (continuous_ballCondExpect G hs β M b z hf).2
  let A := exp (a/2) * (1 + (C-a)/2)
  let B := exp (a/2) / 2
  have hB : 0 ≤ B := by unfold B; positivity
  let F := fun V ↦ A + B * |q V|
  have hF : Continuous F := continuous_const.add (continuous_const.mul hq.abs)
  have he : ∀ x, A + B * x = line a (x + C) := by
    intro x
    unfold line A B
    ring
  have hx : ballCondExpect G s β M d z F U ≤ ballCondExpect G s β M d z H U := by
    let K := fun V ↦ min (F V) (H V)
    have eq : ballCondExpect G s β M d z F U = ballCondExpect G s β M d z K U := by
      apply ballCondExpect_congr_fibre
      intro y
      unfold K
      refine (min_eq_left ?_).symm
      unfold F
      rw [he]
      exact h _ (fun e hh ↦ patchBallLinks_eq_of_not_ball z y U hh)
    rw [eq]
    exact ballCondExpect_mono G hs β z (hF.min hH) hH (fun _ ↦ min_le_right _ _) U
  unfold F q at hx
  rw [ballCondExpect_affine G hs β z hq.abs A B U] at hx
  have hh := abs_ballCondExpect_le_ballCondExpect_abs G hs β (r := d) z hq U
  rw [ballCondExpect_tower G hs β hr z hf] at hh
  rw [← he]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hh hB) A).trans hx

/-- Put any desired coefficients, signs and centering into the fields f. -/
def total (s : G → ℝ) (β : ℝ) (z : J → S) (f : J → Ω → ℝ) (r : J → ℕ) (U : Ω) : ℝ :=
  ∑ i, |ballCondExpect G s β M (r i) (z i) (f i) U|


theorem on_subset (hs : Continuous s) (β : ℝ) (z : J → S) (f : J → Ω → ℝ)
    (hf : ∀ i, Continuous (f i)) (b d : ℕ)
    (hl : ∀ i (U V : Ω), (∀ e, ballLinkPred M b (z i) e → U e = V e) → f i U = f i V)
    (hsep : ∀ i j, i ≠ j → 2 * (b + d) + 1 < torusInfDist M (z i) (z j))
    (F : Ω → ℝ) (hF : Continuous F) (T : ℝ)
    (h0 : ∀ U a, 0 ≤ a → a ≤ T → line a (total s β z f (fun _ ↦ b) U) ≤ F U)
    (I : Finset J) :
    ∃ B : Ω → ℝ, Continuous B ∧
      ymExpect4D G s β (cube4 M) (fun U ↦ B U ^ 2) ≤
        4 ^ I.card * ymExpect4D G s β (cube4 M) (fun U ↦ F U ^ 2) ∧
      ∀ r : J → ℕ, (∀ i ∈ I, b ≤ r i ∧ r i < b + d) → (∀ i ∉ I, r i = b) →
        ∀ U a, 0 ≤ a → a ≤ T → line a (total s β z f r U) ≤ B U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨F, hF, by simp, fun r _ hr ↦ ?_⟩
    rw [show r = fun _ ↦ b from funext fun i ↦ hr i (Finset.notMem_empty _)]
    exact h0
  | @insert i I hi ih =>
    obtain ⟨H, hc, he, hu⟩ := ih
    refine ⟨peak s β (z i) H b d, peak_cont hs β (z i) hc b d, ?_, ?_⟩
    · have h := peak_square hs β (z i) hc (continuous_const (y := (1 : ℝ)))
        (fun _ ↦ zero_le_one) b d (fun _ _ _ ↦ rfl)
      simp only [one_mul] at h
      rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left he (by norm_num))
    intro r hr hrest U a ha ht
    let r' := Function.update r i b
    have hri := hr i (Finset.mem_insert_self i I)
    have h1 : ∀ j ∈ I, b ≤ r' j ∧ r' j < b + d := by
      intro j hj
      have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
      rw [show r' j = r j from Function.update_of_ne hji _ _]
      exact hr j (Finset.mem_insert_of_mem hj)
    have h2 : ∀ j ∉ I, r' j = b := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Function.update_self _ _ _
      rw [show r' j = r j from Function.update_of_ne hji _ _]
      exact hrest j (by simp [hji, hj])
    let C := ∑ j ∈ Finset.univ.erase i, |ballCondExpect G s β M (r j) (z j) (f j) U|
    refine le_trans ?_ (peak_upper s β (z i) H hri.1 hri.2 U)
    unfold total
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine one_step hs β (z i) hri.1 (hf i) hc a C U ?_
    intro V hV
    refine le_trans (le_of_eq ?_) (hu r' h1 h2 V a ha ht)
    unfold total
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [show r' i = b from Function.update_self _ _ _]
    unfold C
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji := (Finset.mem_erase.mp hj).1
    rw [show r' j = r j from Function.update_of_ne hji _ _]
    have hb : b ≤ r j ∧ r j < b + d := by
      by_cases hm : j ∈ insert i I
      · exact hr j hm
      · rw [hrest j hm]
        omega
    have heq : ballCondExpect G s β M (r j) (z j) (f j) V =
        ballCondExpect G s β M (r j) (z j) (f j) U := by
      refine ballCondExpect_congr_collar G s β (z j)
        (fun X Y hh ↦ hl j X Y fun e he ↦ hh e (ballLinkPred_mono hb.1 (z j) he)) ?_
      have hd := hsep i j (Ne.symm hji)
      exact separated (b := r j + 2) (y := z j) (by omega) hV
    exact congrArg (fun t : ℝ ↦ |t|) heq.symm

/-- One continuous majorant for the whole family of later projections.
The two caps on the logarithm are 2T at input and T at output. -/
theorem all_balls (hs : Continuous s) (β : ℝ) (z : J → S) (f : J → Ω → ℝ)
    (hf : ∀ i, Continuous (f i)) (b d : ℕ)
    (hl : ∀ i (U V : Ω), (∀ e, ballLinkPred M b (z i) e → U e = V e) → f i U = f i V)
    (hsep : ∀ i j, i ≠ j → 2 * (b + d) + 1 < torusInfDist M (z i) (z j))
    {T : ℝ} (ht : 0 ≤ T)
    (hsize : ∀ U, 1 + total s β z f (fun _ ↦ b) U / 2 ≤ exp (T / 2)) :
    ∃ B : Ω → ℝ, Continuous B ∧ (∀ U, 0 ≤ B U) ∧
      ymExpect4D G s β (cube4 M) B ≤
        4 ^ Fintype.card J * ymExpect4D G s β (cube4 M)
          (fun U ↦ exp (min (total s β z f (fun _ ↦ b) U) (2 * T))) ∧
      ∀ U (r : J → ℕ), (∀ i, b ≤ r i ∧ r i < b + d) →
        exp (min (total s β z f r U) T) ≤ B U := by
  let X := total s β z f (fun _ ↦ b)
  let F := fun U ↦ exp (min (X U) (2 * T) / 2)
  have hx : Continuous X :=
    continuous_finsetSum _ fun i _ ↦ (continuous_ballCondExpect G hs β M b (z i) (hf i)).2.abs
  have hF : Continuous F := Real.continuous_exp.comp ((hx.min continuous_const).div_const _)
  obtain ⟨H, hc, he, hu⟩ := on_subset hs β z f hf b d hl hsep F hF T
    (fun U _ ha ha' ↦ below ha ha' (hsize U)) Finset.univ
  refine ⟨fun U ↦ H U ^ 2, hc.pow 2, fun _ ↦ sq_nonneg _, ?_, ?_⟩
  · have eq : (fun U ↦ F U ^ 2) = fun U ↦ exp (min (X U) (2 * T)) := by
      funext U
      unfold F
      rw [sq, ← Real.exp_add, add_halves]
    rw [eq, Finset.card_univ] at he
    exact he
  intro U r hr
  let x := total s β z f r U
  let a := min x T
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := hu r (fun i _ ↦ hr i) (fun i hi ↦ (hi (Finset.mem_univ _)).elim)
    U a (le_min hx0 ht) (min_le_right _ _)
  have hx' : exp (a / 2) ≤ H U := by
    refine le_trans ?_ h
    exact le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (by norm_num)))
  have heq : exp (a / 2) ^ 2 = exp a := by rw [sq, ← Real.exp_add, add_halves]
  exact heq.symm.trans_le (pow_le_pow_left₀ (exp_pos _).le hx' 2)


open Aperanton.WilsonLastCrossing (mass restrict_const restrict_mono restrict_total)

theorem choose_radius (hs : Continuous s) (β : ℝ) (z : S) (ψ : S → Ω → ℝ)
    (hf : Continuous (ψ z)) (l : ℝ) (hl : 0 ≤ l) {R : ℕ} (hr : 1 ≤ R) (U : Ω) :
    ∃ r, R ≤ r ∧ r < 2 * R ∧
      l * |annulusCondCentred G s β M R ψ z U| ≤
        |ballCondExpect G s β M r z (fun V ↦ l * (ψ z V - fieldMean s β (cube4 M) ψ)) U| := by
  let c := fieldMean s β (cube4 M) ψ
  let X := fun j : Fin R ↦ ballCondExpect G s β M (R + j.val) z (ψ z) U - c
  have : NeZero R := ⟨by omega⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |X j|) Finset.univ_nonempty
  refine ⟨R + i.val, by omega, by omega, ?_⟩
  have he : (fun V ↦ l * (ψ z V - c)) = fun V ↦ -(l*c) + l * ψ z V := by
    funext V
    ring
  change _ ≤ |ballCondExpect G s β M _ z (fun V ↦ l * (ψ z V - c)) U|
  rw [he, ballCondExpect_affine G hs β z hf]
  have hq : -(l*c) + l * ballCondExpect G s β M (R + i.val) z (ψ z) U = l * X i := by
    unfold X
    ring
  rw [hq, abs_mul, abs_of_nonneg hl]
  have hp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R from hr)
  refine mul_le_mul_of_nonneg_left ?_ hl
  change |1 / (R : ℝ) * ∑ j, X j| ≤ _
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (one_div_pos.mpr hp).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ |X i|) hi)
    (one_div_pos.mpr hp).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- An ordinary measurable event works even for a choice of a different
annulus at each centre after the whole field has been seen. The input
uses just one joint capped integral on the smallest balls. -/
theorem all_annuli (hs : Continuous s) (β : ℝ) (z : J → S)
    (ψ : J → S → Ω → ℝ) (l : J → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hf : ∀ i, Continuous (ψ i (z i))) (b d : ℕ)
    (hloc : ∀ i (U V : Ω), (∀ e, ballLinkPred M b (z i) e → U e = V e) →
      ψ i (z i) U = ψ i (z i) V)
    (hsep : ∀ i j, i ≠ j → 2 * (b + d) + 1 < torusInfDist M (z i) (z j))
    {T D : ℝ} (ht : 0 ≤ T) :
    let f := fun i U ↦ l i * (ψ i (z i) U - fieldMean s β (cube4 M) (ψ i))
    let X := total s β z f (fun _ ↦ b)
    (∀ U, 1 + X U / 2 ≤ exp (T / 2)) →
    ymExpect4D G s β (cube4 M) (fun U ↦ exp (min (X U) (2*T))) ≤ D →
    ∃ (E : Set Ω) (B : Ω → ℝ), MeasurableSet E ∧ Continuous B ∧ (∀ U, 0 ≤ B U) ∧
      ymExpect4D G s β (cube4 M) B ≤ 4 ^ Fintype.card J * D ∧
      mass s β Eᶜ ≤ 4 ^ Fintype.card J * D * exp (-T) ∧
      ∀ U ∈ E, ∀ R : J → ℕ, (∀ i, 1 ≤ R i ∧ b ≤ R i ∧ 2 * R i ≤ b + d) →
        exp (∑ i, l i * |annulusCondCentred G s β M (R i) (ψ i) (z i) U|) ≤ B U := by
  intro f X hsize hcost
  have hc : ∀ i, Continuous (f i) :=
    fun i ↦ continuous_const.mul ((hf i).sub continuous_const)
  obtain ⟨B, hB, h0, he, hu⟩ := all_balls hs β z f hc b d
    (fun i U V h ↦ by unfold f; rw [hloc i U V h]) hsep ht hsize
  let E := {U | B U < exp T}
  have hE : MeasurableSet E := (isOpen_lt hB continuous_const).measurableSet
  have hd := he.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  refine ⟨E, B, hE, hB, h0, hd, ?_, ?_⟩
  · have hc' := restrict_mono hs β hE.compl hE.compl (Set.Subset.refl _)
      (continuous_const (y := exp T)) hB (fun U _ ↦ h0 U)
      (fun U h ↦ le_of_not_gt (show ¬ B U < exp T from h))
    rw [restrict_const] at hc'
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    exact hc'.trans ((restrict_total hs β hE.compl hB h0).trans hd)
  intro U hU R hR
  choose r hr hhi hcharge using fun i ↦ choose_radius hs β (z i) (ψ i) (hf i)
    (l i) (hl i) (hR i).1 U
  have hq := hu U r fun i ↦ ⟨(hR i).2.1.trans (hr i), (hhi i).trans_le (hR i).2.2⟩
  have hlt := Real.exp_lt_exp.mp (hq.trans_lt (show B U < exp T from hU))
  have hh : total s β z f r U < T := lt_of_not_ge fun hn ↦
    (not_le.mpr hlt) (le_min hn le_rfl)
  rw [min_eq_left hh.le] at hq
  exact (exp_le_exp.mpr (Finset.sum_le_sum (fun i _ ↦ hcharge i))).trans hq

end
end Aperanton.WilsonOneJointCap

namespace Aperanton.WilsonOneJointCap
noncomputable section
open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonLastCrossing
open Aperanton.Peristrophe (shiftConfig ymExpect4D_shiftConfig)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.PairOfARawChannelOfATower4D (tendsto_level_mul_twoLoopSpacing)
open Aperanton.SubExpMGFFourLayerMasterWeld4D
  (const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually)


open Real (exp exp_le_exp)
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- One ordinary capped integral on unaveraged predictions. The cost
D and the exponent γ precede the tuple, separation and level. -/
def JointCap (s : G → ℝ) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (p : FullChannelIdx4D → ℕ)
    (ψ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) : Prop :=
  ∃ (γ D u : ℝ) (c : FullChannelIdx4D → ℝ), 0 < γ ∧ 1 ≤ D ∧ 0 < u ∧ (∀ α, 0 < c α) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ (α : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ u →
      ∀ᶠ m : ℕ in atTop, ∀ z : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
        (∀ i j : Fin n, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m *
          (torusInfDist (twoLoopTorusSide M₁ K m) (z i) (z j) : ℝ)) →
        let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
        let f := fun i U ↦ (c (α i))⁻¹ * (R : ℝ) ^ p (α i) *
          (ψ (α i) m (z i) U - fieldMean s (β m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ (α i) m))
        ymExpect4D G s (β m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ exp (min (total s (β m) z f (fun _ ↦ R) U) (2 * (γ * R)))) ≤ D ^ n

/-- Elementary size slack for the upper supporting lines, including n. -/
theorem room {γ δ a R x : ℝ} (hg : 0 < γ) (hd : 0 < δ) (ha : 0 < a)
    (hl : δ / (24 * a) ≤ R) (n : ℕ)
    (hn : 1 + n ≤ exp (γ * δ / 144 / a))
    (hx : x ≤ n * (exp (γ * δ / 144 / a) * (2 * exp (γ * δ / 144 / a)))) :
    1 + x / 2 ≤ exp (γ * R / 2) := by
  let v := γ * δ / 144 / a
  have hv : 0 ≤ v := by unfold v; positivity
  have hp : 1 ≤ exp v := Real.one_le_exp_iff.mpr hv
  have hq : 1 ≤ exp v * exp v := one_le_mul_of_one_le_of_one_le hp hp
  have hvr : 3 * v ≤ γ * R / 2 := by
    have hh := mul_le_mul_of_nonneg_left hl hg.le
    unfold v
    rw [show 3 * (γ * δ / 144 / a) = γ * (δ / (24 * a)) / 2 by ring]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  calc
    1 + x / 2 ≤ (1 + n) * (exp v * exp v) := by
      change x ≤ n * (exp v * (2 * exp v)) at hx
      linarith only [hx, hq]
    _ ≤ exp v * (exp v * exp v) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = exp (3 * v) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr hvr

theorem term_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M]
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hf : ∀ z, Continuous (ψ z))
    (hshift : ∀ x v U, ψ (x + v) (shiftConfig v U) = ψ x U)
    (R : ℕ) (z : Site4D (cube4 M)) {l A : ℝ} (hl : 0 ≤ l)
    (hu : l ≤ A) (hv : siteZeroSupNorm ψ ≤ A) (U : Link4D (cube4 M) → G) :
    |ballCondExpect G s β M R z
      (fun W ↦ l * (ψ z W - fieldMean s β (cube4 M) ψ)) U| ≤ A * (2 * A) := by
  have hsup := siteZeroSupNorm_laws ψ (hf 0)
  have hm := Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β (cube4 M) (hf 0) hsup.2.1
  refine abs_ballCondExpect_le G hs β M R z
    (continuous_const.mul ((hf z).sub continuous_const)) ?_ U
  intro W
  have h0 := hshift z (-z) W
  rw [add_neg_cancel] at h0
  have hz : |ψ z W| ≤ A := (congrArg (fun x : ℝ ↦ |x|) h0.symm).trans_le
    ((hsup.2.1 _).trans hv)
  change |l * (ψ z W - fieldMean s β (cube4 M) ψ)| ≤ _
  rw [abs_mul, abs_of_nonneg hl]
  exact mul_le_mul hu ((abs_sub _ _).trans ((add_le_add hz (hm.trans hv)).trans_eq
    (two_mul _).symm)) (abs_nonneg _) (hl.trans hu)

/-- The cap condition feeds the joint annulus hypothesis on the same
renormalized raw fields. Exponential headroom follows from the trace
limit and polynomial multipliers. -/
theorem tower_of_cap [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F : FaithfulGaugeCarrier G L.repDim)
    {d : ℕ} (F' : FaithfulGaugeCarrier G d) {ℓ z₀ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (b : ℝ) (e : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p : FullChannelIdx4D → ℕ)
    (hZ : Tendsto T.Z_trace_mix atTop (𝓝 z₀))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d
      (twoLoopSpacing ℓ M₁) T)
    (htest : JointCap F.wilsonPlaq ℓ M₁ K (twoLoopBetaSchedule G L b e) p
      (idcRawField L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p)) :
    AnnulusBoundOfTheTowerAtScheduleHyp L F F' ℓ M₁ b e K T p := by
  obtain ⟨γ, D, u, c, hγ, hD, hu, hc, h⟩ := htest
  refine ⟨γ, 4 * D, u, fun _ ↦ 1, c, hγ, by linarith, hu, fun α ↦ (hc α).le, ?_⟩
  intro n hn α δ hδ hδu
  have hd : 0 < D := by linarith
  refine ⟨(4 * D) ^ n, by positivity, ?_⟩
  let β := twoLoopBetaSchedule G L b e
  let ψ := idcRawField L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p
  let laws := idcRawField_laws L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hp : 0 < γ * δ / 144 := by positivity
  have hlim : ∀ᶠ m : ℕ in atTop,
      16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ M₁ m ≤ δ :=
    (tendsto_level_mul_twoLoopSpacing hℓ M₁).eventually (Iic_mem_nhds hδ)
  have hsup := Filter.eventually_all.mpr fun i : Fin n ↦
    idcRawField_subExp_of_polyBoundedMultipliers L F' hℓ M₁ b e K T hZ hpoly p (α i) hp
  have hscale := Filter.eventually_all.mpr fun i : Fin n ↦
    const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      ((c (α i))⁻¹ * (δ / 16) ^ p (α i)) (p (α i)) hp
  filter_upwards [h n hn α hδ hδu, hlim, hsup, hscale,
    const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      (1 + n) 0 hp] with m hm hsm hfm hlm hnm z hz
  let a := twoLoopSpacing ℓ M₁ m
  let R := uvAnnulusRadius δ a
  have ha : 0 < a := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m
  obtain ⟨hr, hmr, hhi, hlo, _, hsep⟩ := uvAnnulusRadius_bounds ha hδ hsm
  have hr0 : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hru : (R : ℝ) ≤ δ / 16 * a⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha]
    exact hhi
  let l := fun i ↦ (c (α i))⁻¹ * (R : ℝ) ^ p (α i)
  have hl : ∀ i, 0 ≤ l i := fun i ↦
    mul_nonneg (inv_pos.mpr (hc _)).le (pow_nonneg hr0.le _)
  let f := fun i U ↦ l i * (ψ (α i) m (z i) U -
    fieldMean F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ (α i) m))
  have hsize : ∀ U, 1 + total F.wilsonPlaq (β m) z f (fun _ ↦ R) U / 2 ≤
      exp (γ * R / 2) := by
    intro U
    rw [pow_zero, mul_one] at hnm
    refine room hγ hδ ha hlo n hnm ?_
    unfold total
    refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ ↦
      exp (γ * δ / 144 / a) * (2 * exp (γ * δ / 144 / a))) ?_).trans_eq ?_
    · intro i _
      refine term_le hs (β m) (laws (α i) m).1 (laws (α i) m).2.1 R (z i)
        (hl i) ?_ (hfm i) U
      unfold l
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hru _)
        (inv_pos.mpr (hc _)).le).trans ?_
      rw [mul_pow, ← mul_assoc]
      exact hlm i
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨E, B, hE, hB, hB0, he, hb, ht⟩ :=
    all_annuli hs (β m) z (fun i ↦ ψ (α i) m) l hl
      (fun i ↦ (laws (α i) m).1 _) R R
      (fun i U V he ↦ (laws (α i) m).2.2 (z i) U V fun e' hh ↦
        he e' ((siteNear4D_imp_torusInfDist_le hh).trans hmr))
      (fun i j hij ↦ by
        have hdist : 4 * R + 3 ≤ torusInfDist _ (z i) (z j) := hsep (hz i j hij)
        omega)
      (mul_nonneg hγ.le hr0.le) hsize (hm z hz)
  rw [Fintype.card_fin, ← mul_pow] at he hb
  let Y := fun i W ↦ l i * |annulusCondCentred G F.wilsonPlaq (β m)
    (twoLoopTorusSide M₁ K m) R (ψ (α i) m) (z i) W|
  have hy : Continuous fun W ↦ exp (∑ i, Y i W) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_annulusCondCentred G hs (β m) (laws (α i) m).1 (z i)).abs)
  refine ⟨E, Y, hE, fun i _ _ ↦ mul_nonneg (hl i) (abs_nonneg _), ?_,
    restricted_integrable hs (β m) hE hy, ?_, hb⟩
  · intro i W _
    have h1 := mul_inv_cancel₀ (hc (α i)).ne'
    have h2 : ((R : ℝ)⁻¹) ^ p (α i) * (R : ℝ) ^ p (α i) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]
    have h3 : c (α i) * ((R : ℝ)⁻¹) ^ p (α i) * l i = 1 := by
      unfold l
      calc
        _ = (c (α i) * (c (α i))⁻¹) * (((R : ℝ)⁻¹) ^ p (α i) * (R : ℝ) ^ p (α i)) := by ring
        _ = 1 := by rw [h1, h2, one_mul]
    unfold Y
    rw [pow_one, ← mul_assoc, h3, one_mul]
  · exact (restrict_mono hs (β m) hE hE (Set.Subset.refl _) hy hB (fun U _ ↦ hB0 U)
      (fun U hU ↦ ht U hU (fun _ ↦ R) (fun _ ↦ ⟨hr, le_rfl, by omega⟩))).trans
        ((restrict_total hs (β m) hE hB hB0).trans he)

end
end Aperanton.WilsonOneJointCap

namespace Aperanton.WilsonOneJointCap
noncomputable section

open Aperanton.SignedWilsonSchedule4D
open Aperanton.WilsonStarInitialInterval4D (left_endpoint)
open Aperanton.IntegratedWilsonStar4D (width_floor central_pairs blockRate)
open Aperanton.OccupiedStrip4D (crossing_cost Strip)
open Aperanton.DirectionalWilsonContact4D (Joint)
open Aperanton.ColdWilsonWindows4D (windows windows_of_cold)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)

/-- The middle occupation band with all mixed pairs retained. -/
def middle (N : ℕ) [NeZero N] (l u : ℝ) : ℝ :=
  ∫ t in l..u, blockRate N ⌈4 * Real.log N⌉₊ 1 t - blockRate N ⌊Real.log N / 100⌋₊ 1 t

/-- At high levels test signed contact only where both the middle
occupation comparison on the interval and the twist test at t leave a
deficit. At every level retain the strict seed and width exclusions. -/
def RemainingStar (j : ℕ) : Prop :=
  ∀ i l u, start i ≤ l → u ≤ target i → 0.32957181 < l →
    0.0002453 * l < (side j i : ℝ) ^ 4 * (u - l) →
    Strip (side j i) l u →
    (200 * (22 + j) ≤ i → 0.01132249 - 2 / 10^20 < middle (side j i) l u) →
    ∀ t ∈ Set.Ioo l u, 0.09 < twistCap (side j i) t + 0.350001 * (target i - t) →
      Joint (side j i) t 0.01875

theorem windows_of_remaining {j : ℕ} (h : RemainingStar j) :
    windows su2F (4 * base j) (2 * c) := by
  refine windows_of_cold su2F (by unfold base; positivity) (cold_schedule ?_)
  intro i l u hf
  have hm : 200 * (22 + j) ≤ i → 0.01132249 - 2 / 10^20 < middle (side j i) l u := by
    intro hi
    have hx := (abs_lt.mp (central_pairs hi hf)).2
    unfold middle
    linarith only [hx, crossing_cost hf.strip hf.low hf.high]
  obtain ⟨t, ht, hcap, hbad⟩ := simultaneous_failure hf
  exact (hbad (h i l u hf.fromStart hf.toTarget (left_endpoint hf) (width_floor hf)
    hf.strip hm t ht hcap)).elim

end
end Aperanton.WilsonOneJointCap



namespace Aperanton.WilsonOneJointCap
noncomputable section
open Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D
open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.FamiliesOfRows4D
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)
open Aperanton.CurvatureRowsWithFurtherMixing4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (complete_with_rows_of_cold_schedule)
open Aperanton.RowsTiedToTheirOwnTerms4D
  (RowsTied FaithfulRowsTied ClayYangMillsForGroupWithTiedRows4D faithfulRowsTied_of_rowsTied)
open Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D
  (KeepsOwnTerms tower_words_kept tower_loops_kept centredRows centredRows_polyBounded
    keepsOwnTerms_centredRows)

open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.WilsonLogarithmicTests
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (StressExcessSmearedAxisSteps)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.ColdWilsonWindows4D (windows schedule_of_windows)
open Aperanton.SwapDefectEnlargement
open Aperanton.StapledPolymerTwoLoopTrajectoryAndTransfer4D

open Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D (prefixFits)
open Aperanton.ReflectedWilsonCarriesAfterTheGrowingWindow4D
  (two_original_pairs PrefixEstimate Suffix)

/-- Combine the finite-window selection of root 3060 with the two
tests at fixed balls. The row coefficients are chosen before testing
the raw tower. The other field and continuum hypotheses remain. -/
theorem su2_from_windows_and_caps
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    (hstart : (∃ (C : ℕ) (B₀ : ℝ), 0 < C ∧ windows F₂ C B₀) ∨
      ∃ j, RemainingStar j) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ) (hcs : ColdSchedule F₂ M b e),
      (∀ m L q : ℕ, 1 ≤ q → q * dyadicConfBase M m ≤ L →
        swapDefect4D SU2Group (FaithfulGaugeCarrier.wilsonPlaq F₂)
          (faithfulTwoLoopBetaSchedule F₂ b e m) L ≤
            5 / 32 * (124 / 125) ^ (512 * q)) ∧
      ∀ (K : ℕ → ℕ) (_hK : ∀ m : ℕ, m ≤ K m),
      ∃ w : ℕ → ℕ, Tendsto w atTop atTop ∧
        (∀ᶠ j in atTop, prefixFits (twoLoopTorusSide M K) (twoLoopBetaSchedule SU2Group L₂ b e)
          j (w j) (w j)) ∧
        PrefixEstimate .pseudo (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K) (twoLoopBetaSchedule SU2Group L₂ b e) w ∧
        PrefixEstimate .stress (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K) (twoLoopBetaSchedule SU2Group L₂ b e) w ∧
      ∀ (_hcell : DyadicCellTest F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (_hmid : Midpoint F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (_hpair : TwoPointStepsBeyondReach F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (_haxis : StressExcessSmearedAxisSteps F₂ hℓ M K (faithfulTwoLoopBetaSchedule F₂ b e))
        (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
        (hzo_pos : ∀ m : ℕ, 0 < z_off m)
        {z_lo : ℝ} (_hz_lo : 0 < z_lo) (_hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
        (_hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
        (_hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (_hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (R : RowData)
        (_hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
          su2IsCompactConnectedSimpleLieGroup.repDim)
        (_hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        {mu : ℕ → (Fin 4 → ℤ) × Fin 4 × Fin 4 → ℝ} {B : ℝ} (_hB : 1 ≤ B)
        (_hmu : ∀ m it, |mu m it| ≤ B)
        (_hf : ∀ p : ClosedLoopPoly4D, ∃ C : ℝ, ∀ m : ℕ, twoLoopSpacing ℓ_conf M m ^
          (canonicalReflWiredPUV (embedLoopPoly4D p) - (4 + 2 * loopOrder p)) ≤
            C * R.loopFactor p m)
        {Higher : Type} (higherRank : Higher → ℕ)
        (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
        (_hsw : ∀ w : DisplacedPlaqMonomial4D,
          kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
        (_hsl : ∀ p : ClosedLoopPoly4D,
          kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
        (_haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
          (kroneckerThetaSign higherEquiv.toEmbedding) R)
        (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
        (_hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
        (_hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
          X i j k l m a b c d' = 0)
        (_hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
            C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
        (p_uv : FullChannelIdx4D → ℕ) (_hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
        (_hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
        (_hpl : ∀ p : ClosedLoopPoly4D,
          p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
        (_s0 : Suffix .pseudo (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K) (twoLoopBetaSchedule SU2Group L₂ b e) w)
        (_s1 : Suffix .stress (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K) (twoLoopBetaSchedule SU2Group L₂ b e) w)
        (_h2 : PairRungStepsFrequently
          (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
          (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
          (twoLoopBetaSchedule SU2Group L₂ b e)
          (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)),
        ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
          (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
          ∀ T : CurvatureRenormTower4D,
            T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
              ((centredRows R mu).withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
            JointCap (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
              (twoLoopBetaSchedule SU2Group L₂ b e) p_uv
              (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv) →
            ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
              (kroneckerThetaSign higherEquiv.toEmbedding) →
            RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
            WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
            ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
              (kroneckerThetaSign (higherEquiv).toEmbedding) →
            ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
            Nonempty (GroundedYangMills4D SU2Group L₂) ∧
            ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
            ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF := by
  obtain ⟨C, B₀, hC, hw⟩ : ∃ (C : ℕ) (B₀ : ℝ), 0 < C ∧ windows F₂ C B₀ := by
    rcases hstart with hw | ⟨j, hj⟩
    · exact hw
    · exact ⟨4 * Aperanton.SignedWilsonSchedule4D.base j,
        2 * Aperanton.SignedWilsonSchedule4D.c,
        by unfold Aperanton.SignedWilsonSchedule4D.base; positivity, windows_of_remaining hj⟩
  obtain ⟨M,b,e,hM,hcs,hfast⟩ := schedule_of_windows F₂ hC hw
  let _ : NeZero M := ⟨hM.ne'⟩
  refine ⟨M, inferInstance, b, e, hcs, hfast, ?_⟩
  intro K hK
  obtain ⟨hslope, hlo, he, -⟩ := id hcs
  rw [su2_faithfulOneLoopSlope_eq] at hslope hlo
  obtain ⟨w, hw', hfit, hpre⟩ := two_original_pairs (b := b) (e := e)
    hslope hlo he hℓ M K
  refine ⟨w, hw', hfit, (hpre .pseudo).1, (hpre .stress).1, ?_⟩
  intro hcell hmid hpair haxis z_diag z_off z_tr hzd_pos hzo_pos z_lo hz_lo hzo_lo
    hZ_tr hzd_poly hzo_poly
    R₀ hR₀ hlow mu B hB hmu hf Higher higherRank higherEquiv hsw hsl haux
    ζs ζp ζT ζW hW hgrow X hX0 hX p_uv hp0 hp1 c_p_uv hpl s0 s1 h2
  have h0 := ((hpre .pseudo).2 s0).1
  have h1 := ((hpre .stress).2 s1).1
  let R := centredRows R₀ mu
  have hR := centredRows_polyBounded hR₀ hB hmu
  have hRk := keepsOwnTerms_centredRows hB hmu K hf
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have hpositive : ∀ m, 0 < faithfulTwoLoopBetaSchedule F₂ b e m := by
    rw [su2_faithfulTwoLoopBetaSchedule_eq b e]
    exact fun m ↦ su2_twoLoopBetaSchedule_pos hcs m
  have h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    cover_of_tests F₂ hℓ M K _ hpositive hcell hmid hpair haxis
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_furtherMixing hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T hT htest hcurv hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst T ζs ζp ζT ζW hW X hT p_uv
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  obtain ⟨B0, B1, k0, k1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base_offDiag L₂ F₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M b e ζs ζp ζT ζW z_off K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hz_lo hzo_lo (fun _ ↦ rfl) (fun _ ↦ rfl)
    p_uv hp0 hp1 (by norm_num) (by norm_num) c0 c1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, kw, hkw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e)
    ζW hW (by norm_num) c2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F₂ L₂ F₂ rfl hℓ hkw M b e
    (twoLoopBetaSchedule SU2Group L₂ b e) K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    ζs ζp ζT ζW hW (kroneckerThetaSign nonTagBijectiveEmbed)
    kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      not_isCurvatureChannel_pseudoscalar m
    rw [hT, h3]
    exact ⟨B0.R, B0.t₀, _, B0.f, B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      (not_isCurvatureChannel_stress 0 1) m
    rw [hT, h3]
    exact ⟨B1.R, B1.t₀, _, B1.f, B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    have h3 := funext fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 1) (k := 2) (l := 3) (by unfold FourDifferent; decide) m
    have h4 := funext fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 2) (k := 3) (l := 1) (by unfold FourDifferent; decide) m
    rw [hT, h3, h4]
    exact ⟨Bw.R, Bw.t₀, _, Bw.f, Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  have hA1 : ∀ m : ℕ, 1 ≤ twoLoopSpacing ℓ_conf M 0 * (twoLoopSpacing ℓ_conf M m)⁻¹ :=
    fun m ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (ha m), one_mul]
      exact twoLoopSpacing_le_first hℓ M m
  have hR' := polyBounded_withLap hℓ M hR hlow hcw hcl
  have hβ := fun m ↦ su2_twoLoopBetaSchedule_pos hcs m
  obtain ⟨hbase, -, -, -⟩ := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0
    L₂ F₂ hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr
    (R.withLap ℓ_conf M cw cl).polySub hβ hzd_pos hzo_pos hZ_tr
    (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly hR'.polySub_le
  have hpT := polyBounded_scalarRows (β_G := twoLoopBetaSchedule SU2Group L₂ b e)
    (z_diag := z_diag) (z_off := z_off) (z_tr := z_tr)
    (ha_pos := ha) (hβ_pos := hβ) (hzd_pos := hzd_pos) (hzo_pos := hzo_pos)
    hbase hR' (ha 0).le hA1
  have hZT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) := by
    rw [hT]
    exact hZ_tr
  have hP : HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
      (twoLoopSpacing ℓ_conf M) T := by
    rw [hT]
    exact polyBounded_withFurtherMixing ha (twoLoopSpacing_le_first hℓ M)
      (polyBounded_fourKindRowsOn hℓ M hpT ζs ζp ζT ζW hW hgrow) hX
  obtain ⟨hG, Q, ν, -, hrows, -⟩ := complete_with_rows_of_cold_schedule L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBoundsOfTower_of_furtherMixing L₂ F₂ hℓ M b e K F₂ rfl rfl hz_ne _ hKtop
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      hR' ζs ζp ζT ζW hW hgrow X hX higherRank higherEquiv
      hsw hsl haux p_uv hpl T hT
      (tower_of_cap L₂ F₂ F₂ hℓ M b e K T p_uv hZT hP htest)
      hcurv hrot hward hg0 hg1 hg2 hlim hexp)
  have hQ : RowsTied Q.jw1_local_poly := by
    refine rowsTied_of_rowsOfTheTower hrows ?_ ?_
    · rw [hT]
      exact tower_words_kept hℓ hRk hcw
    · rw [hT]
      exact tower_loops_kept hℓ hRk hcl
  exact ⟨hG, ⟨Q, hQ⟩, clayComplete_to_faithful L₂ su2_carrier_faithful Q,
    faithfulRowsTied_of_rowsTied L₂ su2_carrier_faithful Q hQ⟩

end
end Aperanton.WilsonOneJointCap
