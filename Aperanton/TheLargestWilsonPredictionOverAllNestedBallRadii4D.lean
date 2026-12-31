/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExponentialMomentsOfProjectedWilsonElectricMagneticHeads4D

/-!
# Stopping at the largest offending Wilson ball

The last crossing of a threshold in increasing radius is a stopping time in
the reverse filtration. Charge the disjoint first hits directly in the
original Wilson integral. This removes a factor equal to the number of
radii, including when the inner test was made at a smaller separation.
The estimates apply on a periodic torus with its actual Gibbs weight.
-/

open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D

namespace Aperanton.WilsonLastCrossing
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]

local notation "Ω" => (Link4D (cube4 M) → G)
local notation "S" => Site4D (cube4 M)

section Events

variable {s : G → ℝ} {β : ℝ} {A B : Set (Link4D (cube4 M) → G)} {f g : (Link4D (cube4 M) → G) → ℝ}

/-- Unnormalised in the event, normalised in the Wilson law. -/
def restricted (s : G → ℝ) (β : ℝ) (A : Set Ω) (f : Ω → ℝ) : ℝ :=
  ymExpect4D G s β (cube4 M) (A.indicator f)

def mass (s : G → ℝ) (β : ℝ) (A : Set Ω) : ℝ :=
  restricted s β A (fun _ ↦ 1)

theorem restricted_integrable (hs : Continuous s) (β : ℝ) (hA : MeasurableSet A)
    (hf : Continuous f) :
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * A.indicator f U)
      (linkHaar4D G (cube4 M)) := by
  convert (integrable_boltzmann_mul G hs β (cube4 M) hf).indicator hA using 1
  funext U
  by_cases h : U ∈ A <;> simp [h]

theorem restrict_const (s : G → ℝ) (β : ℝ) (A : Set Ω) (t : ℝ) :
    restricted s β A (fun _ ↦ t) = t * mass s β A := by
  unfold mass restricted
  rw [← ymExpect4D_const_mul]
  congr 1
  funext U
  by_cases h : U ∈ A <;> simp [h]

theorem restrict_mono (hs : Continuous s) (β : ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ U ∈ B, 0 ≤ g U) (hle : ∀ U ∈ A, f U ≤ g U) :
    restricted s β A f ≤ restricted s β B g :=
  ymExpect4D_indicator_mono G hs β (cube4 M) hA hB hAB hf hg h0 hle

theorem restrict_total (hs : Continuous s) (β : ℝ) (hA : MeasurableSet A)
    (hf : Continuous f) (h0 : ∀ U, 0 ≤ f U) :
    restricted s β A f ≤ ymExpect4D G s β (cube4 M) f := by
  have h := restrict_mono hs β hA MeasurableSet.univ (subset_univ A) hf hf
    (fun U _ ↦ h0 U) (fun _ _ ↦ le_rfl)
  simpa only [restricted, Set.indicator_univ] using h

theorem restrict_split (hs : Continuous s) (β : ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hf : Continuous f) :
    restricted s β (A ∪ B) f = restricted s β (A \ B) f + restricted s β B f := by
  unfold restricted ymExpect4D
  rw [← add_div, ← integral_add (restricted_integrable hs β (hA.diff hB) hf)
    (restricted_integrable hs β hB hf)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  by_cases h : U ∈ A <;> by_cases k : U ∈ B <;> simp [h, k]

theorem mass_union (hs : Continuous s) (β : ℝ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    mass s β (A ∪ B) ≤ mass s β A + mass s β B := by
  unfold mass
  rw [restrict_split hs β hA hB continuous_const]
  exact add_le_add (restrict_mono hs β (hA.diff hB) hA (fun _ hx ↦ hx.1)
    continuous_const continuous_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)) le_rfl

theorem mass_iUnion_le {ι : Type} [Fintype ι] (hs : Continuous s) (β : ℝ)
    (D : ι → Set Ω) (hD : ∀ i, MeasurableSet (D i)) :
    mass s β (⋃ i, D i) ≤ ∑ i, mass s β (D i) := by
  classical
  suffices h : ∀ I : Finset ι, mass s β (⋃ i ∈ I, D i) ≤ ∑ i ∈ I, mass s β (D i) by
    simpa using h Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp [mass, restricted, ymExpect4D]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (mass_union hs β (hD i) (I.measurableSet_biUnion fun j _ ↦ hD j)).trans
      (add_le_add le_rfl ih)

end Events

section Stop

variable {s : G → ℝ} {β : ℝ} {z : Site4D (cube4 M)} {f : (Link4D (cube4 M) → G) → ℝ} {c t : ℝ}

/-- A crossing anywhere in a prescribed finite interval of radii. -/
def hits (s : G → ℝ) (β : ℝ) (z : S) (f : Ω → ℝ) (c t : ℝ) (b d : ℕ) : Set Ω :=
  {U | ∃ r, b ≤ r ∧ r < b + d ∧ t < |ballCondExpect G s β M r z f U - c|}

theorem hits_measurable (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c t : ℝ) (b d : ℕ) : MeasurableSet (hits s β z f c t b d) := by
  have e : hits s β z f c t b d =
      ⋃ r ∈ Finset.Ico b (b + d), {U | t < |ballCondExpect G s β M r z f U - c|} := by
    ext U
    simp only [hits, mem_ofPred_eq, mem_iUnion, Finset.mem_Ico, exists_prop, and_assoc]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun r _ ↦
    (isOpen_lt continuous_const
      (((continuous_ballCondExpect G hs β M r z hf).2.sub continuous_const).abs)).measurableSet

/-- First charge only the first hit when radii are scanned from large to small.
The right side still carries the event, so it can be used for a second-moment
or a restricted-law estimate. -/
theorem stop_restricted (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c t : ℝ) {H : Ω → ℝ} (hH : Continuous H) {w : ℝ} (hw : 0 ≤ w)
    (b d : ℕ)
    (hpay : ∀ r, b ≤ r → ∀ U, t < |ballCondExpect G s β M r z f U - c| →
      w ≤ ballCondExpect G s β M r z H U) :
    w * mass s β (hits s β z f c t b d) ≤ restricted s β (hits s β z f c t b d) H := by
  induction d generalizing b with
  | zero =>
    have he : hits s β z f c t b 0 = ∅ := by
      ext U
      simp only [hits, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, hr, hr', -⟩
      omega
    simp [he, mass, restricted, ymExpect4D]
  | succ d ih =>
    let A : Set Ω := {U | t < |ballCondExpect G s β M b z f U - c|}
    let B := hits s β z f c t (b + 1) d
    have hA : MeasurableSet A := (isOpen_lt continuous_const
      (((continuous_ballCondExpect G hs β M b z hf).2.sub continuous_const).abs)).measurableSet
    have hB : MeasurableSet B := hits_measurable hs β z hf c t _ _
    have he : hits s β z f c t b (d + 1) = A ∪ B := by
      ext U
      simp only [A, B, hits, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, hr', hu⟩
        rcases hr.eq_or_lt with h | h
        · subst r
          exact Or.inl hu
        · exact Or.inr ⟨r, by omega, by omega, hu⟩
      · rintro (hu | ⟨r, hr, hr', hu⟩)
        · exact ⟨b, le_rfl, by omega, hu⟩
        · exact ⟨r, by omega, by omega, hu⟩
    have hext : ∀ U V : Ω, (∀ e, ¬ ballLinkPred M b z e → U e = V e) →
        (U ∈ A \ B ↔ V ∈ A \ B) := by
      intro U V h
      have hq : ∀ r, b ≤ r →
          ballCondExpect G s β M r z f U = ballCondExpect G s β M r z f V :=
        fun _ hr ↦ ballCondExpect_congr_exterior G s β z f
          (fun e he ↦ h e fun hin ↦ he (ballLinkPred_mono hr z hin))
      have hab : U ∈ B ↔ V ∈ B := by
        simp only [B, hits, Set.mem_ofPred_eq]
        apply exists_congr
        intro r
        by_cases hr : b + 1 ≤ r
        · simp only [hq r (by omega)]
        · simp only [hr, false_and]
      simp only [Set.mem_sdiff, hab, A, Set.mem_ofPred_eq, hq b le_rfl]
    have hpair : restricted s β (A \ B) H =
        restricted s β (A \ B) (ballCondExpect G s β M b z H) := by
      have hp := ymExpect4D_indicator_mul_ballCondExpect_eq G hs β z (hA.diff hB) hext
        (continuous_const (y := (1 : ℝ))) hH (fun _ _ _ ↦ rfl)
      have ee : ∀ F : Ω → ℝ, (fun U ↦ (A \ B).indicator (fun _ ↦ (1 : ℝ)) U * F U) =
          (A \ B).indicator F := by
        intro F
        funext U
        by_cases h : U ∈ A \ B
        · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
        · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
      rw [ee, ee] at hp
      exact hp
    have fresh : w * mass s β (A \ B) ≤ restricted s β (A \ B) H := by
      rw [hpair, ← restrict_const]
      exact restrict_mono hs β (hA.diff hB) (hA.diff hB) (Subset.refl _)
        continuous_const (continuous_ballCondExpect G hs β M b z hH).2
        (fun U h ↦ hw.trans (hpay b le_rfl U h.1)) (fun U h ↦ hpay b le_rfl U h.1)
    have nextHit : w * mass s β B ≤ restricted s β B H :=
      ih (b + 1) (fun r hr ↦ hpay r (by omega))
    rw [he, restrict_split hs β hA hB hH]
    unfold mass
    rw [restrict_split hs β hA hB continuous_const, mul_add]
    exact add_le_add fresh nextHit

/-- A single nonnegative majorant in the original Wilson integral suffices. -/
theorem stop_total (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c t : ℝ) {H : Ω → ℝ} (hH : Continuous H) (h0 : ∀ U, 0 ≤ H U)
    {w : ℝ} (hw : 0 ≤ w) (b d : ℕ)
    (hpay : ∀ r, b ≤ r → ∀ U, t < |ballCondExpect G s β M r z f U - c| →
      w ≤ ballCondExpect G s β M r z H U) :
    w * mass s β (hits s β z f c t b d) ≤ ymExpect4D G s β (cube4 M) H :=
  (stop_restricted hs β z hf c t hH hw b d hpay).trans
    (restrict_total hs β (hits_measurable hs β z hf c t b d) hH h0)

theorem centered_projection (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c : ℝ) (r : ℕ) (U : Ω) :
    ballCondExpect G s β M r z (fun V ↦ f V - c) U =
      ballCondExpect G s β M r z f U - c := by
  have h : (fun V ↦ f V - c) = fun V ↦ -c + 1 * f V := by funext V; ring
  rw [h, ballCondExpect_affine G hs β z hf (-c) 1 U]
  ring

/-- Exponential maximal inequality, with no factor depending on the
size of the interval. -/
theorem maximal_exp (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c t : ℝ) {a : ℝ} (ha : 0 ≤ a) (b d : ℕ) :
    Real.exp (a * t) * mass s β (hits s β z f c t b d) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ Real.exp (a * |f U - c|)) := by
  have h : Continuous (fun V ↦ f V - c) := hf.sub continuous_const
  refine stop_total hs β z hf c t (continuous_const.mul h.abs).rexp
    (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le b d ?_
  intro r _ U hu
  apply le_trans _ (ballCondExpect_exp_abs_le G hs β (r := r) z h ha U)
  rw [centered_projection hs β z hf c r U]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le ha)

/-- Stop-loss at ONE inner radius pays for the largest prediction at
all later radii. No boundedness hypothesis on the underlying field. -/
theorem maximal_excess (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c a : ℝ) {v : ℝ} (hv : 0 ≤ v) (b d : ℕ) :
    v * mass s β (hits s β z f c (a + v) b d) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦
        max (|ballCondExpect G s β M b z f U - c| - a) 0) := by
  let q := ballCondExpect G s β M b z f
  let H : Ω → ℝ := fun U ↦ max (|q U - c| - a) 0
  have hq : Continuous q := (continuous_ballCondExpect G hs β M b z hf).2
  have h : Continuous (fun V ↦ q V - c) := hq.sub continuous_const
  have hH : Continuous H := (h.abs.sub continuous_const).max continuous_const
  refine stop_total hs β z hf c (a + v) hH (fun _ ↦ le_max_right _ _) hv b d ?_
  intro r hr U hu
  have hj := abs_ballCondExpect_le_ballCondExpect_abs G hs β (r := r) z h U
  rw [centered_projection hs β z hq c r U] at hj
  have hqU : ballCondExpect G s β M r z q U = ballCondExpect G s β M r z f U :=
    ballCondExpect_tower G hs β hr z hf U
  rw [hqU] at hj
  have hupp : Continuous (fun V ↦ a + 1 * H V) :=
    continuous_const.add (continuous_const.mul hH)
  have hm := ballCondExpect_mono G hs β (r := r) z h.abs hupp
    (fun V ↦ by
      have hb : |q V - c| - a ≤ H V := le_max_left _ _
      linarith) U
  rw [ballCondExpect_affine G hs β z hH a 1 U] at hm
  linarith [hj.trans hm]

/-- Unweighted probability form, using only a ceiling at the inner
projection. The factor B/v is paid once, even for a data-selected radius. -/
theorem maximal_tail (hs : Continuous s) (β : ℝ) (z : S) (hf : Continuous f)
    (c : ℝ) {a v B : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (b d : ℕ) (hq : ∀ U, |ballCondExpect G s β M b z f U - c| ≤ B) :
    v * mass s β (hits s β z f c (a + v) b d) ≤
      B * mass s β {U | a < |ballCondExpect G s β M b z f U - c|} := by
  let q := ballCondExpect G s β M b z f
  let H : Ω → ℝ := fun U ↦ max (|q U - c| - a) 0
  let A := {U | a < |q U - c|}
  have hc : Continuous (fun U ↦ |q U - c|) :=
    (((continuous_ballCondExpect G hs β M b z hf).2).sub continuous_const).abs
  have hA : MeasurableSet A := (isOpen_lt continuous_const hc).measurableSet
  have hH : Continuous H := (hc.sub continuous_const).max continuous_const
  have he : H = A.indicator H := by
    funext U
    by_cases h : U ∈ A
    · exact (indicator_of_mem h H).symm
    · rw [indicator_of_notMem h]
      exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))
  refine (maximal_excess hs β z hf c a hv b d).trans ?_
  change ymExpect4D G s β (cube4 M) H ≤ B * mass s β A
  rw [he, ← restrict_const]
  exact restrict_mono hs β hA hA (Subset.refl _) hH continuous_const
    (fun _ _ ↦ hB) (fun U _ ↦ max_le ((sub_le_self _ ha).trans (hq U)) hB)

omit [T2Space G] [SecondCountableTopology G] in
/-- The same exceptional set controls any annulus contained in the tested interval. -/
theorem annulus_off_hits (s : G → ℝ) (β : ℝ) (z : S) (ψ : S → Ω → ℝ)
    {b d R : ℕ} (hR : 1 ≤ R) (hb : b ≤ R) (hd : 2 * R ≤ b + d)
    {U : Ω} (hu : U ∉ hits s β z (ψ z) (fieldMean s β (cube4 M) ψ) t b d) :
    |annulusCondCentred G s β M R ψ z U| ≤ t := by
  unfold annulusCondCentred
  have hp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hp)]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (one_div_pos.mpr hp).le) ?_
  have h : ∀ j : Fin R,
      |ballCondExpect G s β M (R + j.val) z (ψ z) U - fieldMean s β (cube4 M) ψ| ≤ t :=
    fun j ↦ le_of_not_gt fun hj ↦ hu ⟨R + j.val, by omega, by omega, hj⟩
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ ↦ h j))
    (one_div_pos.mpr hp).le).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Stop

open Aperanton.WilsonContactHead
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D (siteCost)
open Aperanton.Klitys

/-- Wilson SU(2), electric times magnetic. Uniform over the choice of
radius, including inspection of every radius before selecting a prediction. -/
theorem head_maximal {β : ℝ} (n : Fin 4 → ℕ) (hN : ∀ i, cube4 M i = 2 * n i)
    [∀ i, NeZero (n i)] (n' : Fin 4 → ℕ) (hn' : ∀ i, n i = 2 * n' i)
    (ht : 0 ≤ β) (hside : ∀ i, β ≤ cube4 M i) {k l : Fin 4}
    (hk : 0 < k) (hkl : k < l) (z : S) (t : ℝ) (b d : ℕ) :
    Real.exp (β / 384 * t) *
        mass chi β (hits chi β z (raw k l z) (fieldMean chi β (cube4 M) (raw k l)) t b d) ≤
      Real.exp (siteCost / 6) ^ 6 := by
  have hs : Continuous chi := continuous_charPlaq SU2Group su2FundRep
  exact (maximal_exp hs β z (raw_cont k l z) _ t (by positivity : 0 ≤ β / 384) b d).trans
    (centered_mgf n hN n' hn' ht hside hk hkl z)

end
end Aperanton.WilsonLastCrossing
