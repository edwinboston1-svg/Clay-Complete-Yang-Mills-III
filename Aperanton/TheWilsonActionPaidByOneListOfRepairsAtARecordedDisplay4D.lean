/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D

/-!
# One list of repairs, the Wilson action and a recorded display

The two thresholds and the common mark law are those of the cube repair.
Count the union of near plaquettes once, with the selected centres determined
by the whole draw. A local face set must include the trigger of every
centre whose repair can touch it. No independence of overlapping holes
or of observed rows is needed. The action is the full SU(2) trace deficit.
The estimates do not supply the gain against a forced continuation.
-/

set_option autoImplicit false

namespace Aperanton.TheWilsonActionPaidByOneListOfRepairsAtARecordedDisplay4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D
open Aperanton.RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D (ConjLength)
open Aperanton.KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
  (card_ball_siteInfDist_le)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D
  (quat quat_mul quat_one norm_quat)

noncomputable section

/-- Quaternion chord, in the convention with no half in the Wilson face. -/
def chord (g : SU2Group) : ℝ := ‖quat g - 1‖

theorem chord_length : ConjLength chord where
  one := by simp [chord, quat_one]
  nonneg _ := norm_nonneg _
  inv g := by
    have h : quat g * (quat g⁻¹ - 1) = -(quat g - 1) := by
      rw [mul_sub, ← quat_mul, mul_inv_cancel, quat_one, mul_one, neg_sub]
    have k := congrArg norm h
    rw [norm_mul, norm_quat, one_mul, norm_neg] at k
    exact k
  mul g h := by
    unfold chord
    rw [quat_mul, show quat g * quat h - 1 =
      quat g - 1 + quat g * (quat h - 1) by rw [mul_sub, mul_one]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_quat, one_mul]
  conj g h := by
    unfold chord
    have e : quat (g * h * g⁻¹) - 1 = quat g * (quat h - 1) * quat g⁻¹ := by
      rw [mul_sub, mul_one, sub_mul, ← quat_mul, ← quat_mul, ← quat_mul, mul_inv_cancel, quat_one]
    rw [e, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Bases at distance at most b from at least one selected centre. -/
def nearFaces (P : Finset (Plaquette4D N)) (C : Finset (Site4D N)) (b : ℕ) :=
  P.filter fun p ↦ ∃ c ∈ C, siteInfDist c p.1 ≤ b

/-- Only centres whose radius-26 neighborhood meets the test. -/
def touching (P : Finset (Plaquette4D N)) (C : Finset (Site4D N)) :=
  C.filter fun c ↦ ∃ p ∈ P, siteInfDist c p.1 ≤ 26

/-- Unoriented plaquettes counted once even at multiple reads. -/
theorem card_nearFaces (P : Finset (Plaquette4D N)) (C : Finset (Site4D N)) :
    (nearFaces P C 26).card ≤ (touching P C).card * (53 ^ 4 * 6) := by
  classical
  let B := fun c : Site4D N ↦ (Finset.univ.filter fun x : Site4D N ↦ siteInfDist c x ≤ 26) ×ˢ
    (Finset.univ : Finset {ij : Fin 4 × Fin 4 // ij.1 < ij.2})
  have hs : nearFaces P C 26 ⊆ (touching P C).biUnion B := by
    intro p hp
    obtain ⟨hP, c, hc, hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, p, hP, hd⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, Finset.mem_univ _⟩⟩
  refine (Finset.card_le_card hs).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ ↦ ?_)
  dsimp [B]
  rw [Finset.card_product]
  have h6 : (Finset.univ : Finset {ij : Fin 4 × Fin 4 // ij.1 < ij.2}).card ≤ 6 := by
    decide
  exact Nat.mul_le_mul (card_ball_siteInfDist_le c 26) h6

/-- Full-trace action on the given faces, without the factor β. -/
def cost (P : Finset (Plaquette4D N)) (U : Link4D N → SU2Group) : ℝ :=
  ∑ p ∈ P, chord (plaquetteHolonomy4D U p) ^ 2

omit [∀ μ, NeZero (N μ)] in
theorem cost_trace (P : Finset (Plaquette4D N)) (U : Link4D N → SU2Group) :
    cost P U = ∑ p ∈ P, (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)) := by
  unfold cost chord
  exact Finset.sum_congr rfl fun p _ ↦ by rw [charPlaq_eq_two_sub]; ring

variable {q : ℕ} {χ : Bool → ℝ → ℝ} {r u : ℝ}
  {m : Finset (Bool × Plaquette4D N)} {U : Link4D N → SU2Group}

/-- The actual common list of centres before the corners are converted to cube coordinates. -/
def selected (q : ℕ) (m : Finset (Bool × Plaquette4D N)) :=
  centres 24 q (askPlaces m) (allPlaces m)

/-- No trigger is lost at the rim of P. This holds automatically for the whole torus. -/
def covers (P : Finset (Plaquette4D N)) (C : Finset (Site4D N)) : Prop :=
  ∀ c ∈ touching P C, ∀ p : Plaquette4D N, p.1 = c → p ∈ P

/-- The distinct triggering faces pay at least one quarter of the squared threshold each. -/
theorem triggers (h : Thresholds χ r u) (hr : 0 ≤ r) (hm : markWeight χ chord m U ≠ 0)
    {P : Finset (Plaquette4D N)} (hP : covers P (selected q m)) :
    ((touching P (selected q m)).card : ℝ) * (r / 2) ^ 2 ≤
      cost (nearFaces P (selected q m) 26) U := by
  classical
  let C := touching P (selected q m)
  have hh : ∀ c ∈ C, ∃ p : Plaquette4D N, p.1 = c ∧ r / 2 < chord (plaquetteHolonomy4D U p) :=
    fun c hc ↦ lt_of_mem_askPlaces h hm (isolated_of_mem_centres (Finset.mem_filter.mp hc).1).1
  have : Nonempty (Plaquette4D N) := ⟨(fun _ ↦ 0, ⟨(0, 1), by decide⟩)⟩
  choose! p hp ht using hh
  have hinj : Set.InjOn p ↑C := fun x hx y hy he ↦
    (hp x hx).symm.trans ((congrArg Prod.fst he).trans (hp y hy))
  have hs : C.image p ⊆ nearFaces P (selected q m) 26 := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨hP c hc _ (hp c hc), c, (Finset.mem_filter.mp hc).1, ?_⟩
    rw [hp c hc, siteInfDist_self]
    decide
  calc
    _ = ∑ _c ∈ C, (r / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ C, chord (plaquetteHolonomy4D U (p c)) ^ 2 :=
      Finset.sum_le_sum fun c hc ↦ pow_le_pow_left₀ (by positivity) (ht c hc).le _
    _ = ∑ a ∈ C.image p, chord (plaquetteHolonomy4D U a) ^ 2 :=
      by rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ sq_nonneg _


/-- Compare a genuine draw on every tested face. A face outside radius 26
is unchanged. The possible increase between 24 and 26 is paid at the lower threshold. -/
theorem repair_budget (hN : ∀ μ, 51 < N μ) (hq : 52 ≤ q)
    (h : Thresholds χ r u) (hu : 0 ≤ u) (hm : markWeight χ chord m U ≠ 0)
    (P : Finset (Plaquette4D N)) :
    cost P (repairList (cubesOf 24 q m) U) + cost (nearFaces P (selected q m) 26) U ≤
      cost P U + ((nearFaces P (selected q m) 26).card : ℝ) * (42501 * u) ^ 2 := by
  classical
  rw [repairList_cubesOf]
  have h0 : ∀ p : Plaquette4D N, p.1 ∉ allPlaces m → chord (plaquetteHolonomy4D U p) ≤ u :=
    fun _ hp ↦ le_of_notMem_allPlaces h hm hp
  have hb : ∀ μ, 2 * (24 + 1) + 1 < N μ := hN
  have hc : 2 * 24 + 4 ≤ q := hq
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  unfold cost nearFaces
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hin : ∃ c ∈ selected q m, siteInfDist c p.1 ≤ 24
  · obtain ⟨c, he, hd⟩ := hin
    have hh : ∃ x ∈ selected q m, siteInfDist x p.1 ≤ 26 := ⟨c, he, by omega⟩
    simp only [ite_eq_left hh]
    have he' : c ∈ centres 24 q (askPlaces m) (allPlaces m) := he
    rw [repairedField_flat hb hc (askPlaces_subset m) U he' hd, chord_length.one]
    nlinarith [sq_nonneg (42501 * u)]
  by_cases hout : ∃ c ∈ selected q m, siteInfDist c p.1 ≤ 26
  · simp only [ite_eq_left hout]
    obtain ⟨c, he, hd⟩ := hout
    have he' : c ∈ centres 24 q (askPlaces m) (allPlaces m) := he
    have hp : p.1 ∉ allPlaces m := fun k ↦
      hin ⟨c, he, (isolated_of_mem_centres he').2 _ k (by omega)⟩
    have hg := repairedField_le hb hc (askPlaces_subset m) chord_length hu h0 p
    have hh := h0 p hp
    norm_num at hg
    have hk := pow_le_pow_left₀ (chord_length.nonneg _) (show
      chord (plaquetteHolonomy4D (repairedField 24 q (askPlaces m) (allPlaces m) U) p) ≤
        42501 * u by linarith only [hg, hh]) 2
    linarith only [hk]
  · simp only [ite_eq_right hout, add_zero]
    have hN' : ∀ μ, 2 * (24 + 1) < N μ := fun μ ↦ by have := hN μ; omega
    unfold repairedField
    unfold selected at hout
    rw [repairAt_off hN' U (fun c he ↦ not_le.mp fun hd ↦
      hout ⟨c, Finset.mem_toList.mp he, hd⟩)]

/-- A common repair list pays at least half of the old energy within radius 26.
The face set can be random after the draw provided it covers the triggers. -/
theorem drawn_action_le (hN : ∀ μ, 51 < N μ) (hq : 52 ≤ q)
    (h : Thresholds χ r u) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hprice : ((53 : ℝ) ^ 4 * 6) * (42501 * u) ^ 2 ≤ (r / 2) ^ 2 / 2)
    (hm : markWeight χ chord m U ≠ 0)
    {P : Finset (Plaquette4D N)} (hP : covers P (selected q m)) :
    cost P (repairList (cubesOf 24 q m) U) + cost (nearFaces P (selected q m) 26) U / 2 ≤
      cost P U := by
  have ha := repair_budget hN hq h hu hm P
  have hb := triggers h hr hm hP
  have hc : ((nearFaces P (selected q m) 26).card : ℝ) ≤
      ((touching P (selected q m)).card : ℝ) * (53 ^ 4 * 6) := by
    exact_mod_cast card_nearFaces P (selected q m)
  have hd := mul_le_mul_of_nonneg_right hc (sq_nonneg (42501 * u))
  rw [mul_assoc] at hd
  have he := mul_le_mul_of_nonneg_left hprice
    (show (0 : ℝ) ≤ (touching P (selected q m)).card by positivity)
  linarith only [ha, hb, hd.trans he]

/-- Add only those full neighborhoods that the list actually touches. -/
def padded (P : Finset (Plaquette4D N)) (C : Finset (Site4D N)) :=
  P ∪ nearFaces Finset.univ (touching P C) 26

/-- No second wave of repairs is needed at the new rim. -/
theorem padded_covers (hq : 52 ≤ q) (P : Finset (Plaquette4D N)) :
    covers (padded P (selected q m)) (selected q m) := by
  intro c hc a ha
  obtain ⟨hc', p, hp, hcp⟩ := Finset.mem_filter.mp hc
  have hct : c ∈ touching P (selected q m) := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_filter.mpr ⟨hc', p, hp, hcp⟩
    obtain ⟨_, d, hd, hdp⟩ := Finset.mem_filter.mp hp
    have ht := siteInfDist_triangle c p.1 d
    rw [siteInfDist_symm p.1 d] at ht
    have he : c = d := centres_far (s := 24) (q := q) (by omega) (askPlaces_subset m)
      hc' (Finset.mem_filter.mp hd).1 (by omega)
    exact he.symm ▸ hd
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hct, ?_⟩)
  rw [ha, siteInfDist_self]
  decide

/-- A deterministic outer face set at base distance 52 pays for the whole enclosure. -/
theorem padded_subset {P Q : Finset (Plaquette4D N)} (C : Finset (Site4D N))
    (hQ : ∀ p ∈ P, ∀ a : Plaquette4D N, siteInfDist p.1 a.1 ≤ 52 → a ∈ Q) :
    padded P C ⊆ Q := by
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact hQ a h a (by rw [siteInfDist_self]; decide)
  obtain ⟨_, c, hc, hd⟩ := Finset.mem_filter.mp h
  obtain ⟨_, p, hp, hcp⟩ := Finset.mem_filter.mp hc
  have ht := siteInfDist_triangle p.1 c a.1
  rw [siteInfDist_symm p.1 c] at ht
  exact hQ p hp a (by omega)

omit [∀ μ, NeZero (N μ)] in
theorem cost_mono {P Q : Finset (Plaquette4D N)} (h : P ⊆ Q)
    (U : Link4D N → SU2Group) : cost P U ≤ cost Q U :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ sq_nonneg _

/-- The charged region may intersect a repair only along its surface.
All near faces of every touching cube are still debited once at the old field. -/
theorem window_action_le (hN : ∀ μ, 51 < N μ) (hq : 52 ≤ q)
    (h : Thresholds χ r u) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hprice : ((53 : ℝ) ^ 4 * 6) * (42501 * u) ^ 2 ≤ (r / 2) ^ 2 / 2)
    (hm : markWeight χ chord m U ≠ 0)
    {P Q : Finset (Plaquette4D N)}
    (hQ : ∀ p ∈ P, ∀ a : Plaquette4D N, siteInfDist p.1 a.1 ≤ 52 → a ∈ Q) :
    cost P (repairList (cubesOf 24 q m) U) +
      cost (nearFaces Finset.univ (touching P (selected q m)) 26) U / 2 ≤ cost Q U := by
  let C := selected q m
  have hsub : P ⊆ padded P C := Finset.subset_union_left
  have hnear : nearFaces Finset.univ (touching P C) 26 ⊆ nearFaces (padded P C) C 26 := by
    intro a ha
    obtain ⟨_, c, hc, hd⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ha, c, (Finset.mem_filter.mp hc).1, hd⟩
  exact (add_le_add (cost_mono hsub _) (div_le_div_of_nonneg_right (cost_mono hnear U)
    (by norm_num : (0 : ℝ) ≤ 2))).trans
    ((drawn_action_le hN hq h hr hu hprice hm (padded_covers hq P)).trans
      (cost_mono (padded_subset C hQ) U))

/-- The whole lattice satisfies the rim condition for every selection rule. -/
theorem covers_univ (C : Finset (Site4D N)) : covers Finset.univ C :=
  fun _ _ _ _ ↦ Finset.mem_univ _

/-- The actual secondary threshold ratio passes the simultaneous price test. -/
theorem price_at_ratio (r : ℝ) :
    ((53 : ℝ) ^ 4 * 6) *
      (42501 * (r / (42501 * (1 + 128 * 2 ^ 67 * 127 ^ 4)))) ^ 2 ≤ (r / 2) ^ 2 / 2 := by
  ring_nf
  nlinarith [sq_nonneg r]

/-- Total price including the energy removed by the common draw. -/
def paid (q : ℕ) (P : Finset (Plaquette4D N)) (U : Link4D N → SU2Group)
    (m : Finset (Bool × Plaquette4D N)) : ℝ :=
  cost P (repairList (cubesOf 24 q m) U) + cost (nearFaces P (selected q m) 26) U / 2

/-- The same estimate under a normalized law of the marks after any further
nonnegative likelihood, including adaptive observations. No independence is needed. -/
theorem recorded_action_le (hN : ∀ μ, 51 < N μ) (hq : 52 ≤ q)
    (h : Thresholds χ r u) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hprice : ((53 : ℝ) ^ 4 * 6) * (42501 * u) ^ 2 ≤ (r / 2) ^ 2 / 2)
    (h0 : ∀ k x, 0 ≤ χ k x) (h1 : ∀ k x, χ k x ≤ 1)
    (P : Finset (Plaquette4D N))
    (hP : ∀ b, markWeight χ chord b U ≠ 0 → covers P (selected q b))
    (L : Finset (Bool × Plaquette4D N) → ℝ) (hL : ∀ b, 0 ≤ L b)
    (hz : 0 < ∑ b, markWeight χ chord b U * L b) :
    (∑ b, markWeight χ chord b U * L b * paid q P U b) /
      (∑ b, markWeight χ chord b U * L b) ≤ cost P U := by
  rw [div_le_iff₀ hz, mul_comm (cost P U), Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hm : markWeight χ chord b U = 0
  · simp only [hm, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (drawn_action_le hN hq h hr hu hprice hm (hP b hm))
    (mul_nonneg (markWeight_nonneg h0 h1 _ _ _) (hL b))

/-- Specialization to the repaired field kernel at one and the same display.
Both the numerator and its evidence read the entire set of marks. -/
theorem display_action_le {Nc : Fin 4 → ℕ} (hN : ∀ μ, 51 < N μ) (hq : 52 ≤ q)
    (h : Thresholds χ r u) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hprice : ((53 : ℝ) ^ 4 * 6) * (42501 * u) ^ 2 ≤ (r / 2) ^ 2 / 2)
    (h0 : ∀ k x, 0 ≤ χ k x) (h1 : ∀ k x, χ k x ≤ 1)
    (K : (Link4D N → SU2Group) → (Link4D Nc → SU2Group) → ℝ)
    (hK : ∀ X Y, 0 < K X Y) (V : Link4D Nc → SU2Group) (U : Link4D N → SU2Group) :
    (∑ b, markWeight χ chord b U * K (repairList (cubesOf 24 q b) U) V *
      paid q Finset.univ U b) /
      repairedKernel χ chord (cubesOf 24 q) K U V ≤ cost Finset.univ U := by
  refine recorded_action_le hN hq h hr hu hprice h0 h1 _ (fun _ _ ↦ covers_univ _)
    (fun b ↦ K (repairList (cubesOf 24 q b) U) V) (fun _ ↦ (hK _ _).le) ?_
  have hx : ∃ b, markWeight χ chord b U ≠ 0 := by
    by_contra! hn
    have hsum := sum_markWeight χ chord U
    simp only [hn, Finset.sum_const_zero, zero_ne_one] at hsum
  obtain ⟨b, hb⟩ := hx
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (markWeight_nonneg h0 h1 _ _ _) (hK _ _).le)
    ⟨b, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (markWeight_nonneg h0 h1 _ _ _) (Ne.symm hb))
      (hK _ _)⟩


/-! ## The common list when a trial saturates both marks -/

/-- Joint probability as the product of the probabilities of the observed bits. -/
theorem mark_product (χ : Bool → ℝ → ℝ) (m : Finset (Bool × Plaquette4D N))
    (U : Link4D N → SU2Group) :
    markWeight χ chord m U = ∏ j : Bool × Plaquette4D N,
      if j ∈ m then χ j.1 (chord (plaquetteHolonomy4D U j.2))
      else 1 - χ j.1 (chord (plaquetteHolonomy4D U j.2)) := by
  classical
  unfold markWeight
  rw [← Finset.prod_ite_mem_eq m, ← Finset.prod_ite_mem_eq (Finset.univ \ m),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases h : j ∈ m <;> simp [h]

/-- Raise all affected faces above the primary threshold and keep the other
chords. The probability of this one extended pattern cannot fall. This compares
the mark priors, before the observations are charged. -/
theorem saturate_marks (h : Thresholds χ r u) (hur : u ≤ r)
    (h0 : ∀ k x, 0 ≤ χ k x) (h1 : ∀ k x, χ k x ≤ 1)
    (P : Finset (Plaquette4D N)) (m : Finset (Bool × Plaquette4D N))
    (U V : Link4D N → SU2Group)
    (hon : ∀ p ∈ P, r ≤ chord (plaquetteHolonomy4D V p))
    (hoff : ∀ p ∉ P, chord (plaquetteHolonomy4D U p) = chord (plaquetteHolonomy4D V p)) :
    markWeight χ chord m U ≤ markWeight χ chord (m ∪ (Finset.univ ×ˢ P)) V := by
  rw [mark_product, mark_product]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · split
    · exact h0 _ _
    · exact sub_nonneg.mpr (h1 _ _)
  · by_cases hp : j.2 ∈ P
    · have hm : j ∈ m ∪ (Finset.univ ×ˢ P) :=
        Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩)
      have hc : χ j.1 (chord (plaquetteHolonomy4D V j.2)) = 1 := by
        cases j.1
        · exact h.mark_one _ (hur.trans (hon _ hp))
        · exact h.ask_one _ (hon _ hp)
      rw [ite_eq_left hm, hc]
      split
      · exact h1 _ _
      · exact sub_le_self _ (h0 _ _)
    · simp only [Finset.mem_union, Finset.mem_product, hp, and_false, or_false, hoff _ hp,
        le_refl]

/-- New requests are all disqualified by a witness in the isolation annulus.
Each surviving centre has a *unique* old representative within 24, even when
the deterministic choice of representative has changed. -/
theorem centre_after_saturation (hq : 52 ≤ q) (P : Finset (Plaquette4D N))
    (m : Finset (Bool × Plaquette4D N))
    (hw : ∀ p ∈ P, ∃ a ∈ P, 24 < siteInfDist p.1 a.1 ∧ siteInfDist p.1 a.1 ≤ q)
    {c : Site4D N} (hc : c ∈ selected q (m ∪ (Finset.univ ×ˢ P))) :
    ∃! d, d ∈ selected q m ∧ siteInfDist c d ≤ 24 := by
  let m' := m ∪ (Finset.univ ×ˢ P)
  have hi : Isolated 24 q (askPlaces m') (allPlaces m') c := isolated_of_mem_centres hc
  have hco : c ∈ askPlaces m := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi.1
    obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp hm with h | h
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨h, hk⟩, he⟩
    obtain ⟨a, ha, hlt, hle⟩ := hw j.2 (Finset.mem_product.mp h).2
    have ham : a.1 ∈ allPlaces m' := Finset.mem_image.mpr ⟨(true, a),
      Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩), rfl⟩
    change j.2.1 = c at he
    rw [he] at hlt hle
    exact (hlt.not_ge (hi.2 _ ham hle)).elim
  have ho : Isolated 24 q (askPlaces m) (allPlaces m) c :=
    ⟨hco, fun a ha ↦ hi.2 a (Finset.image_subset_image Finset.subset_union_left ha)⟩
  obtain ⟨d, hd, hcd⟩ := exists_centre (askPlaces_subset m) ho
  refine ⟨d, ⟨hd, hcd⟩, ?_⟩
  rintro e ⟨he, hce⟩
  have ht := siteInfDist_triangle e c d
  rw [siteInfDist_symm e c] at ht
  exact centres_far (s := 24) (q := q) (by omega) (askPlaces_subset m) he hd (by omega)

/-- No old representative pays for two distinct new centres. -/
theorem centre_match_injective (hq : 52 ≤ q) {m' : Finset (Bool × Plaquette4D N)}
    {c e d : Site4D N} (hc : c ∈ selected q m') (he : e ∈ selected q m')
    (hcd : siteInfDist c d ≤ 24) (hed : siteInfDist e d ≤ 24) : c = e := by
  have ht := siteInfDist_triangle c d e
  rw [siteInfDist_symm d e] at ht
  exact centres_far (s := 24) (q := q) (by omega) (askPlaces_subset m') hc he (by omega)

/-! ## Same-fibre normalization, before and after integrating the finer fields -/

open MeasureTheory Filter

section Chart

/-- In a disintegration with fixed raw trees both frame factors are prescribed.
The coordinate set contains only the free links. -/
def frameChart {ι : Type*} (left right : ι → SU2Group) (M : Set SU2Group) :
    Set (ι → SU2Group) :=
  Set.pi Set.univ fun i ↦ (fun g ↦ left i * g * right i) ⁻¹' M

theorem frameChart_measurable {ι : Type*} [Finite ι] (left right : ι → SU2Group)
    {M : Set SU2Group} (hM : MeasurableSet M) : MeasurableSet (frameChart left right M) := by
  unfold frameChart
  exact MeasurableSet.univ_pi fun i ↦
    ((measurable_mul_const (right i)).comp (measurable_const_mul (left i))) hM

/-- Exact free Haar volume including the two inherited tree frames and a
possible fixed translation to centre the output chart. -/
theorem frameChart_volume {ι : Type*} [Fintype ι] (left right : ι → SU2Group)
    (M : Set SU2Group) :
    (Measure.pi fun _ : ι ↦ probHaar SU2Group).real (frameChart left right M) =
      (probHaar SU2Group).real M ^ Fintype.card ι := by
  have h : ∀ i, probHaar SU2Group ((fun g ↦ left i * g * right i) ⁻¹' M) =
      probHaar SU2Group M := by
    intro i
    change probHaar SU2Group ((fun g ↦ left i * g) ⁻¹' ((fun g ↦ g * right i) ⁻¹' M)) = _
    rw [measure_preimage_mul, measure_preimage_mul_right]
  rw [frameChart, measureReal_def, Measure.pi_pi]
  simp only [h, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow, measureReal_def]

end Chart

section Evidence

variable {Z W I : Type*} [MeasurableSpace Z] [MeasurableSpace W] [Fintype I]
  {μ : Measure Z} {ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Total likelihood on a coarse configuration after integrating the common finer field.
The index is a complete pattern, not a separate index for each displayed link. -/
def marginal (ν : Measure W) (L : Z → W → I → ℝ) (z : Z) : ℝ :=
  ∫ w, ∑ b, L z w b ∂ν

/-- A whole admissible chart, with no multiplicity assumption on the choice of its centre. -/
theorem chart_mass {D : Set W} (hD : MeasurableSet D) {f : W → ℝ} (hi : Integrable f ν)
    (hf : ∀ w, 0 ≤ f w) {c : ℝ} (h : ∀ w ∈ D, c ≤ f w) :
    ν.real D * c ≤ ∫ w, f w ∂ν := by
  have h1 := setIntegral_mono_on (integrable_const (μ := ν) c).integrableOn
    hi.integrableOn hD h
  rw [setIntegral_const, smul_eq_mul] at h1
  exact h1.trans (setIntegral_le_integral hi (Eventually.of_forall hf))

omit [MeasurableSpace Z] in
/-- Upper half of the relative test. Every single completion and pattern must pay,
including the probability of that pattern given uncharged rows. -/
theorem upper_marginal {L : Z → W → I → ℝ} {z : Z}
    (hi : Integrable (fun w ↦ ∑ b, L z w b) ν) {b₀ Δ : ℝ}
    (h : ∀ w b, L z w b ≤ Real.exp (-(b₀ + Δ))) :
    marginal ν L z ≤ (Fintype.card I : ℝ) * Real.exp (-Δ) * Real.exp (-b₀) := by
  have hu : ∀ w, ∑ b, L z w b ≤ (Fintype.card I : ℝ) * Real.exp (-(b₀ + Δ)) := by
    intro w
    convert Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ h w b) using 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 := integral_mono hi (integrable_const (μ := ν)
    ((Fintype.card I : ℝ) * Real.exp (-(b₀ + Δ)))) hu
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [mul_assoc, ← Real.exp_add, show -Δ + -b₀ = -(b₀ + Δ) by ring]
  exact h1

omit [MeasurableSpace Z] in
/-- A comparison at the same display after integrating out all free deeper coordinates.
The forced reference price b₀ cancels even when it is much larger than Δ. -/
theorem relative_marginal {L : Z → W → I → ℝ} (hn : ∀ z w b, 0 ≤ L z w b)
    (hi : ∀ z, Integrable (fun w ↦ ∑ b, L z w b) ν)
    {D : Set W} (hD : MeasurableSet D) {z y : Z} {b₀ Δ : ℝ}
    (hu : ∀ w b, L z w b ≤ Real.exp (-(b₀ + Δ)))
    (hl : ∀ w ∈ D, Real.exp (-b₀) ≤ ∑ b, L y w b) :
    ν.real D * marginal ν L z ≤
      (Fintype.card I : ℝ) * Real.exp (-Δ) * marginal ν L y := by
  have h0 := chart_mass hD (hi y) (fun w ↦ Finset.sum_nonneg fun b _ ↦ hn y w b) hl
  calc
    _ ≤ ν.real D * ((Fintype.card I : ℝ) * Real.exp (-Δ) * Real.exp (-b₀)) :=
      mul_le_mul_of_nonneg_left (upper_marginal (hi z) hu) measureReal_nonneg
    _ = (Fintype.card I : ℝ) * Real.exp (-Δ) * (ν.real D * Real.exp (-b₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 (by positivity)

/-- Both exits in one normalized posterior. The upper test covers the *union*
and the lower test has to hold on the same record on a product of admissible sets.
The bound uses the two Haar masses once each. -/
theorem recorded_exits_le {L : Z → W → I → ℝ} (hn : ∀ z w b, 0 ≤ L z w b)
    (hi : ∀ z, Integrable (fun w ↦ ∑ b, L z w b) ν)
    (hj : Integrable (marginal ν L) μ)
    {A R F : Set Z} {D : Set W} (hA : MeasurableSet A) (hD : MeasurableSet D)
    (hRF : MeasurableSet (R ∪ F)) (ha : 0 < μ.real A) (hd : 0 < ν.real D)
    {b₀ Δ : ℝ}
    (hu : ∀ z ∈ R ∪ F, ∀ w b, L z w b ≤ Real.exp (-(b₀ + Δ)))
    (hl : ∀ y ∈ A, ∀ w ∈ D, Real.exp (-b₀) ≤ ∑ b, L y w b) :
    (∫ z in R ∪ F, marginal ν L z ∂μ) / (∫ z, marginal ν L z ∂μ) ≤
      (Fintype.card I : ℝ) * Real.exp (-Δ) / (μ.real A * ν.real D) := by
  have hn' : ∀ z, 0 ≤ marginal ν L z :=
    fun z ↦ integral_nonneg fun w ↦ Finset.sum_nonneg fun b _ ↦ hn z w b
  have hy : ∀ y ∈ A, ν.real D * Real.exp (-b₀) ≤ marginal ν L y :=
    fun y h ↦ chart_mass hD (hi y) (fun w ↦ Finset.sum_nonneg fun b _ ↦ hn y w b) (hl y h)
  have low := chart_mass hA hj hn' hy
  have hpos : 0 < ∫ z, marginal ν L z ∂μ :=
    lt_of_lt_of_le (mul_pos ha (mul_pos hd (Real.exp_pos _))) low
  let c := (Fintype.card I : ℝ) * Real.exp (-Δ)
  have hc : 0 ≤ c := by unfold c; positivity
  have high : (∫ z in R ∪ F, marginal ν L z ∂μ) ≤ c * Real.exp (-b₀) := by
    have ht := integrable_const (μ := μ) (c * Real.exp (-b₀))
    have le := setIntegral_mono_on hj.integrableOn ht.integrableOn hRF
      (fun z hz ↦ upper_marginal (hi z) (hu z hz))
    refine le.trans ?_
    have hu' := setIntegral_le_integral (s := R ∪ F) ht
      (Eventually.of_forall fun _ ↦ mul_nonneg hc (Real.exp_pos _).le)
    rw [integral_const (μ := μ), probReal_univ, one_smul] at hu'
    exact hu'
  rw [div_le_div_iff₀ hpos (mul_pos ha hd)]
  calc
    _ ≤ (c * Real.exp (-b₀)) * (μ.real A * ν.real D) :=
      mul_le_mul_of_nonneg_right high (mul_pos ha hd).le
    _ = c * (μ.real A * (ν.real D * Real.exp (-b₀))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low hc

/-- One exterior disintegration per tested hole. Both exits at i are tested under
that hole's own conditional density, with the whole outside including the other holes.
Both admissible charts can depend on this same exterior and need only have
uniform positive lower masses. The identity for J is the disintegration hypothesis. -/
theorem joint_exits_le {Ω T : Type*} [MeasurableSpace Ω] [DecidableEq T]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset T) (J : Finset T → Set Ω)
    (hJ : ∀ t, MeasurableSet (J t)) (he : J ∅ = Set.univ)
    (L : T → Ω → Z → W → I → ℝ) (R F : T → Ω → Set Z)
    (A : T → Ω → Set Z) (D : T → Ω → Set W) (B : T → Ω → ℝ) (Δ a d : T → ℝ)
    (hn : ∀ i x z w b, 0 ≤ L i x z w b)
    (hi : ∀ i x z, Integrable (fun w ↦ ∑ b, L i x z w b) ν)
    (hj : ∀ i x, Integrable (marginal ν (L i x)) μ)
    (hA : ∀ i x, MeasurableSet (A i x)) (hD : ∀ i x, MeasurableSet (D i x))
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hva : ∀ i x, a i ≤ μ.real (A i x)) (hvd : ∀ i x, d i ≤ ν.real (D i x))
    (hRF : ∀ i x, MeasurableSet (R i x ∪ F i x))
    (hu : ∀ i x, ∀ z ∈ R i x ∪ F i x, ∀ w b, L i x z w b ≤ Real.exp (-(B i x + Δ i)))
    (hl : ∀ i x, ∀ y ∈ A i x, ∀ w ∈ D i x, Real.exp (-B i x) ≤ ∑ b, L i x y w b)
    (p : T → Ω → ℝ) (hp : ∀ i, Integrable (p i) P)
    (hcond : ∀ i x, p i x =
      (∫ z in R i x ∪ F i x, marginal ν (L i x) z ∂μ) /
        (∫ z, marginal ν (L i x) z ∂μ))
    (hdis : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → P.real (J (insert i t)) = ∫ x in J t, p i x ∂P) :
    P.real (J s) ≤ ∏ i ∈ s, (Fintype.card I : ℝ) * Real.exp (-Δ i) /
      (a i * d i) := by
  let c := fun i ↦ (Fintype.card I : ℝ) * Real.exp (-Δ i) / (a i * d i)
  have hc : ∀ i, 0 ≤ c i := fun i ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (mul_pos (ha i) (hd i)).le
  have hb : ∀ i x, p i x ≤ c i := by
    intro i x
    rw [hcond]
    have h1 := (ha i).trans_le (hva i x)
    have h2 := (hd i).trans_le (hvd i x)
    refine (recorded_exits_le (hn i x) (hi i x) (hj i x) (hA i x) (hD i x) (hRF i x)
      h1 h2 (hu i x) (hl i x)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (ha i) (hd i))
      (mul_le_mul (hva i x) (hvd i x) (hd i).le h1.le)
  have hsub : ∀ t : Finset T, t ⊆ s → P.real (J t) ≤ ∏ i ∈ t, c i := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; rw [he, probReal_univ, Finset.prod_empty]
    | @insert i t hit ih =>
      intro hs
      have hts : t ⊆ s := fun j h ↦ hs (Finset.mem_insert_of_mem h)
      rw [hdis i (hs (Finset.mem_insert_self _ _)) t hts hit, Finset.prod_insert hit]
      have hstep := setIntegral_mono_on (hp i).integrableOn
        (integrable_const (μ := P) (c i)).integrableOn (hJ t) (fun x _ ↦ hb i x)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left (ih hts) (hc i))
  exact hsub s (Finset.Subset.refl _)

end Evidence

/-! ## Full volume transport, with no price for the number of deeper links -/

section Transport

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Free links only, after conditioning on all tree and exterior coordinates. -/
def linksHaar (ι : Type*) [Fintype ι] : Measure (ι → SU2Group) :=
  Measure.pi fun _ : ι ↦ probHaar SU2Group

theorem translates_preserve (l r : ι → SU2Group) :
    MeasurePreserving (fun x ↦ l * x * r) (linksHaar ι) (linksHaar ι) := by
  unfold linksHaar
  exact (measurePreserving_mul_right _ r).comp (measurePreserving_mul_left _ l)

theorem translates_integral (l r : ι → SU2Group) (f : (ι → SU2Group) → ℝ) :
    (∫ x, f (l * x * r) ∂linksHaar ι) = ∫ x, f x ∂linksHaar ι := by
  unfold linksHaar
  rw [integral_mul_left_eq_self (fun x ↦ f (x * r)) l, integral_mul_right_eq_self]

omit [Fintype ι] in
/-- A common-list likelihood comparison can be made before integrating the deeper
links. The paired change there may depend on the group point, since the test
is pointwise in that point. The deep dimension does not enter the result. -/
theorem translates_marginal {I : Type*} [Fintype I]
    {L : (ι → SU2Group) → (κ → SU2Group) → I → ℝ}
    (hi : ∀ z, Integrable (fun w ↦ ∑ b, L z w b) (linksHaar κ))
    {z y : ι → SU2Group} {Δ : ℝ} (u v : κ → SU2Group)
    (h : ∀ w, ∑ b, L z w b ≤ Real.exp (-Δ) * ∑ b, L y (u * w * v) b) :
    marginal (linksHaar κ) L z ≤ Real.exp (-Δ) * marginal (linksHaar κ) L y := by
  have ht : Integrable (fun w ↦ ∑ b, L y (u * w * v) b) (linksHaar κ) :=
    (translates_preserve u v).integrable_comp_of_integrable (hi y)
  unfold marginal
  refine (integral_mono (hi z) (ht.const_mul (Real.exp (-Δ))) h).trans_eq ?_
  rw [integral_const_mul, translates_integral u v (fun w ↦ ∑ b, L y w b)]

/-- Same normalized law for the failure and the image, with Haar multiplicity
one. The hypothesis is the price for the whole input set after both lists
and deeper fields have been integrated. -/
theorem translates_probability (l r : ι → SU2Group) {A : Set (ι → SU2Group)}
    (hA : MeasurableSet A) {f : (ι → SU2Group) → ℝ} (hi : Integrable f (linksHaar ι))
    (hn : ∀ x, 0 ≤ f x) (hz : 0 < ∫ x, f x ∂linksHaar ι) {Δ : ℝ}
    (h : ∀ x ∈ A, f x ≤ Real.exp (-Δ) * f (l * x * r)) :
    (∫ x in A, f x ∂linksHaar ι) / (∫ x, f x ∂linksHaar ι) ≤ Real.exp (-Δ) := by
  have ht : Integrable (fun x ↦ f (l * x * r)) (linksHaar ι) :=
    (translates_preserve l r).integrable_comp_of_integrable hi
  have hc := ht.const_mul (Real.exp (-Δ))
  rw [div_le_iff₀ hz]
  refine (setIntegral_mono_on hi.integrableOn hc.integrableOn hA h).trans ?_
  refine (setIntegral_le_integral hc (Eventually.of_forall fun _ ↦
    mul_nonneg (Real.exp_pos _).le (hn _))).trans_eq ?_
  rw [integral_const_mul, translates_integral]

end Transport

/-- The gain from one compulsory missed row of chord r/4 per site and paid
level, at sharpness at least β/96. The error is for all other charges combined. -/
theorem early_repair_gain {β r a n k err : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hβ : 0 ≤ β) (ha : β / 96 ≤ a) (he : err ≤ n * k * β * r ^ 2 / 3000) :
    n * k * β * r ^ 2 / 6000 ≤ n * k * (a * (r / 4) ^ 2) - err := by
  have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ n * k * r ^ 2 by positivity)
  have h2 : 0 ≤ n * k * β * r ^ 2 := by positivity
  linarith only [he, h1, h2]

/-! ## Subtracting a common forced field before the geometric iteration -/

/-- Both estimates use the same intermediate price F. E is the final Wilson price,
N the suffix noise, S the total noise and dissipation. B includes the gradient
price and the tolerance. The second hypothesis on F is the adjoint test after
Young absorption. These are inputs, not conclusions about an arbitrary wall. -/
theorem subtract_forced {E F N S B K : ℝ} (hk : 0 ≤ K)
    (htrial : E ≤ F + B) (hnoise : N ≤ K * (F - E + B))
    (hadjoint : K ^ 2 * (F - E) ≤ S / 2 + K ^ 2 * B)
    (hbalance : S ≤ K * (E - F + N)) :
    S ≤ (2 * K + 4 * K ^ 2) * B := by
  have he := mul_le_mul_of_nonneg_left htrial hk
  have ht := mul_le_mul_of_nonneg_left hnoise hk
  linarith only [he, ht, hadjoint, hbalance]

/-- The depth is not fixed when the rate is chosen. A common error is paid
once at the limiting scale, not once at every step. -/
theorem suffix_decay {L v : ℝ} (hL : 0 ≤ L) (hv : 0 ≤ v) (S : ℕ → ℝ) (m : ℕ)
    (h : ∀ j, j < m → S (j + 1) ≤ L * (S j - S (j + 1) + v)) :
    S m ≤ (L / (1 + L)) ^ m * S 0 + L * v := by
  have hpos : 0 < 1 + L := by positivity
  have ht : ∀ i, i ≤ m → S i ≤ (L / (1 + L)) ^ i * S 0 + L * v := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hL hv)
    | succ i ih =>
      intro hi
      have hstep := h i hi
      have hprev := mul_le_mul_of_nonneg_left (ih (by omega)) hL
      rw [pow_succ]
      apply le_of_mul_le_mul_left _ hpos
      have heq : (1 + L) * (L / (1 + L)) = L := by
        rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
      rw [show (1 + L) * ((L / (1 + L)) ^ i * (L / (1 + L)) * S 0 + L * v) =
          L * ((L / (1 + L)) ^ i * S 0) + (1 + L) * (L * v) by
        calc
          _ = (1 + L) * (L / (1 + L)) * ((L / (1 + L)) ^ i * S 0) +
              (1 + L) * (L * v) := by ring
          _ = _ := by rw [heq]]
      linarith only [hstep, hprev]
  exact ht m le_rfl

end

end Aperanton.TheWilsonActionPaidByOneListOfRepairsAtARecordedDisplay4D

