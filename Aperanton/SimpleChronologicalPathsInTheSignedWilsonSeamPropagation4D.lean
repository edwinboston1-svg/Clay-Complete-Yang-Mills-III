/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/

import Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D

/-!
# Simple paths inside the signed Wilson seam expansion

For arbitrary ordered resamplings with any number of repeated links, a nonzero
hit between the transported cut and the middle forces a simple chain of links.
Its edges are shared plaquettes and its links occur in chronological order
in the actual update history. There are at least L / 2 - 2 distinct updates
before the terminal hit. This holds at every tilt of both seams.

Erasing loops gives a witness to support. It leaves the observable and the
value of the hit unchanged because the calculation keeps the full history.
No decay of amplitudes under loop erasure is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonSeamPaths

open MeasureTheory Finset
open Aperanton.WilsonPropagation
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.DressedDobrushinColdBase4D (torusTimeDist)
open private cutMidSlab_weight plaqAdjC_interdep_cutMidSlab
  rangeOne_plaqAdjC_modTorusLev abs_sub_condExp_le_osc from
  Aperanton.CutSlabHeatBathCrossover4D
open private link_time unchanged from
  Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D

section Routes

variable {S : Type*}

/-- Read the history backwards from the terminal site. The list contains
the earlier updates, excluding the terminal site. -/
def Route (C : S → S → ℝ) (A : S → Prop) : List S → S → Prop
  | [], t => A t
  | s :: P, t => Route C A P s ∧ C s t ≠ 0

private lemma earlier {C : S → S → ℝ} {A : S → Prop} {P : List S} {s t : S}
    (h : Route C A P s) (hn : P.Nodup) (ht : t ∈ P) :
    ∃ Q, List.Sublist Q P ∧ (t :: Q).Nodup ∧ Route C A Q t := by
  induction P generalizing s with
  | nil => simp at ht
  | cons u P ih =>
    rw [Route] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨P, (List.Sublist.refl _).cons _, hn, h.1⟩
    obtain ⟨Q, hq, hd, hr⟩ := ih h.1 (List.nodup_cons.mp hn).2 ht
    exact ⟨Q, hq.cons _, hd, hr⟩

/-- A nonzero propagated oscillation has a simple path in the update
history. In particular no condition on the multiplicity of the history
is necessary. -/
theorem simple_route [Finite S] [DecidableEq S] {C : S → S → ℝ} {A : S → Prop}
    {d : S → ℝ} (hd : ∀ s, d s ≠ 0 → A s) {H : List S} {t : S}
    (h : applyB C H d t ≠ 0) :
    ∃ P, List.Sublist P H ∧ (t :: P.reverse).Nodup ∧ Route C A P.reverse t := by
  let _ := Fintype.ofFinite S
  suffices ∃ P, List.Sublist P H.reverse ∧ (t :: P).Nodup ∧ Route C A P t by
    obtain ⟨P, hp, hn, hr⟩ := this
    refine ⟨P.reverse, by simpa using hp.reverse, ?_⟩
    rw [List.reverse_reverse]
    exact ⟨hn, hr⟩
  induction H using List.reverseRecOn generalizing t with
  | nil => exact ⟨[], List.Sublist.refl _, by simp, hd t h⟩
  | append_singleton H s ih =>
    rw [applyB_append, applyB, applyB] at h
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hts : t ≠ s := by
      rintro rfl
      exact h (stepB_self _ _ _)
    by_cases ha : applyB C H d t = 0
    · rw [stepB_of_ne _ _ _ hts, ha, zero_add] at h
      obtain ⟨hc, hs⟩ := mul_ne_zero_iff.mp h
      obtain ⟨P, hp, hn, hr⟩ := ih hs
      by_cases ht : t ∈ P
      · obtain ⟨Q, hq, hnd, hrt⟩ := earlier hr (List.nodup_cons.mp hn).2 ht
        exact ⟨Q, (hq.trans hp).cons _, hnd, hrt⟩
      · exact ⟨s :: P, hp.cons_cons _, List.nodup_cons.mpr
          ⟨by simp [hts, ht], hn⟩, by rw [Route]; exact ⟨hr, hc⟩⟩
    · obtain ⟨P, hp, hn, hr⟩ := ih ha
      exact ⟨P, hp.cons _, hn, hr⟩

theorem route_distance {C : S → S → ℝ} {A : S → Prop} {φ : S → ℕ}
    (hC : RangeOne C φ) {r : ℕ} (hA : ∀ s, A s → φ s ≤ r)
    {P : List S} {t : S} (hp : Route C A P t) : φ t ≤ r + P.length := by
  induction P generalizing t with
  | nil => exact hA t hp
  | cons s P ih =>
    rw [Route] at hp
    have := ih hp.1
    have : φ t ≤ φ s + 1 := le_of_not_gt fun h ↦ hp.2 (hC s t h)
    rw [List.length_cons]
    omega

end Routes

section History

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G}
  {W f g : (S → G) → ℝ}

private lemma through_witness {L : List S} (h : through μ W L f g ≠ 0) :
    ∃ H e T, L = H ++ e :: T ∧ hit μ W e (Measure.sweep μ W H f) g ≠ 0 := by
  induction L generalizing f with
  | nil => exact (h rfl).elim
  | cons s L ih =>
    by_cases hs : hit μ W s f g = 0
    · rw [through, hs, zero_add] at h
      obtain ⟨H, e, T, he, hu⟩ := ih h
      exact ⟨s :: H, e, T, by rw [List.cons_append, he], hu⟩
    · exact ⟨[], s, L, rfl, hs⟩

/-- Locate an actual nonzero hit within the indicated sweep, keeping all
previous sweeps and the prefix of this one. -/
theorem round_witness {n : ℕ} (h : term μ W f g n ≠ 0) :
    ∃ H e T, (univ : Finset S).toList = H ++ e :: T ∧
      hit μ W e (Measure.sweep μ W (fullSweeps S n ++ H) f) g ≠ 0 := by
  unfold term at h
  obtain ⟨H,e,T,he,hu⟩ := through_witness h
  exact ⟨H,e,T,he,by rw [Measure.sweep_append_lists]; exact hu⟩

end History

section Seams

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {L : ℕ} [NeZero L]

local notation "μH" => probHaar G

/-- The path starts at an actual cut plaquette, ends at an actual middle
plaquette and traverses shared plaquettes without a repeated link. -/
def Crossing (L : ℕ) (H : List (Link4D N)) (e : Link4D N) : Prop :=
  (∃ p ∈ midSlabPlaquettes4D N L, e ∈ plaqBoundary p) ∧
    ∃ P, List.Sublist P H ∧ (e :: P.reverse).Nodup ∧
      Route plaqAdjC (fun a ↦ ∃ p ∈ cutPlaquettes4D N L, a ∈ plaqBoundary p) P.reverse e ∧
      L / 2 - 2 ≤ P.length

/-- Every nonzero cut to middle term has a long simple path, including
when the preceding sequence visits the same links many times. -/
theorem crossing_of_hit (hL : 6 ≤ L) (hd : L ∣ N 0)
    {s : G → ℝ} (hs : Continuous s) (β τ u : ℝ)
    (H : List (Link4D N)) (e : Link4D N)
    (hh : hit μH (cutMidSlabBoltzmann4D L s β τ u) e
      (Measure.sweep μH (cutMidSlabBoltzmann4D L s β τ u) H (cut L s β N))
      (middle L s β N) ≠ 0) :
    Crossing L H e := by
  classical
  let W := cutMidSlabBoltzmann4D (N := N) L s β τ u
  obtain ⟨b, hb⟩ := (isCompact_range hs.abs).bddAbove
  have hb : ∀ g, |s g| ≤ b := fun g ↦ hb (Set.mem_range_self g)
  obtain ⟨m, M, hw⟩ := cutMidSlab_weight (N := N) L hs hb β τ u
  have hm : ∃ p ∈ midSlabPlaquettes4D N L, e ∈ plaqBoundary p := by
    by_contra! ha
    apply hh
    unfold hit middle
    simp_rw [unchanged hw s β e _ ha, sub_self, mul_zero]
    exact Measure.gibbs_zero_fun _
  let A (a : Link4D N) := ∃ p ∈ cutPlaquettes4D N L, a ∈ plaqBoundary p
  let F := cut L s β N
  obtain ⟨K, hf⟩ : ∃ K, Measure.Obs F K :=
    ⟨_, obs_smul β (obs_finset_sum (cutPlaquettes4D N L) fun p _ ↦ plaq_obs hs hb p)⟩
  let d (a : Link4D N) := if A a then K + K else 0
  have hd₀ : Measure.OscBound F d := by
    intro a U x y
    unfold d
    split_ifs with ha
    · exact (abs_sub _ _).trans (add_le_add (hf.bd _) (hf.bd _))
    · unfold A at ha
      push Not at ha
      have h (z : G) : F (Function.update U a z) = F U :=
        congrArg (β * ·) (Finset.sum_congr rfl fun p hp ↦
          congrArg s (plaquetteHolonomy4D_update_of_not_mem U (ha p hp) z))
      rw [h, h, sub_self, abs_zero]
  have hi := Measure.oscBound_sweep (μ := μH) hw plaqAdjC
    (plaqAdjC_interdep_cutMidSlab L hs hb β τ u) H hf d hd₀
  have hne : applyB plaqAdjC H d e ≠ 0 := by
    intro hz
    have hh₀ (U : Link4D N → G) :
        Measure.sweep μH W H F U - Measure.condExp μH W e (Measure.sweep μH W H F) U = 0 := by
      have ht := abs_sub_condExp_le_osc (μ := μH) hw (Measure.sweep_obs hw H hf) hi e U
      exact abs_nonpos_iff.mp (ht.trans_eq hz)
    apply hh
    change Measure.gibbs μH W (fun U ↦
      (Measure.sweep μH W H F U - Measure.condExp μH W e (Measure.sweep μH W H F) U) *
        (middle L s β N U - Measure.condExp μH W e (middle L s β N) U)) = 0
    simp_rw [hh₀, zero_mul]
    exact Measure.gibbs_zero_fun _
  obtain ⟨P,hp,hn,hr⟩ := simple_route (A := A)
    (fun a h ↦ by by_contra ha; exact h (by simp [d, ha])) hne
  have hA (a : Link4D N) (ha : A a) : modTorusLev L a ≤ 1 := by
    obtain ⟨p,hp,ha⟩ := ha
    have h := (of_decide_eq_true (mem_filter.mp hp).2).1
    have ht := link_time hL hd ha
    rw [h, show L - 1 + 1 = L by omega, Nat.mod_self] at ht
    unfold modTorusLev linkTime torusTimeDist Nat.dist
    omega
  have ht : L / 2 - 1 ≤ modTorusLev L e := by
    obtain ⟨p,hp,ha⟩ := hm
    have h := (of_decide_eq_true (mem_filter.mp hp).2).1
    have ht := link_time hL hd ha
    rw [h, Nat.mod_eq_of_lt (by omega : L / 2 - 1 + 1 < L)] at ht
    unfold modTorusLev linkTime torusTimeDist Nat.dist
    omega
  have hlen := route_distance (rangeOne_plaqAdjC_modTorusLev hL hd) hA hr
  rw [List.length_reverse] at hlen
  exact ⟨hm, P, hp, hn, hr, by omega⟩

/-- A witness inside the specific term used by the signed seam series. -/
theorem crossing_of_term (hL : 6 ≤ L) (hd : L ∣ N 0)
    {s : G → ℝ} (hs : Continuous s) (β τ u : ℝ) (n : ℕ)
    (hh : term μH (cutMidSlabBoltzmann4D L s β τ u)
      (cut L s β N) (middle L s β N) n ≠ 0) :
    ∃ H e T, (univ : Finset (Link4D N)).toList = H ++ e :: T ∧
      Crossing L (fullSweeps (Link4D N) n ++ H) e := by
  obtain ⟨H,e,T,he,hu⟩ := round_witness hh
  exact ⟨H,e,T,he,crossing_of_hit hL hd hs β τ u _ e hu⟩

end Seams
end Aperanton.WilsonSeamPaths
