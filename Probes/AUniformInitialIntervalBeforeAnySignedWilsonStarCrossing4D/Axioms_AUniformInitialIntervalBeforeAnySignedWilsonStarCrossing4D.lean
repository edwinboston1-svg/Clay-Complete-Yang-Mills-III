import Aperanton.AUniformInitialIntervalBeforeAnySignedWilsonStarCrossing4D

#print axioms Aperanton.WilsonStarInitialInterval4D.two_at_seed
#print axioms Aperanton.WilsonStarInitialInterval4D.two_guard
#print axioms Aperanton.WilsonStarInitialInterval4D.four_guard
#print axioms Aperanton.WilsonStarInitialInterval4D.common_box
#print axioms Aperanton.WilsonStarInitialInterval4D.scheduled_boxes
#print axioms Aperanton.WilsonStarInitialInterval4D.left_endpoint
#print axioms Aperanton.WilsonStarInitialInterval4D.exact_trace
#print axioms Aperanton.WilsonStarInitialInterval4D.independent_starts

open Aperanton.OccupiedStrip4D Aperanton.WilsonStarInitialInterval4D
open Aperanton.SignedWilsonSchedule4D
open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D (scale pairChance)

example {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.32957181) (j i : ℕ) :
    A (side j i) t ≤ 49 / 6250 := by
  fail_if_success
    have hh : A (side j i) t ≤ 49 / 62500 := scheduled_boxes j i ht hu
  exact scheduled_boxes j i ht hu

example {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.32957181) (m : ℕ) (hn : 2097152 ≤ scale m) :
    0.99999 ≤ pairChance t m := by
  fail_if_success
    have hh : 1 ≤ pairChance t m := independent_starts ht hu m hn
  exact independent_starts ht hu m hn

example {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.32957182) (hc : t ≤ 0.32957181) :
    A 1024 t ≤ 49 / 6250 ∧ t ≤ 0.32957182 := by
  fail_if_success
    have hh := common_box ht hu
  exact ⟨common_box ht hc, hu⟩
