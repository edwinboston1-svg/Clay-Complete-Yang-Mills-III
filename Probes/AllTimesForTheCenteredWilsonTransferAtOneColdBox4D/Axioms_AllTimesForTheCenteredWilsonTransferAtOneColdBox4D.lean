import Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D

open Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D

#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.recover_step
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.iterate_cont
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.centered_iterates
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.energy_convex
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.all_powers
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.matrixElement
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.paired
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.all_times_of_excess
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.VacuumEstimate
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.finite_volume
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.physical_power
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.all_times_of_cold
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.uniform_window
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.at_stopped_bar
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.log_wave
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.exact_excess
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.every_size
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.window_every_size
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.every_step
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.wide_reading
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.independent_pair_floor
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.seed_pair
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.periodic_error
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.every_smaller_box
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.every_dyadic_ancestor
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.crossing_before_failure
#print axioms Aperanton.AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.side_two_of_winding

-- Reject a reversal of the single-step inequality.
example (E : ℕ → ℝ) (hn : ∀ i, 0 ≤ E i)
    (hc : ∀ i, E (i + 1) ^ 2 ≤ E i * E (i + 2)) (q : ℝ) (hq : 0 ≤ q)
    (L : ℕ) (hL : 0 < L) (he : E L ≤ q ^ L * E 0) : E 1 ≤ q * E 0 := by
  fail_if_success
    have wrong : q * E 0 ≤ E 1 := recover_step hn hc hq hL he
  exact recover_step hn hc hq hL he

open Aperanton.WilsonRarePairsAtTheStoppedAttenuationThreshold4D (scale period pairChance)
open Aperanton.LatticeGaugeModel4D (su2FundRep)
open Aperanton.OccupiedStrip4D (A)

-- Positive control. Transport the *side-two* input beyond the right endpoint
-- and use the all-sizes obstruction at b = 2, without an n-dependent width.
example {β : ℝ} (hlo : 0.32957 ≤ β) (hhi : β ≤ 0.329570016)
    (m : ℕ) (hn : 2097152 ≤ scale m) :
    Real.exp (-(0.0465 * scale m)) ≤ pairChance β m := by
  have hβ : 0 ≤ β := by linarith only [hlo]
  have h0 := Aperanton.CommonWilsonSeed4D.seed_two (β := 0.32957) (by norm_num) (by norm_num)
  have hd : A 2 β - A 2 0.32957 ≤
      192 * ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 4 * |β - 0.32957| :=
    (abs_le.mp (Aperanton.Psychrotes.swapDefect4D_lipschitz su2FundRep 0.32957 β 2)).2
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)] at hd
  push_cast at hd
  have hs : 512 * 2 ≤ period m := by
    have h : (1024 : ℝ) ≤ (period m : ℝ) := by unfold scale at hn; linarith only [hn]
    have hh : 1024 ≤ period m := by exact_mod_cast h
    exact hh
  by_contra! hf
  have h := every_smaller_box hβ m hn hf 2 (by norm_num) hs
  linarith only [h, hd, hhi, h0]
