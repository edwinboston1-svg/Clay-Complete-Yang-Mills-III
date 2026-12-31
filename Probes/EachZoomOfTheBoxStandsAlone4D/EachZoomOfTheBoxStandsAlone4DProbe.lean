/-
  Known answers of the module EachZoomOfTheBoxStandsAlone4D.
  KA1: a step may multiply by a million and lose `0.1049` besides.
  KA2: a step that changes nothing loses less than a tenth where there is a cold box.
  KA3: a hundred steps that lose `1/10` each carry the cold back. Their sum is `10`.
  KA4: a hundred steps that each multiply by eight carry the bar `1/80` back. Their product is
       `8 ^ 100`.
  KA5: the doubling law of the module at Wilson's own weight, at the bar `1/10`.
-/
import Aperanton.EachZoomOfTheBoxStandsAlone4D

set_option linter.style.header false

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.EachZoom4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- KA1 -/
example {s s' : G → ℝ} (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s')
    (loss : ∃ᶠ N : ℕ in atTop,
      swapDefect4D G s 1 (2 * N) ≤ 1000000 * swapDefect4D G s' 1 N + 0.1049) : Cold s :=
  cold_back_through_a_step hs' h ⟨1000000, 0.1049, by norm_num, loss⟩

/-- KA2 -/
example {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (h : Cold s) :
    LosesLessThanATenth s s :=
  (cold_back_iff hs hs h).mp h

/-- KA3 -/
example {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) (h : Cold (s 100))
    (loss : ∀ k < 100, ∀ N, swapDefect4D G (s k) 1 (2 * N)
      ≤ swapDefect4D G (s (k + 1)) 1 N + 1 / 10) : Cold (s 0) :=
  cold_of_each_step hs h (fun k hk ↦ ⟨1, 1 / 10, by norm_num,
    Frequently.of_forall fun N ↦ by rw [one_mul]; exact loss k hk N⟩) 0 (by norm_num)

/-- KA4 -/
example {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {N : ℕ}
    (h : swapDefect4D G (s 100) 1 N ≤ 1 / 80)
    (factor : ∀ k M, swapDefect4D G (s k) 1 (2 * M) ≤ 8 * swapDefect4D G (s (k + 1)) 1 M) :
    swapDefect4D G (s 0) 1 (4 ^ 100 * N) ≤ 1 / 80 :=
  cold_of_each_factor_at_one_box hs h fun k _ _ ↦ factor k _

/-- KA5 -/
example {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    (h : swapDefect4D G (fun u ↦ β * charPlaq G R u) 1 N ≤ 1 / 10) :
    swapDefect4D G (fun u ↦ β * charPlaq G R u) 1 (2 * N) ≤ 19 / 200 := by
  have h1 := defect_double_le (reached_wilson R hβ) N (lt_of_le_of_lt h (by norm_num))
  have h2 := defect_nonneg (reached_wilson R hβ) N
  nlinarith
