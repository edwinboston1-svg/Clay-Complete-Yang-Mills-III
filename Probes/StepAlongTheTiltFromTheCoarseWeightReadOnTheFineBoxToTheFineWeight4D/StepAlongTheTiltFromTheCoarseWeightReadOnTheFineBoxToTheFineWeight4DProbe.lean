import Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D

/-!
# Known answers of `StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D`

K1: the path block map reads the configuration that is `1` at every fine link as `1` at every
coarse link.
K2: the path block map reads the fine field `liftField g` as `g`: the lift is a right inverse.
K3: at the setting `0` the coarse weight read on the fine box is the constant `1`.
K4: at the settings `0` and `0` the energy of the tilt is `0`.
K5: the comparison at tilt one does not depend on the colder setting.
K6: the comparison at tilt zero does not depend on the hotter setting.
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} (ℓ : Link4D Nc) :
    pathBlockConf G (1 : Link4D Nf → G) ℓ = 1 := by
  rw [pathBlockConf_apply]
  simp

example {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (g : Link4D Nc → G) :
    pathBlockConf G (Nc := Nc) (liftField (Nf := Nf) g) = g := by
  funext ℓ
  rw [pathBlockConf_apply, liftField_pathFirst hNf, liftField_pathSecond hNf, mul_one]

example {G : Type*} [Group G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    (s : G → ℝ) (U : Link4D Nf → G) : coarseRead G Nc s 0 U = 1 := by
  simp [coarseRead, wilsonBoltzmann4D, wilsonAction4D]

example {G : Type*} [Group G] (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (U : Link4D Nf → G) : readEnergy G Nc s 0 0 U = 0 := by
  simp [readEnergy, wilsonAction4D]

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (b b' : ℝ) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] : readDefect G s b β N 1 = readDefect G s b' β N 1 := by
  rw [readDefect_one G s b hβ N, readDefect_one G s b' hβ N]

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : 0 ≤ b)
    (β β' : ℝ) (N : ℕ) [NeZero N] : readDefect G s b β N 0 = readDefect G s b β' N 0 := by
  rw [readDefect_zero G hs hb β N, readDefect_zero G hs hb β' N]
