import Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D

/-!
# Known answers of `DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D`

K1: at the reading `1 / 700` the base of the bound is `86 · (1 / 700) = 43 / 350`, and it is
below `1 / 8`.
K2: where the box of the side `M` reads zero, the two slabs factor exactly:
`⟨F₁ F₂⟩ = ⟨F₁⟩ ⟨F₂⟩` (both powers of the base zero vanish: the first exponent is positive, the
second is at least one because `M ≤ g' + 1`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonSlabCluster4D
open Aperanton.DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D

example : (86 : ℝ) * (1 / 700) = 43 / 350 := by norm_num

example : (43 / 350 : ℝ) < 1 / 8 := by norm_num

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : ℕ) [NeZero M] (L : ℕ) [NeZero L]
    (h0 : swapDefect4D G (charPlaq G R) β M ≤ 0)
    (p : ZMod L) (ℓ₁ ℓ₂ : List (SliceObs G (slice4 M))) (hne₁ : ℓ₁ ≠ []) (hne₂ : ℓ₂ ≠ [])
    (g g' : ℕ) (hL : ℓ₁.length + g + ℓ₂.length + g' = L) (hg' : M ≤ g' + 1) :
    ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M))
        (fun U ↦ slabFn p ℓ₁ U * slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂ U) =
      ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M)) (slabFn p ℓ₁) *
        ymExpect4D G (charPlaq G R) β (cons4 L (slice4 M))
          (slabFn (p + ((ℓ₁.length + g : ℕ) : ZMod L)) ℓ₂) := by
  have h := box_two_slab_cluster_of_le G R hβ M L h0 (by norm_num) p ℓ₁ ℓ₂ hne₁ hne₂ g g' hL hg'
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have e1 : ((86 : ℝ) * 0) ^ (((g + 1 : ℕ) : ℝ) / (M : ℝ)) = 0 := by
    rw [mul_zero]
    exact Real.zero_rpow (div_pos (by positivity) hMr).ne'
  have e2 : ((86 : ℝ) * 0) ^ ((g' + 1) / M) = 0 := by
    rw [mul_zero]
    exact zero_pow (Nat.div_pos hg' hM).ne'
  rw [e1, e2] at h
  have e3 : slabC ℓ₁ * slabC ℓ₂ * ((0 : ℝ) + 6 * 0) = 0 := by ring
  rw [e3] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
