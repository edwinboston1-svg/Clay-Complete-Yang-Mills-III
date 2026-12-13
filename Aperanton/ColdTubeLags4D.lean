/-
  Aperanton/ColdTubeLags4D.lean -- UNDER ONE COLD BOX, ON THE CUBIC TORUS `cube4 (2M)`: THE SUM,
  OVER THE LAGS `1 ≤ j < M`, OF THE SQUARE ROOTS OF THE COVARIANCES OF THE SLICE SUMS OF A TUBE AT
  THE MIRRORED TIMES `-j` AND `j - 1` IS AT MOST `2 C (1 + 2 / (1 - q))`,
  `C = 3 (2ρ + 1)^3 (3d + 2)`, `q = (17/20)^(1/(4 N₀))`: A NUMBER FREE OF THE DOUBLINGS, OF THE
  COUPLING AND OF THE CENTRE OF THE TUBE.

  The page: DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md,
  section 20.4 (staked before this module, commit 1530663660), rows TG1 to TG5; the desk proof is
  that page's 20.3.  It is the row "in 3a" of the chain of the slope page's section 77 for the
  record's 5.1 (ii).  Seat iii-44, 2026-11-19.

  The objects are seat iii-6f's: `LayerTubeResponse4D.tubeSlice`, `tubeSliceSum`,
  `card_tubeSlice_le`, and `LayerMirror4D.tubeSliceSum_reflShift`, which is imported and neither
  copied nor proved again.

  Part 1.  TG1 `tubeSliceSum_shift0`, `tubeSliceSum_shift0_refl`: the slice sum of the tube under
           a time shift, and under a time shift of the reflected configuration;
           `ymExpect4D_tubeSliceSum_eq`: its mean does not depend on the slice.
  Part 2.  TG2 `exists_inr_of_space`; `tubeConst`; `tubeOne` (the slice sum at the slice `1` of
           the box `cons4 (2M) (fun _ ↦ 2M)`, as a named function); `isWinPoly_tubeSlice_one`: it
           is ONE window function of the kernel's class, with the constant `tubeConst d ρ`, which
           does not depend on the box; `tubeSlice_one_shift_posHalf`; `abs_tubeSliceSum_le`.
  Part 3.  TG3 `lagCov` and `lagCov_reflect`: on a box of time extent `2M`, the translation of
           the time by `M` carries the lag `j` to the lag `M + 1 - j`.
  Part 4.  TG4 `cold_tube_lag_sq_le` (a near lag, under the cold box) and `lagCov_abs_le` (every
           lag, no cold box).
  Part 5.  TG5 `cold_tube_lag_sqrt_le`, `cold_tube_lag_sqrt_le_far`, `cold_tube_lag_sum_le`.

  THE HYPOTHESIS.  TG4's first statement and TG5 take ONE COLD BOX,
  `swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80`, the hypothesis of `ColdPairCluster4D`, which they
  compose.  Parts 1 to 3 and `lagCov_abs_le` take none.  No statement proves a cold box at any
  coupling.  No gap and no limit is a hypothesis.  TG5 asks `1 ≤ k`: the far lags go through
  `lagCov_reflect`, and at an odd `M` the lag `2 j = M + 1` is covered by neither side.

  What is NOT in this module.  The reflection through a layer for functions of the configuration
  and the assembly of the chain.  The floor of the lattice variance.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdPairCluster4D
import Aperanton.ColdPairTail4D
import Aperanton.LayerMirror4D
import Aperanton.CubeMeshContraction4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.ColdTubeLags4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.PlaquetteSliceCumulant4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.CubeFieldWindow4D Aperanton.SiteReflectionSchwarz4D
open Aperanton.ColdPairCluster4D Aperanton.ColdPairTail4D
open Aperanton.SpaceFarSum4D Aperanton.LayerTubeResponse4D Aperanton.LayerMirror4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. The slice sum of the tube under the time shifts and the reflection -/

section Laws

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **TG1. THE SLICE SUM OF THE TUBE UNDER A TIME SHIFT.**  From `tubeSliceSum_reflShift`, twice:
a time shift is the site reflection of a time shift of the reflected configuration. -/
theorem tubeSliceSum_shift0 {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (j : ℤ)
    (U : Link4D N → G) :
    tubeSliceSum s x₀ ρ t (shift0Conf j U) =
      tubeSliceSum s x₀ ρ (t + ((j : ℤ) : ZMod (N 0))) U := by
  have h1 : shift0Conf j U = reflLinkConfig0 (shift0Conf (-j) (reflLinkConfig0 U)) := by
    have h := shift0Conf_reflLinkConfig0 j (reflLinkConfig0 U)
    rw [reflLinkConfig0_involutive] at h
    exact h
  have e : (((0 : ℤ) : ZMod (N 0)) - ((((-j : ℤ)) : ZMod (N 0)) - t)) =
      t + ((j : ℤ) : ZMod (N 0)) := by
    push_cast
    ring
  calc tubeSliceSum s x₀ ρ t (shift0Conf j U)
      = tubeSliceSum s x₀ ρ t (reflLinkConfig0 (shift0Conf (-j) (reflLinkConfig0 U))) := by
        rw [← h1]
    _ = tubeSliceSum s x₀ ρ ((((-j : ℤ)) : ZMod (N 0)) - t) (reflLinkConfig0 U) :=
        tubeSliceSum_reflShift hs_conj hs_inv x₀ ρ t (-j) (reflLinkConfig0 U)
    _ = tubeSliceSum s x₀ ρ ((((-j : ℤ)) : ZMod (N 0)) - t)
          (reflLinkConfig0 (shift0Conf 0 U)) := by
        rw [shift0Conf_zero]
    _ = tubeSliceSum s x₀ ρ
          (((0 : ℤ) : ZMod (N 0)) - ((((-j : ℤ)) : ZMod (N 0)) - t)) U :=
        tubeSliceSum_reflShift hs_conj hs_inv x₀ ρ _ 0 U
    _ = tubeSliceSum s x₀ ρ (t + ((j : ℤ) : ZMod (N 0))) U := by
        rw [e]

/-- **TG1. THE SLICE SUM OF THE TUBE UNDER A TIME SHIFT OF THE REFLECTED CONFIGURATION.** -/
theorem tubeSliceSum_shift0_refl {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) (j : ℤ)
    (U : Link4D N → G) :
    tubeSliceSum s x₀ ρ t (shift0Conf j (reflLinkConfig0 U)) =
      tubeSliceSum s x₀ ρ (-(t + ((j : ℤ) : ZMod (N 0)))) U := by
  have e : ((((-j : ℤ)) : ZMod (N 0)) - t) = -(t + ((j : ℤ) : ZMod (N 0))) := by
    push_cast
    ring
  rw [shift0Conf_reflLinkConfig0, tubeSliceSum_reflShift hs_conj hs_inv x₀ ρ t (-j) U, e]

/-- The mean of the slice sum of the tube does not depend on the slice. -/
theorem ymExpect4D_tubeSliceSum_eq {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (x₀ : Site4D N) (ρ : ℕ) (t t' : ZMod (N 0)) :
    ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t U) =
      ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ t' U) := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (t - t')
  have e : t' + (t - t') = t := by ring
  have hfun : (fun U : Link4D N → G ↦ tubeSliceSum s x₀ ρ t U) =
      fun U ↦ (fun V : Link4D N → G ↦ tubeSliceSum s x₀ ρ t' V) (shift0Conf z U) := by
    funext U
    show tubeSliceSum s x₀ ρ t U = tubeSliceSum s x₀ ρ t' (shift0Conf z U)
    rw [tubeSliceSum_shift0 hs_conj hs_inv, hz, e]
  rw [hfun]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_shift0Conf G s β N z
    (fun V : Link4D N → G ↦ tubeSliceSum s x₀ ρ t' V)

end Laws

/-! ## Part 2. The slice sum at the slice `1` is one window function -/

/-- **TG2.** A plaquette of space of the box `cons4 L Ms` is the image, under the kernel's
`plaqSplitEquiv`, of its time and of a plaquette of the spatial torus. -/
theorem exists_inr_of_space {L : ℕ} {Ms : Fin 3 → ℕ} (p : Plaquette4D (cons4 L Ms))
    (hp : p.2.1.1 ≠ 0) :
    ∃ q : Plaquette3D Ms, p = plaqSplitEquiv L Ms (Sum.inr (p.1 0, q)) := by
  obtain ⟨z, rfl⟩ := (plaqSplitEquiv L Ms).surjective p
  rcases z with ⟨t, x, a⟩ | ⟨t, x, ab⟩
  · rw [plaqSplitEquiv_inl] at hp
    exact absurd rfl hp
  · exact ⟨(x, ab), rfl⟩

/-- The constant of the slice sum of a tube of radius `ρ` as a window function: at most
`3 (2ρ + 1)^3` plaquettes, each of constant `3d + 2`.  It does not depend on the box. -/
def tubeConst (d ρ : ℕ) : ℝ := ((3 * (2 * ρ + 1) ^ 3 : ℕ) : ℝ) * (3 * (d : ℝ) + 2)

theorem tubeConst_nonneg (d ρ : ℕ) : 0 ≤ tubeConst d ρ := by
  unfold tubeConst
  positivity

/-- The slice sum of the tube at the slice `1` of the box `cons4 (2M) (fun _ ↦ 2M)`. -/
def tubeOne {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ)
    (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) : ℝ :=
  tubeSliceSum (charPlaq G R) x₀ ρ
    (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) U

/-- **TG2. THE SLICE SUM AT THE SLICE `1` IS ONE WINDOW FUNCTION**, with a constant that does not
depend on the box. -/
theorem isWinPoly_tubeSlice_one {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (M : ℕ) [NeZero M] (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) :
    IsWinPoly G R β 1 1 (tubeConst d ρ) (tubeOne R M x₀ ρ) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hwL : 1 + 1 ≤ 2 * M := by omega
  have hmem : ∀ p ∈ tubeSlice x₀ ρ
        (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)),
      IsWinPoly G R β 1 1 (3 * (d : ℝ) + 2)
        (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
          charPlaq G R (plaquetteHolonomy4D U p)) := by
    intro p hp
    rw [mem_tubeSlice_iff] at hp
    obtain ⟨q, hq⟩ := exists_inr_of_space p hp.1.2
    rw [hp.1.1] at hq
    rw [hq]
    exact isWinPoly_charPlaq_slice R hβ 1 (Nat.zero_le 1) hwL q
  have hsum := IsWinPoly.sum (G := G) R β 1 1 hwL
    (tubeSlice x₀ ρ (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)))
    (fun _ ↦ 3 * (d : ℝ) + 2)
    (fun p (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) ↦
      charPlaq G R (plaquetteHolonomy4D U p)) hmem
  have hcard := card_tubeSlice_le x₀ ρ
    (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))
  have h0 : (0 : ℝ) ≤ 3 * (d : ℝ) + 2 := by positivity
  have hC : ∑ _p ∈ tubeSlice x₀ ρ
        (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)),
      (3 * (d : ℝ) + 2) ≤ tubeConst d ρ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold tubeConst
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0
  exact hsum.mono hC

/-- The slice sum at the slice `1` is continuous. -/
theorem continuous_tubeOne {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) :
    Continuous (tubeOne R M x₀ ρ) :=
  continuous_sum_plaqValue (continuous_charPlaq G R)
    (tubeSlice x₀ ρ (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)))

/-- **TG2.** The slice sum at the slice `1`, read `a` steps up, does not read the negative half
when `1 + a ≤ M`. -/
theorem tubeSlice_one_shift_posHalf {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) (a : ℕ) (ha : 1 + a ≤ M)
    (U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G)
    (hUV : ∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
      ¬ isNegHalfLink M e → U e = V e) :
    tubeOne R M x₀ ρ (shift0Conf (a : ℤ) U) = tubeOne R M x₀ ρ (shift0Conf (a : ℤ) V) := by
  unfold tubeOne tubeSliceSum
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_tubeSlice_iff] at hp
  obtain ⟨q, hq⟩ := exists_inr_of_space p hp.1.2
  rw [hp.1.1] at hq
  rw [hq]
  exact slicePlaq_shift_posHalf R M q a ha U V hUV

/-- The slice sum at the slice `1` read `a` steps up is the slice sum at the slice `1 + a`. -/
theorem tubeOne_shift {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) (a : ℕ)
    (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) :
    tubeOne R M x₀ ρ (shift0Conf (a : ℤ) U) =
      tubeSliceSum (charPlaq G R) x₀ ρ
        (((1 + a : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) U := by
  unfold tubeOne
  rw [tubeSliceSum_shift0 (charPlaq_conj G R) (charPlaq_inv G R), Int.cast_natCast,
    ← Nat.cast_add, Nat.add_zero]

/-- The slice sum at the slice `1` read `a` steps up on the reflected configuration is the slice
sum at the slice `-(1 + a)`. -/
theorem tubeOne_shift_refl {d : ℕ} (R : ContUnitaryRep G d) (M : ℕ) [NeZero M]
    (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) (a : ℕ)
    (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) :
    tubeOne R M x₀ ρ (shift0Conf (a : ℤ) (reflLinkConfig0 U)) =
      tubeSliceSum (charPlaq G R) x₀ ρ
        (-(((1 + a : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) U := by
  unfold tubeOne
  rw [tubeSliceSum_shift0_refl (charPlaq_conj G R) (charPlaq_inv G R), Int.cast_natCast,
    ← Nat.cast_add, Nat.add_zero]

/-- Every slice sum of the tube is at most the constant, in absolute value. -/
theorem abs_tubeSliceSum_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (M : ℕ)
    [NeZero M] (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ)
    (t : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))
    (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) :
    |tubeSliceSum (charPlaq G R) x₀ ρ t U| ≤ tubeConst d ρ := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hwL : 1 + 1 ≤ 2 * M := by omega
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective
    (t - (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)))
  have h : |tubeOne R M x₀ ρ (shift0Conf z U)| ≤ tubeConst d ρ :=
    (isWinPoly_tubeSlice_one R hβ M x₀ ρ).abs_le hβ.le hwL (shift0Conf z U)
  have e : (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) +
      (t - (((1 + 0 : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) = t := by
    ring
  unfold tubeOne at h
  rw [tubeSliceSum_shift0 (charPlaq_conj G R) (charPlaq_inv G R), hz, e] at h
  exact h

/-! ## Part 3. The covariance of the two mirrored slices, and its reflection in the lag -/

section LagCov

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **TG3. THE COVARIANCE OF THE SLICE SUMS OF THE TUBE AT THE MIRRORED TIMES `-j` AND `j - 1`.**
By seat iii-6f's `tubeSliceSum_reflShift` at `-1` it is the reflected variance of the slice
`j - 1` through the layer between the slices `-1` and `0`. -/
def lagCov (s : G → ℝ) (β : ℝ) (x₀ : Site4D N) (ρ : ℕ) (j : ℕ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) U *
      tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) U) -
    ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) U) ^ 2

/-- **TG3. THE TRANSLATION OF THE TIME BY `M` ON A BOX OF TIME EXTENT `2M`** carries the lag `j`
to the lag `M + 1 - j`. -/
theorem lagCov_reflect {M : ℕ} (hN0 : N 0 = 2 * M) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (x₀ : Site4D N) (ρ : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    lagCov s β x₀ ρ j = lagCov s β x₀ ρ (M + 1 - j) := by
  have h2M : ((2 * M : ℕ) : ZMod (N 0)) = 0 := by
    rw [← hN0]
    exact ZMod.natCast_self (N 0)
  have hMM : ((M : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0)) = 0 := by
    have h' := h2M
    push_cast at h'
    linear_combination h'
  have hij : ((M + 1 - j : ℕ) : ZMod (N 0)) =
      ((M : ℕ) : ZMod (N 0)) + 1 - ((j : ℕ) : ZMod (N 0)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have e1 : -(((M + 1 - j : ℕ)) : ZMod (N 0)) =
      ((j : ℕ) : ZMod (N 0)) - 1 + ((M : ℕ) : ZMod (N 0)) := by
    rw [hij]
    linear_combination -hMM
  have e2 : (((M + 1 - j : ℕ)) : ZMod (N 0)) - 1 =
      -((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0)) := by
    rw [hij]
    ring
  have hpair : ymExpect4D G s β N
        (fun U ↦ tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1 + ((M : ℕ) : ZMod (N 0))) U *
          tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0))) U) =
      ymExpect4D G s β N
        (fun U ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) U *
          tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) U) := by
    have hfun : (fun U : Link4D N → G ↦
          tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1 + ((M : ℕ) : ZMod (N 0))) U *
            tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0))) U) =
        fun U ↦ (fun V : Link4D N → G ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) V *
          tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) V) (shift0Conf ((M : ℕ) : ℤ) U) := by
      funext U
      show tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1 + ((M : ℕ) : ZMod (N 0))) U *
          tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0))) U =
        tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) (shift0Conf ((M : ℕ) : ℤ) U) *
          tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) (shift0Conf ((M : ℕ) : ℤ) U)
      rw [tubeSliceSum_shift0 hs_conj hs_inv x₀ ρ (-((j : ℕ) : ZMod (N 0))),
        tubeSliceSum_shift0 hs_conj hs_inv x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1), Int.cast_natCast]
      exact mul_comm _ _
    rw [hfun]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_shift0Conf G s β N ((M : ℕ) : ℤ)
      (fun V : Link4D N → G ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0))) V *
        tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) V)
  have hmean : ymExpect4D G s β N
        (fun U ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0))) U) =
      ymExpect4D G s β N (fun U ↦ tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1) U) :=
    ymExpect4D_tubeSliceSum_eq hs_conj hs_inv β x₀ ρ _ _
  have hR : lagCov s β x₀ ρ (M + 1 - j) =
      ymExpect4D G s β N
          (fun U ↦ tubeSliceSum s x₀ ρ (((j : ℕ) : ZMod (N 0)) - 1 + ((M : ℕ) : ZMod (N 0))) U *
            tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0))) U) -
        ymExpect4D G s β N
          (fun U ↦ tubeSliceSum s x₀ ρ (-((j : ℕ) : ZMod (N 0)) + ((M : ℕ) : ZMod (N 0))) U) ^ 2 := by
    unfold lagCov
    rw [e1, e2]
  rw [hR, hpair, hmean]
  rfl

end LagCov

/-! ## Part 4. A near lag under the cold box, and every lag by the sup bound -/

/-- **TG4. A NEAR LAG, UNDER THE COLD BOX.**  For `2 ≤ j` and `2 j ≤ M`: the one-sided cluster
bound of `ColdPairCluster4D` at the window function of Part 2, read `j - 1` and `j - 2` steps
up. -/
theorem cold_tube_lag_sq_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ) (M : ℕ)
    [NeZero M] (hM : M = 2 ^ k * N₀) (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (ρ : ℕ) (j : ℕ) (hj2 : 2 ≤ j) (hjM : 2 * j ≤ M) :
    lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j ^ 2 ≤
      tubeConst d ρ ^ 2 * (tubeConst d ρ ^ 2 *
        ((17 / 20 : ℝ) ^ (((2 * (j - 2) : ℕ) : ℝ) / (N₀ : ℝ)) +
          12 * (17 / 20 : ℝ) ^ (2 ^ k))) := by
  have hF := isWinPoly_tubeSlice_one R hβ M x₀ ρ
  have hFc := continuous_tubeOne R M x₀ ρ
  have key := cold_pair_cov_sq_le_one R hβ.le hN₀ hcold k M hM hF hFc hF hFc (j - 1) (j - 2)
    (by omega)
    (fun U V hUV ↦ tubeSlice_one_shift_posHalf R M x₀ ρ (j - 1) (by omega) U V hUV)
    (fun U V hUV ↦ tubeSlice_one_shift_posHalf R M x₀ ρ (j - 2) (by omega) U V hUV)
  simp only [tubeOne_shift_refl] at key
  simp only [tubeOne_shift] at key
  have e1 : 1 + (j - 1) = j := by omega
  have e2 : (((1 + (j - 2) : ℕ)) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) =
      ((j : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) - 1 := by
    have e3 : 1 + (j - 2) = j - 1 := by omega
    rw [e3, Nat.cast_sub (by omega), Nat.cast_one]
  rw [e1, e2] at key
  have hmean : ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
        (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
          ((j : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) U) =
      ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
        (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
          (((j : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) - 1) U) :=
    ymExpect4D_tubeSliceSum_eq (charPlaq_conj G R) (charPlaq_inv G R) β x₀ ρ _ _
  rw [hmean, ← sq] at key
  unfold lagCov
  exact key

/-- **TG4. EVERY LAG, BY THE SUP BOUND.**  No cold box. -/
theorem lagCov_abs_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) (M : ℕ)
    [NeZero M] (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) (j : ℕ) :
    |lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j| ≤
      2 * tubeConst d ρ ^ 2 := by
  have hs := continuous_charPlaq G R
  have hC0 := tubeConst_nonneg d ρ
  have hc : ∀ t : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0),
      Continuous (fun U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G ↦
        tubeSliceSum (charPlaq G R) x₀ ρ t U) :=
    fun t ↦ continuous_sum_plaqValue hs (tubeSlice x₀ ρ t)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ymExpect4D G (charPlaq G R) β
      (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
      (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
          (-((j : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0))) U *
        tubeSliceSum (charPlaq G R) x₀ ρ
          (((j : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) - 1) U) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ymExpect4D G (charPlaq G R) β
      (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
      (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
          (((j : ℕ) : ZMod (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0)) - 1) U) := ⟨_, rfl⟩
  have h1 : |X| ≤ tubeConst d ρ * tubeConst d ρ := by
    rw [hX]
    refine Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β _ ((hc _).mul (hc _))
      fun U ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [abs_mul]
    exact mul_le_mul (abs_tubeSliceSum_le R hβ M x₀ ρ _ U) (abs_tubeSliceSum_le R hβ M x₀ ρ _ U)
      (abs_nonneg _) hC0
  have h2 : |m| ≤ tubeConst d ρ := by
    rw [hm]
    exact Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β _ (hc _)
      fun U ↦ abs_tubeSliceSum_le R hβ M x₀ ρ _ U
  have hlag : lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j =
      X - m ^ 2 := by
    rw [hX, hm]
    rfl
  rw [hlag]
  calc |X - m ^ 2| ≤ |X| + |m ^ 2| := abs_sub _ _
    _ = |X| + |m| * |m| := by rw [sq, abs_mul]
    _ ≤ tubeConst d ρ * tubeConst d ρ + tubeConst d ρ * tubeConst d ρ :=
        add_le_add h1 (mul_self_le_mul_self (abs_nonneg m) h2)
    _ = 2 * tubeConst d ρ ^ 2 := by ring

/-! ## Part 5. The square roots, and their sum over the lags -/

private lemma geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  have h := geom_sum_mul q n
  have h' : (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := by linear_combination -h
  rw [le_div_iff₀ hpos, h']
  linarith [pow_nonneg hq0 n]

/-- **TG5. THE SQUARE ROOT AT A NEAR LAG.**  The term for the way round is absorbed: the depth
`j - 2` is at most half the box, so `r^(2^k) ≤ r^(2 (j - 2) / N₀)`. -/
theorem cold_tube_lag_sqrt_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ) (M : ℕ)
    [NeZero M] (hM : M = 2 ^ k * N₀) (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
    (ρ : ℕ) (j : ℕ) (hj2 : 2 ≤ j) (hjM : 2 * j ≤ M) :
    Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j) ≤
      2 * tubeConst d ρ * tailRate N₀ ^ (2 * (j - 2)) := by
  have hC0 := tubeConst_nonneg d ρ
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have key := cold_tube_lag_sq_le R hβ hN₀ hcold k M hM x₀ ρ j hj2 hjM
  have hNR : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hexp : (((2 * (j - 2) : ℕ)) : ℝ) / (N₀ : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    rw [div_le_iff₀ hNR]
    have h1 : 2 * (j - 2) ≤ M := by omega
    rw [hM] at h1
    exact_mod_cast h1
  have hw : (17 / 20 : ℝ) ^ (2 ^ k) ≤
      (17 / 20 : ℝ) ^ (((2 * (j - 2) : ℕ) : ℝ) / (N₀ : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = tailRate N₀ ^ (2 * (j - 2)) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact pow_nonneg hq0 _
  have e4 : 4 * (2 * (j - 2)) = 2 * (j - 2) * 4 := by ring
  have hu : (17 / 20 : ℝ) ^ (((2 * (j - 2) : ℕ) : ℝ) / (N₀ : ℝ)) = Y ^ 4 := by
    rw [hY, tailRate_pow hN₀ (2 * (j - 2)), e4, pow_mul]
  rw [hu] at key hw
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = tubeConst d ρ := ⟨_, rfl⟩
  rw [← hC] at key hC0 ⊢
  rw [← hY]
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j :=
    ⟨_, rfl⟩
  rw [← hX] at key ⊢
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hY4 : 0 ≤ Y ^ 4 := pow_nonneg hY0 4
  have h13 : Y ^ 4 + 12 * (17 / 20 : ℝ) ^ (2 ^ k) ≤ 13 * Y ^ 4 := by linarith
  have hstep : C ^ 2 * (C ^ 2 * (Y ^ 4 + 12 * (17 / 20 : ℝ) ^ (2 ^ k))) ≤
      C ^ 2 * (C ^ 2 * (13 * Y ^ 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h13 hC2) hC2
  have hpos : 0 ≤ C ^ 2 * (C ^ 2 * Y ^ 4) := mul_nonneg hC2 (mul_nonneg hC2 hY4)
  have e16 : (4 * C ^ 2 * Y ^ 2) ^ 2 =
      C ^ 2 * (C ^ 2 * (13 * Y ^ 4)) + 3 * (C ^ 2 * (C ^ 2 * Y ^ 4)) := by ring
  have hsq : X ^ 2 ≤ (4 * C ^ 2 * Y ^ 2) ^ 2 := by
    rw [e16]
    linarith
  have hb0 : 0 ≤ 4 * C ^ 2 * Y ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hC2) (sq_nonneg Y)
  have habs : |X| ≤ 4 * C ^ 2 * Y ^ 2 := abs_le_of_sq_le_sq hsq hb0
  have hXle : X ≤ (2 * C * Y) ^ 2 := by
    have e : (2 * C * Y) ^ 2 = 4 * C ^ 2 * Y ^ 2 := by ring
    rw [e]
    exact (le_abs_self X).trans habs
  calc Real.sqrt X ≤ Real.sqrt ((2 * C * Y) ^ 2) := Real.sqrt_le_sqrt hXle
    _ = 2 * C * Y := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hC0) hY0)

/-- **TG5. THE SQUARE ROOT AT A FAR LAG**, through `lagCov_reflect`.  It asks `1 ≤ k`: `M` is
even, so `M < 2 j` gives `2 (M + 1 - j) ≤ M`. -/
theorem cold_tube_lag_sqrt_le_far {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    (x₀ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))) (ρ : ℕ) (j : ℕ) (hjM2 : M < 2 * j)
    (hj : j + 1 ≤ M) :
    Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j) ≤
      2 * tubeConst d ρ * tailRate N₀ ^ (2 * (M - 1 - j)) := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    rw [hk', pow_succ, Nat.add_sub_cancel (k - 1) 1]
    ring
  have hm : M = 2 * (2 ^ (k - 1) * N₀) := by
    rw [hM, h2k]
    ring
  have hrefl := lagCov_reflect (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (M := M) rfl
    (charPlaq_conj G R) (charPlaq_inv G R) β x₀ ρ (j := j) (by omega) (by omega)
  rw [hrefl]
  have h := cold_tube_lag_sqrt_le R hβ hN₀ hcold k M hM x₀ ρ (M + 1 - j) (by omega) (by omega)
  have e : 2 * (M + 1 - j - 2) = 2 * (M - 1 - j) := by omega
  rw [e] at h
  exact h

/-- The sum over the lags on the box where the cluster inequality lives. -/
theorem cold_tube_lag_sum_le_of_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (hN : N = cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (x₀ : Site4D N)
    (ρ : ℕ) :
    ∑ j ∈ Finset.Ico 1 M, Real.sqrt (lagCov (N := N) (charPlaq G R) β x₀ ρ j) ≤
      2 * tubeConst d ρ * (1 + 2 / (1 - tailRate N₀)) := by
  subst hN
  have hC0 := tubeConst_nonneg d ρ
  have h2C : 0 ≤ 2 * tubeConst d ρ := mul_nonneg (by norm_num) hC0
  have hq0 : 0 ≤ tailRate N₀ := (tailRate_pos N₀).le
  have hq1 : tailRate N₀ < 1 := tailRate_lt_one hN₀
  have hM2 : 2 ≤ M := by
    have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h3 : 2 ^ k ≤ 2 ^ k * N₀ := Nat.le_mul_of_pos_right _ hN₀
    omega
  have hterm : ∀ j ∈ Finset.Ico 2 M,
      Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j) ≤
        2 * tubeConst d ρ * (tailRate N₀ ^ (j - 2) + tailRate N₀ ^ (M - 1 - j)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have ha0 : 0 ≤ tailRate N₀ ^ (j - 2) := pow_nonneg hq0 _
    have hb0 : 0 ≤ tailRate N₀ ^ (M - 1 - j) := pow_nonneg hq0 _
    by_cases hnear : 2 * j ≤ M
    · have h := cold_tube_lag_sqrt_le R hβ hN₀ hcold k M hM x₀ ρ j hj.1 hnear
      have hpow : tailRate N₀ ^ (2 * (j - 2)) ≤ tailRate N₀ ^ (j - 2) :=
        pow_le_pow_of_le_one hq0 hq1.le (by omega)
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) h2C)
    · have h := cold_tube_lag_sqrt_le_far R hβ hN₀ hcold k hk M hM x₀ ρ j (by omega) (by omega)
      have hpow : tailRate N₀ ^ (2 * (M - 1 - j)) ≤ tailRate N₀ ^ (M - 1 - j) :=
        pow_le_pow_of_le_one hq0 hq1.le (by omega)
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) h2C)
  have h1 : Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β
      x₀ ρ 1) ≤ 2 * tubeConst d ρ := by
    have habs := lagCov_abs_le R hβ M x₀ ρ 1
    have hle : lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ 1 ≤
        (2 * tubeConst d ρ) ^ 2 := by
      have h' := (abs_le.mp habs).2
      nlinarith [sq_nonneg (tubeConst d ρ)]
    calc Real.sqrt _ ≤ Real.sqrt ((2 * tubeConst d ρ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * tubeConst d ρ := Real.sqrt_sq h2C
  have hg1 : ∑ j ∈ Finset.Ico 2 M, tailRate N₀ ^ (j - 2) ≤ 1 / (1 - tailRate N₀) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ n ∈ Finset.range (M - 2), tailRate N₀ ^ (2 + n - 2)
        = ∑ n ∈ Finset.range (M - 2), tailRate N₀ ^ n :=
          Finset.sum_congr rfl fun n _ ↦ by rw [Nat.add_sub_cancel_left]
      _ ≤ 1 / (1 - tailRate N₀) := geom_sum_le hq0 hq1 _
  have hg2 : ∑ j ∈ Finset.Ico 2 M, tailRate N₀ ^ (M - 1 - j) ≤ 1 / (1 - tailRate N₀) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ n ∈ Finset.range (M - 2), tailRate N₀ ^ (M - 1 - (2 + n))
        = ∑ n ∈ Finset.range (M - 2), tailRate N₀ ^ (M - 2 - 1 - n) :=
          Finset.sum_congr rfl fun n _ ↦ by
            have e : M - 1 - (2 + n) = M - 2 - 1 - n := by omega
            rw [e]
      _ = ∑ n ∈ Finset.range (M - 2), tailRate N₀ ^ n :=
          Finset.sum_range_reflect (fun i ↦ tailRate N₀ ^ i) (M - 2)
      _ ≤ 1 / (1 - tailRate N₀) := geom_sum_le hq0 hq1 _
  have hrest : ∑ j ∈ Finset.Ico 2 M,
      Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j) ≤
        2 * tubeConst d ρ * (2 / (1 - tailRate N₀)) := by
    calc ∑ j ∈ Finset.Ico 2 M,
          Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j)
        ≤ ∑ j ∈ Finset.Ico 2 M,
            2 * tubeConst d ρ * (tailRate N₀ ^ (j - 2) + tailRate N₀ ^ (M - 1 - j)) :=
          Finset.sum_le_sum hterm
      _ = 2 * tubeConst d ρ * (∑ j ∈ Finset.Ico 2 M, tailRate N₀ ^ (j - 2) +
            ∑ j ∈ Finset.Ico 2 M, tailRate N₀ ^ (M - 1 - j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * tubeConst d ρ * (1 / (1 - tailRate N₀) + 1 / (1 - tailRate N₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add hg1 hg2) h2C
      _ = 2 * tubeConst d ρ * (2 / (1 - tailRate N₀)) := by ring
  have h1M : 1 < M := by omega
  have e11 : (1 : ℕ) + 1 = 2 := rfl
  rw [Finset.sum_eq_sum_Ico_succ_bot h1M, e11]
  calc Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ 1) +
        ∑ j ∈ Finset.Ico 2 M,
          Real.sqrt (lagCov (N := cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (charPlaq G R) β x₀ ρ j)
      ≤ 2 * tubeConst d ρ + 2 * tubeConst d ρ * (2 / (1 - tailRate N₀)) := add_le_add h1 hrest
    _ = 2 * tubeConst d ρ * (1 + 2 / (1 - tailRate N₀)) := by ring

/-- **TG5. THE SUM OVER THE LAGS IS AT MOST A NUMBER FREE OF THE DOUBLINGS.**  On `cube4 (2M)`,
`M = 2^k N₀`, `k ≥ 1`, at every coupling `β > 0` at which the box of side `N₀` is cold, for every
centre `x₀` and every radius `ρ` of the tube. -/
theorem cold_tube_lag_sum_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β) {N₀ : ℕ}
    (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ) (hk : 1 ≤ k)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (x₀ : Site4D (cube4 (2 * M))) (ρ : ℕ) :
    ∑ j ∈ Finset.Ico 1 M,
        Real.sqrt (lagCov (N := cube4 (2 * M)) (charPlaq G R) β x₀ ρ j) ≤
      2 * tubeConst d ρ * (1 + 2 / (1 - tailRate N₀)) :=
  cold_tube_lag_sum_le_of_box R hβ hN₀ hcold k hk M hM
    (Aperanton.CubeMeshContraction4D.cube4_eq_cons4 (2 * M)) x₀ ρ

end

end Aperanton.ColdTubeLags4D

#print axioms Aperanton.ColdTubeLags4D.tubeSliceSum_shift0
#print axioms Aperanton.ColdTubeLags4D.tubeSliceSum_shift0_refl
#print axioms Aperanton.ColdTubeLags4D.ymExpect4D_tubeSliceSum_eq
#print axioms Aperanton.ColdTubeLags4D.exists_inr_of_space
#print axioms Aperanton.ColdTubeLags4D.tubeConst_nonneg
#print axioms Aperanton.ColdTubeLags4D.isWinPoly_tubeSlice_one
#print axioms Aperanton.ColdTubeLags4D.continuous_tubeOne
#print axioms Aperanton.ColdTubeLags4D.tubeSlice_one_shift_posHalf
#print axioms Aperanton.ColdTubeLags4D.tubeOne_shift
#print axioms Aperanton.ColdTubeLags4D.tubeOne_shift_refl
#print axioms Aperanton.ColdTubeLags4D.abs_tubeSliceSum_le
#print axioms Aperanton.ColdTubeLags4D.lagCov_reflect
#print axioms Aperanton.ColdTubeLags4D.cold_tube_lag_sq_le
#print axioms Aperanton.ColdTubeLags4D.lagCov_abs_le
#print axioms Aperanton.ColdTubeLags4D.cold_tube_lag_sqrt_le
#print axioms Aperanton.ColdTubeLags4D.cold_tube_lag_sqrt_le_far
#print axioms Aperanton.ColdTubeLags4D.cold_tube_lag_sum_le_of_box
#print axioms Aperanton.ColdTubeLags4D.cold_tube_lag_sum_le
