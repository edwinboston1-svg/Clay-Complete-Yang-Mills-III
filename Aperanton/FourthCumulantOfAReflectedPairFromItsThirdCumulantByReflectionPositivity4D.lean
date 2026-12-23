/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WilsonTimeSymmetries4D

/-!
# The fourth cumulant of a reflected pair from its third cumulant, by reflection positivity

Namespace
`Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The Wilson mean `ymExpect4D G s β N` on a periodic lattice whose time side is even,
`N 0 = 2 n`, at every coupling `β`, for a continuous class function `s` with `s u⁻¹ = s u`; the
time reflection `reflLinkConfig0` of the configurations; reflection positivity
`ymExpect4D_site_reflection_positive` (root 116) and the invariance of the mean under the
reflection, `ymExpect4D_reflLinkConfig0`.

## What it proves

`ReadsUpperHalf n F`: `F` takes one value on two configurations that agree on every link outside
the lower half. `reflPairing s β N F H` is the mean of `F (θ U) * H U`, `θ` the reflection.

* `reflPairing_comm`, `reflPairing_self_nonneg`, `reflPairing_add_smul_self`: the pairing is
  symmetric, it is not negative on a continuous function that reads the upper half, and on
  `F + t H` it is the quadratic `⟨H, H⟩ t² + 2 ⟨F, H⟩ t + ⟨F, F⟩`.
* `reflPairing_sq_le`: THE INEQUALITY OF THE PAIRING. For continuous `F`, `H` that read the upper
  half, `⟨F, H⟩² ≤ ⟨F, F⟩ ⟨H, H⟩`.
* `reflPairing_centredProduct_self`, `reflPairing_centredProduct`: for the product `A B` less its
  mean `c`: `⟨A B - c, A B - c⟩ = E[θA θB A B] - c²` and `⟨A B - c, D⟩ = E[θA θB D] - c E[D]`.
* `reflCumulant3 A B D = E[θA θB D] - E[A B] E[D]` and
  `reflCumulant4 A B = E[θA θB A B] - E[A B]² - ⟨A, A⟩ ⟨B, B⟩ - ⟨A, B⟩ ⟨B, A⟩`. For `A`, `B`, `D`
  of mean zero they are the third joint cumulant of `θA, θB, D` and the fourth joint cumulant of
  `θA, θB, A, B` (`reflCumulant3_of_mean_zero`, `reflCumulant4_eq`: the mean of `θA θB` is the
  mean of `A B`).
* `reflCumulant3_sq_le`: THE SANDWICH. For continuous `A`, `B`, `D` that read the upper half,
  `reflCumulant3 A B D ² ≤ (reflCumulant4 A B + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩`.
* `reflCumulant4_add_pairings_nonneg`: `0 ≤ reflCumulant4 A B + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩`.
* `reflCumulant4_ge`: where `0 < ⟨D, D⟩`,
  `reflCumulant3 A B D ² / ⟨D, D⟩ - ⟨A, A⟩ ⟨B, B⟩ - ⟨A, B⟩ ⟨B, A⟩ ≤ reflCumulant4 A B`.
* `reflCumulant4_ge_of_three`: A FLOOR OF THE FOURTH CUMULANT FROM THE THIRD. If `0 < ⟨D, D⟩`
  and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩ ≤ reflCumulant3 A B D ²`, then
  `δ ≤ reflCumulant4 A B`.

## The domain of the theorems

Every compact group, every coupling, every periodic lattice with an even time side; no size of
the lattice and no coupling stands in a constant. A field whose law is Gaussian has
`reflCumulant3 = 0` and `reflCumulant4 = 0`, and `reflCumulant4_add_pairings_nonneg` is then an
equality of Wick's rule; the sandwich bounds the part of the fourth cumulant that is not
Gaussian from below by the part of the third.

## Its place

THE FIELD IT WORKS TOWARDS: the four-point lower bound of `CoverSpanningCutSetLayer2AHyp` (root
626; the statement of root 1224, `CubeFieldFourPointFloorHyp`). With `A`, `B` two fields in the
upper half far from the plane of the reflection and `D` a third, the fourth cumulant of the
reflected pair is bounded below by a squared three-point function over a two-point function,
less two products of two-point functions across the plane.
-/

open MeasureTheory

namespace Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D

noncomputable section

/-! ## Section 1. Functions that read the upper half, and the reflected pairing -/

/-- `F` reads the upper half: it takes one value on two configurations that agree on every link
    outside the lower half. -/
def ReadsUpperHalf {G : Type*} {N : Fin 4 → ℕ} (n : ℕ) (F : (Link4D N → G) → ℝ) : Prop :=
  ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → F U = F V

theorem ReadsUpperHalf.add {G : Type*} {N : Fin 4 → ℕ} {n : ℕ} {F H : (Link4D N → G) → ℝ}
    (hF : ReadsUpperHalf n F) (hH : ReadsUpperHalf n H) :
    ReadsUpperHalf n (fun U ↦ F U + H U) := by
  intro U V h
  change F U + H U = F V + H V
  rw [hF U V h, hH U V h]

theorem ReadsUpperHalf.mul {G : Type*} {N : Fin 4 → ℕ} {n : ℕ} {F H : (Link4D N → G) → ℝ}
    (hF : ReadsUpperHalf n F) (hH : ReadsUpperHalf n H) :
    ReadsUpperHalf n (fun U ↦ F U * H U) := by
  intro U V h
  change F U * H U = F V * H V
  rw [hF U V h, hH U V h]

theorem ReadsUpperHalf.const_mul {G : Type*} {N : Fin 4 → ℕ} {n : ℕ} {F : (Link4D N → G) → ℝ}
    (hF : ReadsUpperHalf n F) (t : ℝ) :
    ReadsUpperHalf n (fun U ↦ t * F U) := by
  intro U V h
  change t * F U = t * F V
  rw [hF U V h]

theorem ReadsUpperHalf.sub_const {G : Type*} {N : Fin 4 → ℕ} {n : ℕ} {F : (Link4D N → G) → ℝ}
    (hF : ReadsUpperHalf n F) (c : ℝ) :
    ReadsUpperHalf n (fun U ↦ F U - c) := by
  intro U V h
  change F U - c = F V - c
  rw [hF U V h]

/-- The reflected pairing: the Wilson mean of the first function at the reflected configuration
    times the second. -/
def reflPairing {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U)

/-- The pairing is symmetric. -/
theorem reflPairing_comm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F H : (Link4D N → G) → ℝ) :
    reflPairing s β N F H = reflPairing s β N H F := by
  have h := ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
    (fun U ↦ F (reflLinkConfig0 U) * H U)
  refine h.symm.trans (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_))
  rw [reflLinkConfig0_involutive, mul_comm]

/-- The pairing of a continuous function that reads the upper half with itself is not
    negative. -/
theorem reflPairing_self_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (hFs : ReadsUpperHalf n F) :
    0 ≤ reflPairing s β N F F :=
  ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hF hFs

/-- The pairing of `F + t H` with itself is a quadratic in `t`. -/
theorem reflPairing_add_smul_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H) (t : ℝ) :
    reflPairing s β N (fun U ↦ F U + t * H U) (fun U ↦ F U + t * H U) =
      reflPairing s β N H H * (t * t) + 2 * reflPairing s β N F H * t +
        reflPairing s β N F F := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    continuous_reflLinkConfig0 G
  have hFθ : Continuous fun U : Link4D N → G ↦ F (reflLinkConfig0 U) := hF.comp hθ
  have hHθ : Continuous fun U : Link4D N → G ↦ H (reflLinkConfig0 U) := hH.comp hθ
  have c1 : Continuous fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U := hFθ.mul hF
  have c2 : Continuous fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * H U := hFθ.mul hH
  have c3 : Continuous fun U : Link4D N → G ↦ H (reflLinkConfig0 U) * F U := hHθ.mul hF
  have c4 : Continuous fun U : Link4D N → G ↦ H (reflLinkConfig0 U) * H U := hHθ.mul hH
  have d2 : Continuous fun U : Link4D N → G ↦ t * (F (reflLinkConfig0 U) * H U) :=
    continuous_const.mul c2
  have d3 : Continuous fun U : Link4D N → G ↦ t * (H (reflLinkConfig0 U) * F U) :=
    continuous_const.mul c3
  have d4 : Continuous fun U : Link4D N → G ↦ t * t * (H (reflLinkConfig0 U) * H U) :=
    continuous_const.mul c4
  have hsplit : (fun U : Link4D N → G ↦
        (F (reflLinkConfig0 U) + t * H (reflLinkConfig0 U)) * (F U + t * H U)) =
      fun U ↦ (F (reflLinkConfig0 U) * F U + t * (F (reflLinkConfig0 U) * H U)) +
        (t * (H (reflLinkConfig0 U) * F U) + t * t * (H (reflLinkConfig0 U) * H U)) := by
    funext U
    ring
  have e0 : ymExpect4D G s β N (fun U ↦
        (F (reflLinkConfig0 U) * F U + t * (F (reflLinkConfig0 U) * H U)) +
        (t * (H (reflLinkConfig0 U) * F U) + t * t * (H (reflLinkConfig0 U) * H U))) =
      ymExpect4D G s β N
          (fun U ↦ F (reflLinkConfig0 U) * F U + t * (F (reflLinkConfig0 U) * H U)) +
        ymExpect4D G s β N
          (fun U ↦ t * (H (reflLinkConfig0 U) * F U) +
            t * t * (H (reflLinkConfig0 U) * H U)) :=
    ymExpect4D_add G hs β N (c1.add d2) (d3.add d4)
  have e1 : ymExpect4D G s β N
        (fun U ↦ F (reflLinkConfig0 U) * F U + t * (F (reflLinkConfig0 U) * H U)) =
      ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) +
        ymExpect4D G s β N (fun U ↦ t * (F (reflLinkConfig0 U) * H U)) :=
    ymExpect4D_add G hs β N c1 d2
  have e2 : ymExpect4D G s β N
        (fun U ↦ t * (H (reflLinkConfig0 U) * F U) +
          t * t * (H (reflLinkConfig0 U) * H U)) =
      ymExpect4D G s β N (fun U ↦ t * (H (reflLinkConfig0 U) * F U)) +
        ymExpect4D G s β N (fun U ↦ t * t * (H (reflLinkConfig0 U) * H U)) :=
    ymExpect4D_add G hs β N d3 d4
  have m2 : ymExpect4D G s β N (fun U ↦ t * (F (reflLinkConfig0 U) * H U)) =
      t * ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) :=
    ymExpect4D_const_mul G s β N t _
  have m3 : ymExpect4D G s β N (fun U ↦ t * (H (reflLinkConfig0 U) * F U)) =
      t * ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * F U) :=
    ymExpect4D_const_mul G s β N t _
  have m4 : ymExpect4D G s β N (fun U ↦ t * t * (H (reflLinkConfig0 U) * H U)) =
      t * t * ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) :=
    ymExpect4D_const_mul G s β N (t * t) _
  have hcomm : ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * F U) =
      ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) :=
    reflPairing_comm hs_conj hs_inv β N H F
  change ymExpect4D G s β N (fun U ↦
        (F (reflLinkConfig0 U) + t * H (reflLinkConfig0 U)) * (F U + t * H U)) =
      ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) * (t * t) +
        2 * ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) * t +
        ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U)
  rw [hsplit, e0, e1, e2, m2, m3, m4, hcomm]
  ring

/-- **The inequality of the pairing.** For continuous `F`, `H` that read the upper half the
    square of their pairing is at most the product of the pairings of each with itself. -/
theorem reflPairing_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H)
    (hFs : ReadsUpperHalf n F) (hHs : ReadsUpperHalf n H) :
    reflPairing s β N F H ^ 2 ≤ reflPairing s β N F F * reflPairing s β N H H := by
  have hquad : ∀ t : ℝ, 0 ≤ reflPairing s β N H H * (t * t) +
      2 * reflPairing s β N F H * t + reflPairing s β N F F := by
    intro t
    rw [← reflPairing_add_smul_self hs hs_conj hs_inv β N hF hH t]
    exact reflPairing_self_nonneg hN0 hn hs hs_conj hs_inv β
      (hF.add (continuous_const.mul hH)) (hFs.add (hHs.const_mul t))
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith [hd]

/-! ## Section 2. The centred product of two functions -/

/-- The mean of `(P - c) Q`. -/
theorem expect_sub_const_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {P Q : (Link4D N → G) → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (c : ℝ) :
    ymExpect4D G s β N (fun U ↦ (P U - c) * Q U) =
      ymExpect4D G s β N (fun U ↦ P U * Q U) - c * ymExpect4D G s β N Q := by
  have hsplit : (fun U : Link4D N → G ↦ (P U - c) * Q U) =
      fun U ↦ P U * Q U - c * Q U := by
    funext U
    ring
  have e : ymExpect4D G s β N (fun U ↦ P U * Q U - c * Q U) =
      ymExpect4D G s β N (fun U ↦ P U * Q U) - ymExpect4D G s β N (fun U ↦ c * Q U) :=
    ymExpect4D_sub G hs β N (hP.mul hQ) (continuous_const.mul hQ)
  have m : ymExpect4D G s β N (fun U ↦ c * Q U) = c * ymExpect4D G s β N Q :=
    ymExpect4D_const_mul G s β N c Q
  rw [hsplit, e, m]

/-- The mean of `(P - c) (Q - c')`. -/
theorem expect_sub_const_mul_sub_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {P Q : (Link4D N → G) → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (c c' : ℝ) :
    ymExpect4D G s β N (fun U ↦ (P U - c) * (Q U - c')) =
      ymExpect4D G s β N (fun U ↦ P U * Q U) - c' * ymExpect4D G s β N P -
        c * ymExpect4D G s β N Q + c * c' := by
  have hsplit : (fun U : Link4D N → G ↦ (P U - c) * (Q U - c')) =
      fun U ↦ (P U - c) * Q U - c' * (P U - c) := by
    funext U
    ring
  have e : ymExpect4D G s β N (fun U ↦ (P U - c) * Q U - c' * (P U - c)) =
      ymExpect4D G s β N (fun U ↦ (P U - c) * Q U) -
        ymExpect4D G s β N (fun U ↦ c' * (P U - c)) :=
    ymExpect4D_sub G hs β N ((hP.sub continuous_const).mul hQ)
      (continuous_const.mul (hP.sub continuous_const))
  have m : ymExpect4D G s β N (fun U ↦ c' * (P U - c)) =
      c' * ymExpect4D G s β N (fun U ↦ P U - c) :=
    ymExpect4D_const_mul G s β N c' _
  have e2 : ymExpect4D G s β N (fun U ↦ P U - c) =
      ymExpect4D G s β N P - ymExpect4D G s β N (fun _ ↦ c) :=
    ymExpect4D_sub G hs β N hP continuous_const
  have e3 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ c) = c :=
    ymExpect4D_const G hs β N c
  rw [hsplit, e, m, e2, e3, expect_sub_const_mul hs β N hP hQ c]
  ring

/-- The mean of `θA θB` is the mean of `A B`. -/
theorem expect_reflected_product {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A B : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦ A U * B U) :=
  ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (fun U ↦ A U * B U)

/-- The pairing of the centred product `A B - c` with a function `D`, `c` the mean of `A B`. -/
theorem reflPairing_centredProduct {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B D : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hD : Continuous D) (c : ℝ) :
    reflPairing s β N (fun U ↦ A U * B U - c) D =
      ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U) -
        c * ymExpect4D G s β N D := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    continuous_reflLinkConfig0 G
  have hABθ : Continuous fun U : Link4D N → G ↦
      A (reflLinkConfig0 U) * B (reflLinkConfig0 U) := (hA.comp hθ).mul (hB.comp hθ)
  exact expect_sub_const_mul hs β N hABθ hD c

/-- The pairing of the centred product `A B - c` with itself, `c` the mean of `A B`. -/
theorem reflPairing_centredProduct_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {A B : (Link4D N → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) :
    reflPairing s β N (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V))
        (fun U ↦ A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) =
      ymExpect4D G s β N
          (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) -
        ymExpect4D G s β N (fun U ↦ A U * B U) ^ 2 := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    continuous_reflLinkConfig0 G
  have hAB : Continuous fun U : Link4D N → G ↦ A U * B U := hA.mul hB
  have hABθ : Continuous fun U : Link4D N → G ↦
      A (reflLinkConfig0 U) * B (reflLinkConfig0 U) := (hA.comp hθ).mul (hB.comp hθ)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ymExpect4D G s β N (fun U ↦ A U * B U) = c := ⟨_, rfl⟩
  have hrefl : ymExpect4D G s β N
      (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) = c :=
    (expect_reflected_product hs_conj hs_inv β N A B).trans hc
  have h : ymExpect4D G s β N
        (fun U ↦ (A (reflLinkConfig0 U) * B (reflLinkConfig0 U) - c) * (A U * B U - c)) =
      ymExpect4D G s β N
          (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) -
        c * ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) -
        c * ymExpect4D G s β N (fun U ↦ A U * B U) + c * c :=
    expect_sub_const_mul_sub_const hs β N hABθ hAB c c
  rw [hc]
  change ymExpect4D G s β N
      (fun U ↦ (A (reflLinkConfig0 U) * B (reflLinkConfig0 U) - c) * (A U * B U - c)) =
    ymExpect4D G s β N
        (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) - c ^ 2
  rw [h, hrefl, hc]
  ring

/-! ## Section 3. The third and the fourth cumulant of a reflected pair, and the sandwich -/

/-- `E[θA θB D] - E[A B] E[D]`: for `A`, `B`, `D` of mean zero, the third joint cumulant of
    `θA`, `θB`, `D`. -/
def reflCumulant3 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (A B D : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U) -
    ymExpect4D G s β N (fun U ↦ A U * B U) * ymExpect4D G s β N D

/-- `E[θA θB A B] - E[A B]² - ⟨A, A⟩ ⟨B, B⟩ - ⟨A, B⟩ ⟨B, A⟩`: for `A`, `B` of mean zero, the
    fourth joint cumulant of `θA`, `θB`, `A`, `B`. -/
def reflCumulant4 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (A B : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N
      (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) -
    ymExpect4D G s β N (fun U ↦ A U * B U) ^ 2 -
    reflPairing s β N A A * reflPairing s β N B B -
    reflPairing s β N A B * reflPairing s β N B A

/-- For `D` of mean zero the third cumulant is the mean of `θA θB D`. -/
theorem reflCumulant3_of_mean_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (A B : (Link4D N → G) → ℝ) {D : (Link4D N → G) → ℝ}
    (hD0 : ymExpect4D G s β N D = 0) :
    reflCumulant3 s β N A B D =
      ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * D U) := by
  unfold reflCumulant3
  rw [hD0, mul_zero, sub_zero]

/-- The fourth cumulant in the form of the four-point rule: the square of the mean of `A B` is
    the mean of `θA θB` times the mean of `A B`. -/
theorem reflCumulant4_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (A B : (Link4D N → G) → ℝ) :
    reflCumulant4 s β N A B =
      ymExpect4D G s β N
          (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) -
        ymExpect4D G s β N (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U)) *
          ymExpect4D G s β N (fun U ↦ A U * B U) -
        reflPairing s β N A A * reflPairing s β N B B -
        reflPairing s β N A B * reflPairing s β N B A := by
  unfold reflCumulant4
  rw [expect_reflected_product hs_conj hs_inv β N A B]
  ring

/-- **The sandwich.** For continuous `A`, `B`, `D` that read the upper half, the square of the
    third cumulant of `θA`, `θB`, `D` is at most the fourth cumulant of the reflected pair plus
    its two products of pairings, times the pairing of `D` with itself. -/
theorem reflCumulant3_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B D : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B) (hD : Continuous D)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) (hDs : ReadsUpperHalf n D) :
    reflCumulant3 s β N A B D ^ 2 ≤
      (reflCumulant4 s β N A B + reflPairing s β N A A * reflPairing s β N B B +
          reflPairing s β N A B * reflPairing s β N B A) * reflPairing s β N D D := by
  have hX : Continuous fun U : Link4D N → G ↦
      A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V) := (hA.mul hB).sub continuous_const
  have hXs : ReadsUpperHalf n (fun U : Link4D N → G ↦
      A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) := (hAs.mul hBs).sub_const _
  have hcs := reflPairing_sq_le hN0 hn hs hs_conj hs_inv β hX hD hXs hDs
  rw [reflPairing_centredProduct hs β N hA hB hD,
    reflPairing_centredProduct_self hs hs_conj hs_inv β N hA hB] at hcs
  have e : reflCumulant4 s β N A B + reflPairing s β N A A * reflPairing s β N B B +
      reflPairing s β N A B * reflPairing s β N B A =
      ymExpect4D G s β N
          (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) -
        ymExpect4D G s β N (fun U ↦ A U * B U) ^ 2 := by
    unfold reflCumulant4
    ring
  rw [e]
  exact hcs

/-- The fourth cumulant of a reflected pair plus its two products of pairings is not
    negative. -/
theorem reflCumulant4_add_pairings_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) :
    0 ≤ reflCumulant4 s β N A B + reflPairing s β N A A * reflPairing s β N B B +
      reflPairing s β N A B * reflPairing s β N B A := by
  have hX : Continuous fun U : Link4D N → G ↦
      A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V) := (hA.mul hB).sub continuous_const
  have hXs : ReadsUpperHalf n (fun U : Link4D N → G ↦
      A U * B U - ymExpect4D G s β N (fun V ↦ A V * B V)) := (hAs.mul hBs).sub_const _
  have h0 := reflPairing_self_nonneg hN0 hn hs hs_conj hs_inv β hX hXs
  rw [reflPairing_centredProduct_self hs hs_conj hs_inv β N hA hB] at h0
  have e : reflCumulant4 s β N A B + reflPairing s β N A A * reflPairing s β N B B +
      reflPairing s β N A B * reflPairing s β N B A =
      ymExpect4D G s β N
          (fun U ↦ A (reflLinkConfig0 U) * B (reflLinkConfig0 U) * (A U * B U)) -
        ymExpect4D G s β N (fun U ↦ A U * B U) ^ 2 := by
    unfold reflCumulant4
    ring
  rw [e]
  exact h0

/-- Where the pairing of `D` with itself is positive, the fourth cumulant of the reflected pair
    is at least the squared third cumulant over that pairing, less the two products of
    pairings. -/
theorem reflCumulant4_ge {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B D : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B) (hD : Continuous D)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) (hDs : ReadsUpperHalf n D)
    (hDpos : 0 < reflPairing s β N D D) :
    reflCumulant3 s β N A B D ^ 2 / reflPairing s β N D D -
        reflPairing s β N A A * reflPairing s β N B B -
        reflPairing s β N A B * reflPairing s β N B A ≤ reflCumulant4 s β N A B := by
  have h := reflCumulant3_sq_le hN0 hn hs hs_conj hs_inv β hA hB hD hAs hBs hDs
  have h' : reflCumulant3 s β N A B D ^ 2 / reflPairing s β N D D ≤
      reflCumulant4 s β N A B + reflPairing s β N A A * reflPairing s β N B B +
        reflPairing s β N A B * reflPairing s β N B A := by
    rw [div_le_iff₀ hDpos]
    exact h
  linarith

/-- **A floor of the fourth cumulant from the third.** If the pairing of `D` with itself is
    positive and `(δ + ⟨A, A⟩ ⟨B, B⟩ + ⟨A, B⟩ ⟨B, A⟩) ⟨D, D⟩` is at most the squared third
    cumulant, then the fourth cumulant of the reflected pair is at least `δ`. -/
theorem reflCumulant4_ge_of_three {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A B D : (Link4D N → G) → ℝ} (hA : Continuous A) (hB : Continuous B) (hD : Continuous D)
    (hAs : ReadsUpperHalf n A) (hBs : ReadsUpperHalf n B) (hDs : ReadsUpperHalf n D)
    (hDpos : 0 < reflPairing s β N D D) {δ : ℝ}
    (h3 : (δ + reflPairing s β N A A * reflPairing s β N B B +
        reflPairing s β N A B * reflPairing s β N B A) * reflPairing s β N D D ≤
      reflCumulant3 s β N A B D ^ 2) :
    δ ≤ reflCumulant4 s β N A B := by
  have h := reflCumulant3_sq_le hN0 hn hs hs_conj hs_inv β hA hB hD hAs hBs hDs
  have hle := le_of_mul_le_mul_right (h3.trans h) hDpos
  linarith

end

end Aperanton.FourthCumulantOfAReflectedPairFromItsThirdCumulantByReflectionPositivity4D
