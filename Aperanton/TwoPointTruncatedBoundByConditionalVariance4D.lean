/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentAverage4D

/-!
# The truncated two-point function of a local field is bounded by the conditional variance
  (`Aperanton.TwoPointTruncatedBoundByConditionalVariance4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 20
(commit `d842b02c7f`), rows `C1` to `C4`.

Write `v r = E (ballCondExpect r (ψ 0) - fieldMean ψ) ^ 2`, the second moment, under Wilson's
measure, of the conditional expectation of `ψ 0` over the ball of radius `r`, centred.

## What this file proves

- `C1` (`abs_ymExpect4D_centred_pair_le_condSecondMoment`): for `1 ≤ R`, a field `ψ` continuous
  at every site, shift-covariant and local within `r_loc ≤ R`, and two sites with
  `4 * R + 3 ≤ torusInfDist M x y`: `|E (centred ψ x * centred ψ y)| ≤ v R`, at every coupling
  and every side. From `abs_ymExpect4D_centred_prod_le_annulus_moment` of
  `Aperanton.UVCompositeOperatorLocalization4D` at the order two, and `Y3`.
- `C2` (`abs_ymExpect4D_plaqCube_pair_le_condSecondMoment`): `C1` for `plaqCubeCellField s`,
  with `s` continuous and nothing else asked of the field.
- `C3` (`ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le`,
  `condSecondMoment_le_of_ymExpect4D_abs_sq_annulusCondCentred_le`): `v R ≤ B` gives
  `E |annulusCondCentred R ψ 0| ^ 2 ≤ B`, and `E |annulusCondCentred R ψ 0| ^ 2 ≤ B` gives
  `v (R + (R - 1)) ≤ B`.
- `C4` (`annulusMoment_order_two_of_condSecondMoment_decay`,
  `faithful_annulusMoment_order_two_of_condSecondMoment_decay`): if eventually, at every radius
  of the window, `v R` is at most the bound that the hypothesis `hann_uv` of
  `faithful_rescaled_hoffB_linear_factorial_of_simple` asks at the order `k = 2`, then the
  order-two annulus moment obeys that bound; the second statement is in the shape of that
  hypothesis for a faithful carrier along the two-loop sides and spacings.

## What this file does not prove

No decay of `v` is proved: every statement here is a comparison. `hoffB` asks every order `k`;
the orders `k ≥ 3` ask the `k`-th absolute moment of the annulus mean, which is not a function of
`v`, and no theorem of the library consumes the order two alone. The hypothesis `hv` of `C4` is
not proved for Wilson's measure. `ColdPairSpanningCutSetMGFHyp` and `CubeChartMGFIdentityHyp`
are not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.TwoPointTruncatedBoundByConditionalVariance4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.AnnulusMeanSecondMomentBound4D
open Aperanton.AnnulusMeanSecondMomentAverage4D

noncomputable section

/-! ## Section 1 (`C1`, `C2`). The truncated two-point function -/

/-- **`C1` (`abs_ymExpect4D_centred_pair_le_condSecondMoment`).** The truncated two-point
    function of a continuous, shift-covariant, local field at two sites at distance at least
    `4 * R + 3` is bounded by the second moment of the centred conditional expectation of the
    field over the ball of radius `R`. -/
theorem abs_ymExpect4D_centred_pair_le_condSecondMoment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R r_loc : ℕ} [NeZero M] (hR : 1 ≤ R) (hr_le : r_loc ≤ R)
    (x y : Site4D (cube4 M)) (hsep : 4 * R + 3 ≤ torusInfDist M x y)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ z : Site4D (cube4 M), Continuous (ψ z))
    (hψ_shift : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + v) (shiftConfig v U) = ψ x U)
    (hψ_loc : ∀ (z : Site4D (cube4 M)) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), SiteNear4D (cube4 M) r_loc z e.1 → U₁ e = U₂ e) →
        ψ z U₁ = ψ z U₂) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ centred s β (cube4 M) ψ x U * centred s β (cube4 M) ψ y U)| ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) ^ 2) := by
  have hsep' : ∀ i j : Fin 2, i ≠ j →
      4 * R + 3 ≤ torusInfDist M ((![x, y] : Fin 2 → Site4D (cube4 M)) i)
        ((![x, y] : Fin 2 → Site4D (cube4 M)) j) := by
    refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ ↦ hsep⟩,
        Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩⟩
    rw [torusInfDist_symm]
    exact hsep
  have h := abs_ymExpect4D_centred_prod_le_annulus_moment G hs β (k := 2) (by norm_num) hR hr_le
    (![x, y] : Fin 2 → Site4D (cube4 M)) hsep' ψ hψ_cont hψ_shift hψ_loc
  have hprod : (fun U : Link4D (cube4 M) → G ↦
      ∏ i : Fin 2, centred s β (cube4 M) ψ ((![x, y] : Fin 2 → Site4D (cube4 M)) i) U) =
      fun U ↦ centred s β (cube4 M) ψ x U * centred s β (cube4 M) ψ y U := by
    funext U
    rw [Fin.prod_univ_two]
    rfl
  have habs : (fun U : Link4D (cube4 M) → G ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) =
      fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2 := by
    funext U
    exact sq_abs _
  rw [hprod, habs] at h
  exact h.trans (ymExpect4D_sq_annulusCondCentred_le G hs β hR 0 (hψ_cont 0))

/-- **`C2` (`abs_ymExpect4D_plaqCube_pair_le_condSecondMoment`).** `C1` for the cube field of
    the moment hypothesis: nothing is asked beyond the continuity of the plaquette function, the
    radius and the separation. -/
theorem abs_ymExpect4D_plaqCube_pair_le_condSecondMoment
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    (x y : Site4D (cube4 M)) (hsep : 4 * R + 3 ≤ torusInfDist M x y) :
    |ymExpect4D G s β (cube4 M)
        (fun U ↦ centred s β (cube4 M) (plaqCubeCellField s) x U *
          centred s β (cube4 M) (plaqCubeCellField s) y U)| ≤
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M R 0 (plaqCubeCellField s 0) U -
          fieldMean s β (cube4 M) (plaqCubeCellField s)) ^ 2) :=
  abs_ymExpect4D_centred_pair_le_condSecondMoment G hs β hR hR x y hsep (plaqCubeCellField s)
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun x v W ↦ plaqCubeCellField_shift s x v W)
    (fun z U₁ U₂ h ↦ plaqCubeCellField_local s z U₁ U₂ h)

/-! ## Section 2 (`C3`). The order-two annulus moment and the conditional second moment -/

/-- **`C3`, first direction (`ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le`).**
    A bound of the conditional second moment at the radius `R` is a bound of the order-two
    moment of the annulus mean. -/
theorem ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) {B : ℝ}
    (hB : ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M R 0 (ψ 0) U - fieldMean s β (cube4 M) ψ) ^ 2) ≤ B) :
    ymExpect4D G s β (cube4 M) (fun U ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) ≤ B := by
  have habs : (fun U : Link4D (cube4 M) → G ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) =
      fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2 := by
    funext U
    exact sq_abs _
  rw [habs]
  exact (ymExpect4D_sq_annulusCondCentred_le G hs β hR 0 hψ).trans hB

/-- **`C3`, second direction
    (`condSecondMoment_le_of_ymExpect4D_abs_sq_annulusCondCentred_le`).** A bound of the
    order-two moment of the annulus mean is a bound of the conditional second moment at the
    radius `R + (R - 1)`. -/
theorem condSecondMoment_le_of_ymExpect4D_abs_sq_annulusCondCentred_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (hψ : Continuous (ψ 0)) {B : ℝ}
    (hB : ymExpect4D G s β (cube4 M)
      (fun U ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) ≤ B) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + (R - 1)) 0 (ψ 0) U -
        fieldMean s β (cube4 M) ψ) ^ 2) ≤ B := by
  have habs : (fun U : Link4D (cube4 M) → G ↦ |annulusCondCentred G s β M R ψ 0 U| ^ 2) =
      fun U ↦ annulusCondCentred G s β M R ψ 0 U ^ 2 := by
    funext U
    exact sq_abs _
  rw [habs] at hB
  exact (ymExpect4D_sq_annulusCondCentred_ge G hs β hR 0 hψ).trans hB

/-! ## Section 3 (`C4`). The order-two instance of the annulus moment hypothesis -/

/-- **`C4` (`annulusMoment_order_two_of_condSecondMoment_decay`).** Along any sides, spacings and
    couplings: if eventually, at every radius of the window, the conditional second moment of
    the cube field is at most the bound asked at the order `k = 2`, then the order-two moment of
    the annulus mean obeys that bound. -/
theorem annulusMoment_order_two_of_condSecondMoment_decay
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R C_ann C_span κ δ_uv : ℝ} (a_lat β_lat : ℕ → ℝ)
    (hv : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ (ballCondExpect G s (β_lat m) (N_lat m) R 0 (plaqCubeCellField s 0) U -
            fieldMean s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) ^ 2) ≤
        (c_R * C_ann) ^ 2 * (Nat.factorial 2 : ℝ) * ((R : ℝ)⁻¹) ^ (4 * 2) +
          C_span * Real.exp (-(κ * (R : ℝ)))) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * a_lat m ≤ δ_uv / 16 →
      ymExpect4D G s (β_lat m) (cube4 (N_lat m))
          (fun U ↦ |annulusCondCentred G s (β_lat m) (N_lat m) R
            (plaqCubeCellField s) 0 U| ^ 2) ≤
        (c_R * C_ann) ^ 2 * (Nat.factorial 2 : ℝ) * ((R : ℝ)⁻¹) ^ (4 * 2) +
          C_span * Real.exp (-(κ * (R : ℝ))) := by
  filter_upwards [hv] with m hm R hR1 hRa
  exact ymExpect4D_abs_sq_annulusCondCentred_le_of_condSecondMoment_le G hs (β_lat m) hR1
    (continuous_plaqCubeCellField hs 0) (hm R hR1 hRa)

/-- **`C4`, in the shape of the library's hypothesis
    (`faithful_annulusMoment_order_two_of_condSecondMoment_decay`).** For a faithful carrier
    along the two-loop sides and spacings: the instance `k = 2` of the hypothesis `hann_uv` of
    `faithful_rescaled_hoffB_linear_factorial_of_simple`, from the same bound asked of the
    conditional second moment. -/
theorem faithful_annulusMoment_order_two_of_condSecondMoment_decay
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_ann C_span δ_uv : ℝ} {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ)
    (hv : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (fun U ↦ (ballCondExpect G F.wilsonPlaq (β_lat m) (twoLoopTorusSide M₀ K m) R 0
              (plaqCubeCellField F.wilsonPlaq 0) U -
            fieldMean F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F.wilsonPlaq)) ^ 2) ≤
        (F.c_R * C_ann) ^ 2 * (Nat.factorial 2 : ℝ) * ((R : ℝ)⁻¹) ^ (4 * 2) +
          C_span * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
          (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β_lat m)
            (twoLoopTorusSide M₀ K m) R
            (plaqCubeCellField F.wilsonPlaq) 0 U| ^ 2) ≤
        (F.c_R * C_ann) ^ 2 * (Nat.factorial 2 : ℝ) * ((R : ℝ)⁻¹) ^ (4 * 2) +
          C_span * Real.exp (-(kappaBanachUV * (R : ℝ))) :=
  annulusMoment_order_two_of_condSecondMoment_decay G (continuous_charPlaq G F.rep)
    (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_lat hv

end

end Aperanton.TwoPointTruncatedBoundByConditionalVariance4D
