/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalDifferenceNormsUnderRigidAndCoupledRungs4D

/-!
# The second-order norm of functions of gauge fields, and the one-link sensitivities of the
# pinned block from it
(`Aperanton.SecondOrderNormOfFunctionsOfGaugeFieldsAndThePinnedBlockSensitivities4D`,
`GSN1` to `GSN7`)

Root 1164 states the contraction norm for one rung on real coordinates. The pinned block is a
function of a gauge field, a family of group elements. This module states the second-order
norm there. A direction is a field that acts by right multiplication, its size is read through
a SIZE on the group, a nonnegative function that vanishes at the unit and does not change under
conjugation (for a unitary carrier `ρ`, the norm of `ρ g - 1`), and the place of evenness is
taken by the response at one reference field. The group is not asked to be commutative: the
one place where the order of two directions matters costs a conjugation, which a size does not
see.

## What it binds

`pinnedBlock`, `plaqSum`, `unboundedCold_of_linear_anchor_and_sensitivities` of root 1130;
`lastColdOf`, `swapDefect4D`.

## What it proves

1. **`GSN1` (`abs_sub_le_l1_of_gCoordLip`).** A function that moves by at most `K sz g` when
   one site is multiplied by `g` moves by at most `K ∑ sz (a s)` along a field `a`.
2. **`GSN2` (`abs_gdiff1_le_ref`).** THE RESPONSE THROUGH ONE REFERENCE FIELD: for `f` with the
   second-order constant `C` and any reference `y₀`,
   `|f (y d) - f y| ≤ |f (y₀ d') - f y₀| + C sup (y₀⁻¹ y) ∑ sz d`, `d'` the conjugate of `d`
   by `y₀⁻¹ y`, site by site.
3. **`GSN3` (`gCost`, `abs_four_point_le_gCost`).** THE FOUR-POINT BOUND for any four fields:
   the second difference is at most `C` times their cost plus the reference response in the
   direction of the defect of the parallelogram `x₀₁ x₀₀⁻¹ x₁₀`.
4. **`GSN4` (`gSecond_coupled`).** ORDER TWO UNDER A COUPLED RUNG of gauge fields: with a mean
   cost `M sup b sz g`, a mean square defect `ρ sup b sz g` and a quadratic response `Q` at the
   reference, the mean has the second-order constant `C M + Q ρ`.
5. **`GSN5` (`update_eq_mul_mulSingle`, `l1_mulSingle`, `conjBy_mulSingle`).** The replacement of
   one link is a right multiplication at that link; the sizes of a one-site field.
6. **`GSN6` (`abs_update_sub_le_of_gSecond`).** THE ONE-LINK SENSITIVITY: for a size bounded by
   `D`, `|f (ω[s ↦ g]) - f ω| ≤ r s + C D²`, `r s` a bound of the responses at the reference
   field to the site `s`.
7. **`GSN7` (`unboundedCold_of_anchor_reference_responses_and_second_order`).** THE WALK: if at
   every depth, at every coupling above the last cold coupling of a cold box, there are widths,
   a bounded size, second-order constants of the two pinned blocks, bounds of their responses
   at one pair of base fields, and
   `(2 P_h(V₀) - P_f(V)) + 2 Σ (r_h + C_h D²) + Σ (r_f + C_f D²) ≤ c (k + 1)`, the cold boxes
   are unbounded.

## Its strength

`GSN1` to `GSN6` hold for every group with a size and every function; no measure is asked to be
a probability or a Gibbs law, and nothing is asked of the plaquette function. In `GSN7` the
anchor, the responses at the anchor fields and the second-order constants of the two pinned
blocks are hypotheses; `GSN4` passes a second-order constant through one rung whose fibre is
read through a parametrization, and the cost of the stapled fibre is its hypothesis. The count
read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SecondOrderNormOfFunctionsOfGaugeFieldsAndThePinnedBlockSensitivities4D

open MeasureTheory
open scoped BigOperators

noncomputable section

section Calculus

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [Group G]

/-- A SIZE on a group: nonnegative, zero at the unit, unchanged by conjugation. -/
structure IsSize (sz : G → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ sz g
  one : sz 1 = 0
  conj : ∀ g h, sz (h * g * h⁻¹) = sz g

/-- The sum of the sizes of a field. -/
def l1 (sz : G → ℝ) (a : S → G) : ℝ := ∑ s, sz (a s)

/-- The largest size of a field. -/
def supSz (sz : G → ℝ) (a : S → G) : ℝ := ⨆ s, sz (a s)

/-- The first difference of `f` along the field `a`, acting by right multiplication. -/
def gdiff1 (f : (S → G) → ℝ) (a ω : S → G) : ℝ := f (ω * a) - f ω

/-- `F` moves by at most `K sz g` when one site is multiplied by `g`. -/
def GCoordLip (sz : G → ℝ) (F : (S → G) → ℝ) (K : ℝ) : Prop :=
  ∀ (ω : S → G) (s : S) (g : G), |F (ω * Pi.mulSingle s g) - F ω| ≤ K * sz g

/-- The second-order norm: the first difference along any field `a` moves by at most
    `C sup (sz a) sz g` when one site is multiplied by `g`. -/
def GSecond (sz : G → ℝ) (f : (S → G) → ℝ) (C : ℝ) : Prop :=
  ∀ a : S → G, GCoordLip sz (gdiff1 f a) (C * supSz sz a)

/-- The conjugate of the field `d` by the field `c`, site by site. -/
def conjBy (c d : S → G) : S → G := fun s ↦ c s * d s * (c s)⁻¹

omit [Fintype S] [DecidableEq S] [Group G] in
theorem le_supSz [Finite S] (sz : G → ℝ) (a : S → G) (s : S) : sz (a s) ≤ supSz sz a :=
  le_ciSup (Set.finite_range fun s ↦ sz (a s)).bddAbove s

omit [Fintype S] [DecidableEq S] in
theorem supSz_nonneg {sz : G → ℝ} (hsz : IsSize sz) (a : S → G) : 0 ≤ supSz sz a :=
  Real.iSup_nonneg fun s ↦ hsz.nonneg (a s)

omit [Fintype S] [DecidableEq S] [Group G] in
theorem supSz_le {sz : G → ℝ} {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ g, sz g ≤ D) (a : S → G) :
    supSz sz a ≤ D :=
  Real.iSup_le (fun s ↦ hD (a s)) hD0

omit [DecidableEq S] in
theorem l1_nonneg {sz : G → ℝ} (hsz : IsSize sz) (a : S → G) : 0 ≤ l1 sz a :=
  Finset.sum_nonneg fun s _ ↦ hsz.nonneg (a s)

omit [DecidableEq S] in
theorem l1_conjBy {sz : G → ℝ} (hsz : IsSize sz) (c d : S → G) :
    l1 sz (conjBy c d) = l1 sz d :=
  Finset.sum_congr rfl fun s _ ↦ hsz.conj (d s) (c s)

omit [Fintype S] [DecidableEq S] in
theorem supSz_conjBy {sz : G → ℝ} (hsz : IsSize sz) (c d : S → G) :
    supSz sz (conjBy c d) = supSz sz d :=
  iSup_congr fun s ↦ hsz.conj (d s) (c s)

/-- **`GSN1` (`abs_sub_le_l1_of_gCoordLip`).** From one site to a field: the sum of the sizes. -/
theorem abs_sub_le_l1_of_gCoordLip {sz : G → ℝ} {F : (S → G) → ℝ} {K : ℝ}
    (hF : GCoordLip sz F K) (ω a : S → G) : |F (ω * a) - F ω| ≤ K * l1 sz a := by
  have key : ∀ T : Finset S,
      |F (ω * fun s ↦ if s ∈ T then a s else 1) - F ω| ≤ K * ∑ s ∈ T, sz (a s) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have e : (ω * fun s ↦ if s ∈ (∅ : Finset S) then a s else 1) = ω := by
        funext s
        simp
      rw [e]
      simp
    | insert i T hi ih =>
      have e : (ω * fun s ↦ if s ∈ insert i T then a s else 1) =
          (ω * fun s ↦ if s ∈ T then a s else 1) * Pi.mulSingle i (a i) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [hi]
        · simp [hs]
      rw [e, Finset.sum_insert hi, mul_add]
      have h1 := abs_le.mp (hF (ω * fun s ↦ if s ∈ T then a s else 1) i (a i))
      have h2 := abs_le.mp ih
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h := key Finset.univ
  have e : (fun s ↦ if s ∈ (Finset.univ : Finset S) then a s else 1) = a := by
    funext s
    simp
  rw [e] at h
  exact h

/-- **`GSN2` (`abs_gdiff1_le_ref`).** THE RESPONSE THROUGH ONE REFERENCE FIELD. -/
theorem abs_gdiff1_le_ref {sz : G → ℝ} (hsz : IsSize sz) {f : (S → G) → ℝ} {C : ℝ}
    (hf : GSecond sz f C) (y₀ y d : S → G) :
    |f (y * d) - f y| ≤
      |f (y₀ * conjBy (y₀⁻¹ * y) d) - f y₀| + C * supSz sz (y₀⁻¹ * y) * l1 sz d := by
  obtain ⟨c, hc⟩ : ∃ c : S → G, c = y₀⁻¹ * y := ⟨_, rfl⟩
  rw [← hc]
  have e1 : y = y₀ * c := by rw [hc, mul_inv_cancel_left]
  have e2 : y * d = y₀ * conjBy c d * c := by
    rw [e1]
    funext s
    simp only [Pi.mul_apply, conjBy]
    group
  have h := abs_sub_le_l1_of_gCoordLip (hf c) y₀ (conjBy c d)
  rw [l1_conjBy hsz] at h
  have h1 : gdiff1 f c (y₀ * conjBy c d) = f (y * d) - f (y₀ * conjBy c d) := by
    unfold gdiff1
    rw [e2]
  have h0 : gdiff1 f c y₀ = f y - f y₀ := by
    unfold gdiff1
    rw [← e1]
  rw [h1, h0] at h
  have hh := abs_le.mp h
  have hr := abs_le.mp (le_refl |f (y₀ * conjBy c d) - f y₀|)
  rw [abs_le]
  constructor <;> linarith [hh.1, hh.2, hr.1, hr.2]

/-- The cost of four fields over the corners of a coarse parallelogram, with the reference
    field `y₀`: the largest size of the first side times the sum of the sizes of the second,
    and the distance of the parallelogram point `x₀₁ x₀₀⁻¹ x₁₀` from the reference times the sum
    of the sizes of the defect. -/
def gCost (sz : G → ℝ) (y₀ x₀₀ x₁₀ x₀₁ x₁₁ : S → G) : ℝ :=
  supSz sz (x₀₀⁻¹ * x₁₀) * l1 sz (x₀₀⁻¹ * x₀₁) +
    supSz sz (y₀⁻¹ * (x₀₁ * x₀₀⁻¹ * x₁₀)) * l1 sz ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁)

/-- The largest size of the defect of the parallelogram times the sum of its sizes. -/
def gDefectSq (sz : G → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : S → G) : ℝ :=
  supSz sz ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁) * l1 sz ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁)

/-- **`GSN3` (`abs_four_point_le_gCost`).** THE FOUR-POINT BOUND for any four fields. -/
theorem abs_four_point_le_gCost {sz : G → ℝ} (hsz : IsSize sz) {f : (S → G) → ℝ} {C : ℝ}
    (hf : GSecond sz f C) (y₀ x₀₀ x₁₀ x₀₁ x₁₁ : S → G) :
    |f x₁₁ - f x₁₀ - f x₀₁ + f x₀₀| ≤ C * gCost sz y₀ x₀₀ x₁₀ x₀₁ x₁₁ +
      |f (y₀ * conjBy (y₀⁻¹ * (x₀₁ * x₀₀⁻¹ * x₁₀)) ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁)) - f y₀| := by
  have h1 := abs_sub_le_l1_of_gCoordLip (hf (x₀₀⁻¹ * x₁₀)) x₀₀ (x₀₀⁻¹ * x₀₁)
  have h2 := abs_gdiff1_le_ref hsz hf y₀ (x₀₁ * x₀₀⁻¹ * x₁₀) ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁)
  have ea : x₀₀ * (x₀₀⁻¹ * x₀₁) = x₀₁ := mul_inv_cancel_left _ _
  have eb : x₀₀ * (x₀₀⁻¹ * x₁₀) = x₁₀ := mul_inv_cancel_left _ _
  have ec : x₀₁ * x₀₀⁻¹ * x₁₀ * ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁) = x₁₁ := mul_inv_cancel_left _ _
  have hd1 : gdiff1 f (x₀₀⁻¹ * x₁₀) (x₀₀ * (x₀₀⁻¹ * x₀₁)) =
      f (x₀₁ * x₀₀⁻¹ * x₁₀) - f x₀₁ := by
    unfold gdiff1
    rw [ea, mul_assoc]
  have hd0 : gdiff1 f (x₀₀⁻¹ * x₁₀) x₀₀ = f x₁₀ - f x₀₀ := by
    unfold gdiff1
    rw [eb]
  rw [hd1, hd0] at h1
  rw [ec] at h2
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  unfold gCost
  have e6 : C * (supSz sz (x₀₀⁻¹ * x₁₀) * l1 sz (x₀₀⁻¹ * x₀₁) +
      supSz sz (y₀⁻¹ * (x₀₁ * x₀₀⁻¹ * x₁₀)) * l1 sz ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁)) =
      C * supSz sz (x₀₀⁻¹ * x₁₀) * l1 sz (x₀₀⁻¹ * x₀₁) +
      C * supSz sz (y₀⁻¹ * (x₀₁ * x₀₀⁻¹ * x₁₀)) *
        l1 sz ((x₀₁ * x₀₀⁻¹ * x₁₀)⁻¹ * x₁₁) := by ring
  rw [e6, abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

omit [Fintype S] in
/-- **`GSN5` (`update_eq_mul_mulSingle`).** The replacement of one site is a right
    multiplication at that site. -/
theorem update_eq_mul_mulSingle (ω : S → G) (s : S) (g : G) :
    Function.update ω s g = ω * Pi.mulSingle s ((ω s)⁻¹ * g) := by
  funext t
  by_cases h : t = s
  · subst h
    simp
  · simp [h]

/-- **`GSN5` (`l1_mulSingle`).** The sum of the sizes of a one-site field. -/
theorem l1_mulSingle {sz : G → ℝ} (hsz : IsSize sz) (s : S) (g : G) :
    l1 sz (Pi.mulSingle s g) = sz g := by
  unfold l1
  rw [Finset.sum_eq_single s]
  · rw [Pi.mulSingle_eq_same]
  · intro t _ ht
    rw [Pi.mulSingle_eq_of_ne ht, hsz.one]
  · intro h
    exact absurd (Finset.mem_univ s) h

omit [Fintype S] in
/-- **`GSN5` (`conjBy_mulSingle`).** The conjugate of a one-site field is a one-site field. -/
theorem conjBy_mulSingle (c : S → G) (s : S) (g : G) :
    conjBy c (Pi.mulSingle s g) = Pi.mulSingle s (c s * g * (c s)⁻¹) := by
  funext t
  by_cases h : t = s
  · subst h
    simp [conjBy]
  · simp [conjBy, h]

omit [Fintype S] in
/-- **`GSN6` (`abs_update_sub_le_of_gSecond`).** THE ONE-LINK SENSITIVITY from the responses at
    one reference field and the second-order constant, for a size bounded by `D`. -/
theorem abs_update_sub_le_of_gSecond [Finite S] {sz : G → ℝ} (hsz : IsSize sz)
    {f : (S → G) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : GSecond sz f C) {D : ℝ} (hD : ∀ g, sz g ≤ D) (y₀ : S → G) {r : S → ℝ}
    (href : ∀ s h, |f (y₀ * Pi.mulSingle s h) - f y₀| ≤ r s) (ω : S → G) (s : S) (g : G) :
    |f (Function.update ω s g) - f ω| ≤ r s + C * D * D := by
  have : Fintype S := Fintype.ofFinite S
  have hD0 : 0 ≤ D := (hsz.nonneg 1).trans (hD 1)
  have h := abs_gdiff1_le_ref hsz hf y₀ ω (Pi.mulSingle s ((ω s)⁻¹ * g))
  rw [← update_eq_mul_mulSingle, conjBy_mulSingle, l1_mulSingle hsz] at h
  have h1 := href s ((y₀⁻¹ * ω) s * ((ω s)⁻¹ * g) * ((y₀⁻¹ * ω) s)⁻¹)
  have h2 : C * supSz sz (y₀⁻¹ * ω) * sz ((ω s)⁻¹ * g) ≤ C * D * D :=
    mul_le_mul (mul_le_mul_of_nonneg_left (supSz_le hD0 hD _) hC) (hD _) (hsz.nonneg _)
      (mul_nonneg hC hD0)
  linarith

end Calculus

section Rung

variable {G : Type*} [Group G]

/-- **`GSN4` (`gSecond_coupled`).** ORDER TWO UNDER A COUPLED RUNG OF GAUGE FIELDS. The fine
    field over the coarse field `v` is `X v ω`, with one law of `ω`. If the mean cost of the
    four fine fields over every coarse parallelogram is at most `M sup b sz g`, the mean of
    the largest size of the defect times the sum of its sizes is at most `ρ sup b sz g`, and
    `f` has at the reference field the quadratic response `Q`, the mean of `f` has the
    second-order constant `C M + Q ρ`. -/
theorem gSecond_coupled {Sc Sf Ω : Type*} [Fintype Sf] [DecidableEq Sc]
    [DecidableEq Sf] [MeasurableSpace Ω] (μ : Measure Ω) {sz : G → ℝ} (hsz : IsSize sz)
    {f : (Sf → G) → ℝ} {C Q M ρ : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hf : GSecond sz f C)
    (y₀ : Sf → G) (href : ∀ d : Sf → G, |f (y₀ * d) - f y₀| ≤ Q * (supSz sz d * l1 sz d))
    (X : (Sc → G) → Ω → (Sf → G)) (hint : ∀ v, Integrable (fun ω ↦ f (X v ω)) μ)
    (hcost : ∀ (v b : Sc → G) (P : Sc) (g : G),
      Integrable (fun ω ↦ gCost sz y₀ (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
        (X (v * Pi.mulSingle P g * b) ω)) μ ∧
      ∫ ω, gCost sz y₀ (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
        (X (v * Pi.mulSingle P g * b) ω) ∂μ ≤ M * supSz sz b * sz g)
    (hdef : ∀ (v b : Sc → G) (P : Sc) (g : G),
      Integrable (fun ω ↦ gDefectSq sz (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
        (X (v * Pi.mulSingle P g * b) ω)) μ ∧
      ∫ ω, gDefectSq sz (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
        (X (v * Pi.mulSingle P g * b) ω) ∂μ ≤ ρ * supSz sz b * sz g) :
    GSecond sz (fun v ↦ ∫ ω, f (X v ω) ∂μ) (C * M + Q * ρ) := by
  intro b v P g
  obtain ⟨hci, hcb⟩ := hcost v b P g
  obtain ⟨hdi, hdb⟩ := hdef v b P g
  have i1 := hint (v * Pi.mulSingle P g * b)
  have i2 := hint (v * b)
  have i3 := hint (v * Pi.mulSingle P g)
  have i4 := hint v
  have i12 : Integrable (fun ω ↦ f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω)) μ :=
    i1.sub i2
  have i123 : Integrable (fun ω ↦ f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω) -
      f (X (v * Pi.mulSingle P g) ω)) μ := i12.sub i3
  have s1 : ∫ ω, (f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω) -
      f (X (v * Pi.mulSingle P g) ω) + f (X v ω)) ∂μ =
      ∫ ω, (f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω) -
        f (X (v * Pi.mulSingle P g) ω)) ∂μ + ∫ ω, f (X v ω) ∂μ := integral_add i123 i4
  have s2 : ∫ ω, (f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω) -
      f (X (v * Pi.mulSingle P g) ω)) ∂μ =
      ∫ ω, (f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω)) ∂μ -
        ∫ ω, f (X (v * Pi.mulSingle P g) ω) ∂μ := integral_sub i12 i3
  have s3 : ∫ ω, (f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω)) ∂μ =
      ∫ ω, f (X (v * Pi.mulSingle P g * b) ω) ∂μ - ∫ ω, f (X (v * b) ω) ∂μ :=
    integral_sub i1 i2
  have hq : (∫ ω, f (X (v * Pi.mulSingle P g * b) ω) ∂μ -
      ∫ ω, f (X (v * Pi.mulSingle P g) ω) ∂μ) -
      (∫ ω, f (X (v * b) ω) ∂μ - ∫ ω, f (X v ω) ∂μ) =
      ∫ ω, (f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω) -
        f (X (v * Pi.mulSingle P g) ω) + f (X v ω)) ∂μ := by
    rw [s1, s2, s3]
    ring
  have hpt : ∀ ω, ‖f (X (v * Pi.mulSingle P g * b) ω) - f (X (v * b) ω) -
      f (X (v * Pi.mulSingle P g) ω) + f (X v ω)‖ ≤
      C * gCost sz y₀ (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω) +
        Q * gDefectSq sz (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω) := fun ω ↦ by
    rw [Real.norm_eq_abs]
    have h4 := abs_four_point_le_gCost hsz hf y₀ (X v ω) (X (v * b) ω)
      (X (v * Pi.mulSingle P g) ω) (X (v * Pi.mulSingle P g * b) ω)
    have h5 := href (conjBy (y₀⁻¹ * (X (v * Pi.mulSingle P g) ω * (X v ω)⁻¹ * X (v * b) ω))
      ((X (v * Pi.mulSingle P g) ω * (X v ω)⁻¹ * X (v * b) ω)⁻¹ *
        X (v * Pi.mulSingle P g * b) ω))
    rw [supSz_conjBy hsz, l1_conjBy hsz] at h5
    unfold gDefectSq
    linarith
  have hgi : Integrable (fun ω ↦
      C * gCost sz y₀ (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω) +
        Q * gDefectSq sz (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω)) μ := (hci.const_mul C).add (hdi.const_mul Q)
  have h1 := norm_integral_le_of_norm_le hgi (Filter.Eventually.of_forall hpt)
  have s4 : ∫ ω, (C * gCost sz y₀ (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω) +
        Q * gDefectSq sz (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω)) ∂μ =
      C * ∫ ω, gCost sz y₀ (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω) ∂μ +
        Q * ∫ ω, gDefectSq sz (X v ω) (X (v * b) ω) (X (v * Pi.mulSingle P g) ω)
          (X (v * Pi.mulSingle P g * b) ω) ∂μ := by
    rw [integral_add (hci.const_mul C) (hdi.const_mul Q), integral_const_mul,
      integral_const_mul]
  rw [Real.norm_eq_abs, s4] at h1
  have h2 := mul_le_mul_of_nonneg_left hcb hC
  have h3 := mul_le_mul_of_nonneg_left hdb hQ
  have e1 : gdiff1 (fun v ↦ ∫ ω, f (X v ω) ∂μ) b (v * Pi.mulSingle P g) =
      ∫ ω, f (X (v * Pi.mulSingle P g * b) ω) ∂μ - ∫ ω, f (X (v * Pi.mulSingle P g) ω) ∂μ :=
    rfl
  have e2 : gdiff1 (fun v ↦ ∫ ω, f (X v ω) ∂μ) b v =
      ∫ ω, f (X (v * b) ω) ∂μ - ∫ ω, f (X v ω) ∂μ := rfl
  have h6 : |gdiff1 (fun v ↦ ∫ ω, f (X v ω) ∂μ) b (v * Pi.mulSingle P g) -
      gdiff1 (fun v ↦ ∫ ω, f (X v ω) ∂μ) b v| ≤ (C * M + Q * ρ) * supSz sz b * sz g := by
    rw [e1, e2, hq]
    have e7 : (C * M + Q * ρ) * supSz sz b * sz g =
        C * (M * supSz sz b * sz g) + Q * (ρ * supSz sz b * sz g) := by ring
    rw [e7]
    linarith [h1, h2, h3]
  exact h6

end Rung

end

end Aperanton.SecondOrderNormOfFunctionsOfGaugeFieldsAndThePinnedBlockSensitivities4D

namespace Aperanton.SecondOrderNormOfFunctionsOfGaugeFieldsAndThePinnedBlockSensitivities4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D

noncomputable section

/-- **`GSN7` (`unboundedCold_of_anchor_reference_responses_and_second_order`).** THE WALK. If at
    every depth `k`, at every coupling above the last cold coupling of a cold box of the side
    `2 ^ k (2 L_c)`, there are widths, a size on the group bounded by `D`, second-order
    constants `C_h`, `C_f` of the two pinned blocks of the plaquette sum, bounds `r_h`, `r_f`
    of their responses to one link at one pair of base fields `V₀`, `V`, and
    `(2 P_h(V₀) - P_f(V)) + 2 Σ (r_h + C_h D²) + Σ (r_f + C_f D²) ≤ c (k + 1)`, the cold boxes
    are unbounded. -/
theorem unboundedCold_of_anchor_reference_responses_and_second_order {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {L_c : ℕ} [NeZero L_c] {c : ℝ} (hc : 0 < c)
    (hpin : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * (2 * L_c)) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * (2 * L_c)) ≤ 1 / 75 →
      ∃ (aSeq : ℕ → ℝ) (sz : G → ℝ) (D C_h C_f : ℝ) (r_h : Link4D (boxHalf4D L_c) → ℝ)
        (r_f : Link4D (boxFull4D L_c) → ℝ) (V₀ : Link4D (boxHalf4D L_c) → G)
        (V : Link4D (boxFull4D L_c) → G),
        IsSize sz ∧ (∀ g, sz g ≤ D) ∧ 0 ≤ C_h ∧ 0 ≤ C_f ∧
        GSecond sz (pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
          (plaqSum L.carrier.wilsonPlaq)) C_h ∧
        GSecond sz (pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
          (plaqSum L.carrier.wilsonPlaq)) C_f ∧
        (∀ (ℓ : Link4D (boxHalf4D L_c)) (h : G),
          |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) (V₀ * Pi.mulSingle ℓ h) -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V₀| ≤ r_h ℓ) ∧
        (∀ (ℓ : Link4D (boxFull4D L_c)) (h : G),
          |pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) (V * Pi.mulSingle ℓ h) -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V| ≤ r_f ℓ) ∧
        (2 * pinnedBlock L.carrier.wilsonPlaq aSeq β (boxHalf4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V₀ -
            pinnedBlock L.carrier.wilsonPlaq aSeq β (boxFull4D L_c) (k + 1)
              (plaqSum L.carrier.wilsonPlaq) V) +
          2 * (∑ ℓ, (r_h ℓ + C_h * D * D)) + (∑ ℓ, (r_f ℓ + C_f * D * D)) ≤
          c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine unboundedCold_of_linear_anchor_and_sensitivities (L_c := L_c) L hc fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq, sz, D, C_h, C_f, r_h, r_f, V₀, V, hsz, hD, hCh, hCf, hSh, hSf, hrh, hrf,
    hsum⟩ := hpin k β hβ hcold
  refine ⟨aSeq, fun ℓ : Link4D (boxHalf4D L_c) ↦ r_h ℓ + C_h * D * D,
    fun ℓ : Link4D (boxFull4D L_c) ↦ r_f ℓ + C_f * D * D, V₀, V, ?_, ?_, hsum⟩
  · intro ℓ V' g
    exact abs_update_sub_le_of_gSecond hsz hCh hSh hD V₀ hrh V' ℓ g
  · intro ℓ V' g
    exact abs_update_sub_le_of_gSecond hsz hCf hSf hD V hrf V' ℓ g

end

end Aperanton.SecondOrderNormOfFunctionsOfGaugeFieldsAndThePinnedBlockSensitivities4D
