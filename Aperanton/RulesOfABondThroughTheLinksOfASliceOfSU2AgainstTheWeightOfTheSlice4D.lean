/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StartOfTheLinesOfALinkAtASpinOfSU2InASeaOfSumsOfSpinCharacters4D
import Aperanton.TwoBondsOfSU2SummedOverTheSetsOfLinksAgainstTheWeightOfTheSlice4D

/-!
# The rules of a bond through the links of a slice of SU(2), against the weight of the slice

Namespace `Aperanton.RulesOfABondThroughTheLinks4D`.

Every link `e` of the slice carries a polynomial `P e` of its factor that is a sum of the
polynomials of the spins with coefficients that are not negative. `linkPP P V` is the integral
over the gauge members of the product of the polynomials of the links at the field `V`, and
`linkTP P a c p V` the same with a bond from `a` to `c` along the walk `p`. `wmean w (fun _ ↦ 1)`
is the integral against the weight of the slice.

* `linkTP_open_le2`, `linkTP_closed_le2`, `linkPP_spin_one_start`, `linkPP_spin_start`: the step
  with no step back and the two starts, at a field, with `linkStep` the term of a link.
* `linkPP_eq_linkTP_of_X`: a link that carries `X` is a bond along the link; `linkTP_symm`: a
  bond along a walk is the bond in the other direction along the walk in the other direction.
* `wmean_linkTP_open_le`, `wmean_linkTP_closed_le`, `wmean_linkPP_spin_one_le`,
  `wmean_linkPP_spin_le`: the same four rules against the weight of the slice;
  `wmean_linkStep`: the mean of the term of a link, as `linkStepMean`.
* `wmean_sq_linkPP_le`: THE CEILING. With a ceiling `m` of the second moment of the walk `p`
  against the functions free of the links of `p` off `D`, and constants at the links of `p` off
  `D`: the mean of `χ(walk)² · linkPP` is at most `m` times the mean of `linkPP`.
* `wmean_linkPP_mono`, `wmean_linkTP_mono`: the means grow with the family.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.RulesOfABondThroughTheLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SquareOfABondLessOneInAFamily4D (bondF_symm)
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.ClosedWalksOnTheTorus4D (Step revStep)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (spatW_nonneg)
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.StartOfTheLinesOfALink4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "holL" => BondThroughTheGaugeMembersOfTheSlice4D.hol
local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. The two integrals of the links of the slice -/

/-- The integral over the gauge members of the product of the polynomials of the links. -/
def linkPP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (V : Link3D M → SU2Group) : ℝ :=
  PP P (fun e : Link3D M ↦ e.1) far V Finset.univ

/-- The same with a bond from `a` to `c` along the walk `p`. -/
def linkTP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) (a c : Site3D M)
    (p : List (Step M)) (V : Link3D M → SU2Group) : ℝ :=
  TP P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V)

theorem continuous_polyF_joint {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) :
    Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      polyF P (fun e : Link3D M ↦ e.1) far q.1 Finset.univ q.2 := by
  unfold polyF
  refine continuous_finsetProd _ fun e _ ↦ ?_
  have hb : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 e.1 (far e) (q.1 e) :=
    continuous_bondF_joint e.1 (far e) (Wf := fun V ↦ V e) (continuous_apply e)
  exact (P e).continuous.comp hb

theorem continuous_linkPP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) :
    Continuous fun V : Link3D M → SU2Group ↦ linkPP P V := by
  unfold linkPP PP
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ polyF P (fun e : Link3D M ↦ e.1) far V Finset.univ τ)
    (continuous_polyF_joint P)

theorem continuous_linkTP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) :
    Continuous fun V : Link3D M → SU2Group ↦ linkTP P a c p V := by
  have hj : Continuous fun q : (Link3D M → SU2Group) × (Site3D M → SU2Group) ↦
      bondF q.2 a c (walkVal p q.1) *
        polyF P (fun e : Link3D M ↦ e.1) far q.1 Finset.univ q.2 :=
    (continuous_bondF_joint a c (continuous_walkVal p)).mul (continuous_polyF_joint P)
  unfold linkTP TP
  exact continuous_integral_compact (siteHaar3D SU2Group M)
    (fun V τ ↦ bondF τ a c (walkVal p V) *
      polyF P (fun e : Link3D M ↦ e.1) far V Finset.univ τ) hj

theorem linkPP_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) (V : Link3D M → SU2Group) : 0 ≤ linkPP P V :=
  PP_nonneg_snn P _ far V Finset.univ fun i _ ↦ hP i

theorem linkTP_nonneg {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) (a c : Site3D M) (p : List (Step M)) (V : Link3D M → SU2Group) :
    0 ≤ linkTP P a c p V :=
  TP_nonneg_snn P _ far V Finset.univ (fun i _ ↦ hP i) a c _

/-- A link that carries a constant: the integral does not hold the field at the link. -/
theorem linkPP_update_field {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    {e : Link3D M} {k : ℝ} (hPe : P e = C k) (V : Link3D M → SU2Group) (y : SU2Group) :
    linkPP P (Function.update V e y) = linkPP P V := by
  unfold linkPP PP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  unfold polyF
  refine Finset.prod_congr rfl fun f _ ↦ ?_
  by_cases hfe : f = e
  · rw [hfe, hPe, eval_C, eval_C]
  · rw [Function.update_of_ne hfe]

/-! ## Section 2. The term of a link, and the rules at a field -/

/-- The term of the link `i` at the site `c` in the step with no step back of a bond from `a`
along the walk `p`. -/
def linkStep {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X]) (a c : Site3D M)
    (p : List (Step M)) (σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X]) (i : Link3D M)
    (V : Link3D M → SU2Group) : ℝ :=
  2 * linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V +
    σ i * ((if oth c i = a then
        4 / 5 * χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 * linkPP (Function.update P i X) V
      else 0) +
      ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
        linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
          (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V)

theorem stepTerm_link {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X])
    (i : Link3D M) (V : Link3D M → SU2Group) :
    stepTerm P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V) σ Q i =
      linkStep P a c p σ Q i V := by
  unfold stepTerm linkStep linkTP linkPP
  simp only [walkVal_step]
  rfl

/-- **The step with no step back, for a bond that ends off its first site.** -/
theorem linkTP_open_le2 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    {a c : Site3D M} (hca : c ≠ a) (p : List (Step M)) (s σ : Link3D M → ℝ)
    (Q : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ atS Finset.univ c, 0 ≤ σ i)
    (hq : ∀ i ∈ atS Finset.univ c, SNN (P i - C (s i)))
    (hd : ∀ i ∈ atS Finset.univ c, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ atS Finset.univ c,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i)))
    (V : Link3D M → SU2Group) :
    4 * linkTP P a c p V ≤ ∑ i ∈ atS Finset.univ c, linkStep P a c p σ Q i V := by
  have h := TP_open_le2 P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) hca (walkVal p V) s σ Q hs hσ hq hd hρ
  have e : ∑ i ∈ atS Finset.univ c, linkStep P a c p σ Q i V =
      ∑ i ∈ atS Finset.univ c,
        stepTerm P (fun e : Link3D M ↦ e.1) far V Finset.univ a c (walkVal p V) σ Q i :=
    Finset.sum_congr rfl fun i _ ↦ (stepTerm_link P a c p σ Q i V).symm
  rw [e]
  exact h

/-- **The step with no step back, for a bond that ends at its first site.** -/
theorem linkTP_closed_le2 {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (a : Site3D M) (p : List (Step M)) (s σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X])
    (hσ : ∀ i ∈ atS Finset.univ a, 0 ≤ σ i)
    (hq : ∀ i ∈ atS Finset.univ a, SNN (P i - C (s i)))
    (hd : ∀ i ∈ atS Finset.univ a, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ atS Finset.univ a,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i)))
    (V : Link3D M → SU2Group) :
    4 * linkTP P a a p V ≤
      2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V := by
  have h := TP_closed_le2 P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) a (walkVal p V) s σ Q hσ hq hd hρ
  have e : ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V =
      ∑ i ∈ atS Finset.univ a,
        stepTerm P (fun e : Link3D M ↦ e.1) far V Finset.univ a a (walkVal p V) σ Q i :=
    Finset.sum_congr rfl fun i _ ↦ (stepTerm_link P a a p σ Q i V).symm
  rw [e]
  have e2 : 2 * (χ (walkVal p V) ^ 2 * linkPP P V) =
      2 * χ (walkVal p V) ^ 2 * PP P (fun e : Link3D M ↦ e.1) far V Finset.univ := by
    unfold linkPP
    ring
  rw [e2]
  exact h

/-- **The start at the spin one.** -/
theorem linkPP_spin_one_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M) (hPg : P g = sP 2) (s σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X])
    (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ σ i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hd : ∀ i ∈ (atS Finset.univ (far g)).erase g, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i)))
    (V : Link3D M → SU2Group) :
    5 * linkPP P V ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i V := by
  have h := spin_one_start P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) hPg s σ Q hs hσ hq hd hρ
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g,
      linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        stepTerm (Function.update P g X) (fun e : Link3D M ↦ e.1) far V Finset.univ g.1 (far g)
          (V g) σ Q i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← stepTerm_link, walkVal_single]
  rw [e]
  exact h

/-- **The start at a spin from three halves.** -/
theorem linkPP_spin_start {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e))
    (g : Link3D M) (k : ℕ) (hPg : P g = sP (k + 3)) (s σ : Link3D M → ℝ)
    (Q : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ σ i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hd : ∀ i ∈ (atS Finset.univ (far g)).erase g, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i)))
    (V : Link3D M → SU2Group) :
    ((k : ℝ) + 6) * linkPP P V ≤
      (k : ℝ) * linkPP (Function.update P g (sP (k + 1))) V +
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V := by
  have h := spin_start P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (fun i _ h ↦ hloop i h.symm) (fun i _ ↦ hP i) (Finset.mem_univ g) k hPg s σ Q hs hσ hq hd
    hρ
  have e : ∑ i ∈ (atS Finset.univ (far g)).erase g,
      linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V =
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        stepTerm (Function.update P g (sP (k + 2))) (fun e : Link3D M ↦ e.1) far V Finset.univ
          g.1 (far g) (V g) σ Q i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← stepTerm_link, walkVal_single]
  rw [e]
  exact h

/-- A link that carries `X` is a bond along the link. -/
theorem linkPP_eq_linkTP_of_X {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (g : Link3D M) (hPg : P g = X) (V : Link3D M → SU2Group) :
    linkPP P V = linkTP (Function.update P g 1) g.1 (far g) [(g, false)] V := by
  have h := PP_update_X_mul P (fun e : Link3D M ↦ e.1) far V (B := Finset.univ)
    (Finset.mem_univ g) 1
  rw [mul_one, ← hPg, Function.update_eq_self] at h
  unfold linkPP linkTP
  rw [walkVal_single, h]

/-- A bond along a walk is the bond in the other direction along the walk in the other
direction. -/
theorem linkTP_symm {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (V : Link3D M → SU2Group) :
    linkTP P a c p V = linkTP P c a (revWalk p) V := by
  unfold linkTP TP
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change bondF τ a c (walkVal p V) * polyF P (fun e : Link3D M ↦ e.1) far V Finset.univ τ =
    bondF τ c a (walkVal (revWalk p) V) * polyF P (fun e : Link3D M ↦ e.1) far V Finset.univ τ
  rw [walkVal_revWalk_inv, bondF_symm τ a c (walkVal p V)]

/-! ## Section 3. The rules against the weight of the slice -/

/-- The mean of the term of a link. -/
def linkStepMean {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (w : Plane4 → SU2Group → ℝ)
    (P : Link3D M → ℝ[X]) (a c : Site3D M) (p : List (Step M)) (σ : Link3D M → ℝ)
    (Q : Link3D M → ℝ[X]) (i : Link3D M) : ℝ :=
  2 * wmean w (fun _ ↦ 1)
      (fun V ↦ linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V) +
    σ i * ((if oth c i = a then
        4 / 5 * wmean w (fun _ ↦ 1) (fun V ↦
          χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 * linkPP (Function.update P i X) V)
      else 0) +
      ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
        wmean w (fun _ ↦ 1) (fun V ↦
          linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
            (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V))

theorem continuous_sq_linkPP {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (p : List (Step M)) :
    Continuous fun V : Link3D M → SU2Group ↦ χ (walkVal p V) ^ 2 * linkPP P V :=
  (((continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p)).pow 2).mul
    (continuous_linkPP P)

theorem continuous_linkStep {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (P : Link3D M → ℝ[X])
    (a c : Site3D M) (p : List (Step M)) (σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X])
    (i : Link3D M) : Continuous fun V : Link3D M → SU2Group ↦ linkStep P a c p σ Q i V := by
  unfold linkStep
  refine (continuous_const.mul (continuous_linkTP _ _ _ _)).add (continuous_const.mul
    (Continuous.add ?_ (continuous_finsetSum _ fun j _ ↦ continuous_linkTP _ _ _ _)))
  by_cases hca : oth c i = a
  · simp only [hca, ↓reduceIte]
    have h := continuous_sq_linkPP (Function.update P i X) (p ++ [(i, stB c i)])
    have e : (fun V : Link3D M → SU2Group ↦ 4 / 5 * χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
        linkPP (Function.update P i X) V) = fun V ↦ 4 / 5 *
          (χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 * linkPP (Function.update P i X) V) := by
      funext V
      ring
    rw [e]
    exact continuous_const.mul h
  · simp only [hca, ↓reduceIte]
    exact continuous_const

/-- The mean of the term of a link. -/
theorem wmean_linkStep {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (P : Link3D M → ℝ[X]) (a c : Site3D M) (p : List (Step M))
    (σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X]) (i : Link3D M) :
    wmean w (fun _ ↦ 1) (fun V ↦ linkStep P a c p σ Q i V) = linkStepMean w P a c p σ Q i := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have c1 : Continuous fun V : Link3D M → SU2Group ↦
      linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V :=
    continuous_linkTP _ _ _ _
  have c2 : Continuous fun V : Link3D M → SU2Group ↦
      χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 * linkPP (Function.update P i X) V :=
    continuous_sq_linkPP _ _
  have c3 : ∀ j : Link3D M, Continuous fun V : Link3D M → SU2Group ↦
      linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
        (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V :=
    fun j ↦ continuous_linkTP _ _ _ _
  have cS : Continuous fun V : Link3D M → SU2Group ↦
      ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
        linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
          (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V :=
    continuous_finsetSum _ fun j _ ↦ c3 j
  have hS := wmean_sum hw hΦc ((atS Finset.univ (oth c i)).erase i)
    (fun j V ↦ linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
      (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V) c3
  unfold linkStepMean
  by_cases hca : oth c i = a
  · have e : (fun V : Link3D M → SU2Group ↦ linkStep P a c p σ Q i V) = fun V ↦
        2 * linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V +
          σ i * (4 / 5 * (χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
              linkPP (Function.update P i X) V) +
            ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
              linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
                (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V) := by
      funext V
      unfold linkStep
      simp only [hca, ↓reduceIte]
      ring
    have h1 := wmean_add hw hΦc (continuous_const.mul c1)
      (continuous_const.mul ((continuous_const.mul c2).add cS))
      (F := fun V ↦ 2 * linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V)
      (G := fun V ↦ σ i * (4 / 5 * (χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i X) V) +
        ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
          linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
            (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V))
    have h2 := wmean_add hw hΦc (continuous_const.mul c2) cS
      (F := fun V ↦ 4 / 5 * (χ (walkVal (p ++ [(i, stB c i)]) V) ^ 2 *
          linkPP (Function.update P i X) V))
      (G := fun V ↦ ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
          linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
            (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V)
    rw [e, h1, wmean_const_mul, wmean_const_mul, h2, wmean_const_mul, hS]
    simp only [hca, ↓reduceIte]
  · have e : (fun V : Link3D M → SU2Group ↦ linkStep P a c p σ Q i V) = fun V ↦
        2 * linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V +
          σ i * ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
              linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
                (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V := by
      funext V
      unfold linkStep
      simp only [hca, ↓reduceIte, zero_add]
    have h1 := wmean_add hw hΦc (continuous_const.mul c1) (continuous_const.mul cS)
      (F := fun V ↦ 2 * linkTP (Function.update P i (Q i)) a (oth c i) (p ++ [(i, stB c i)]) V)
      (G := fun V ↦ σ i * ∑ j ∈ (atS Finset.univ (oth c i)).erase i,
          linkTP (Function.update (Function.update P i X) j (derivative (P j))) a
            (oth (oth c i) j) (p ++ [(i, stB c i)] ++ [(j, stB (oth c i) j)]) V)
    rw [e, h1, wmean_const_mul, wmean_const_mul, hS]
    simp only [hca, ↓reduceIte, zero_add]

/-- **The step with no step back against the weight of the slice, for a bond that ends off its
first site.** -/
theorem wmean_linkTP_open_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) {a c : Site3D M} (hca : c ≠ a) (p : List (Step M))
    (s σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ atS Finset.univ c, 0 ≤ σ i)
    (hq : ∀ i ∈ atS Finset.univ c, SNN (P i - C (s i)))
    (hd : ∀ i ∈ atS Finset.univ c, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ atS Finset.univ c,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    4 * wmean w (fun _ ↦ 1) (fun V ↦ linkTP P a c p V) ≤
      ∑ i ∈ atS Finset.univ c, linkStepMean w P a c p σ Q i := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hmono : wmean w (fun _ ↦ 1) (fun V ↦ 4 * linkTP P a c p V) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ atS Finset.univ c, linkStep P a c p σ Q i V) :=
    wmean_mono hw hw0 hΦc hΦ0
      (continuous_const.mul (continuous_linkTP P a c p))
      (continuous_finsetSum (atS Finset.univ c) fun i _ ↦ continuous_linkStep P a c p σ Q i)
      (fun V ↦ linkTP_open_le2 hloop P hP hca p s σ Q hs hσ hq hd hρ V)
  calc 4 * wmean w (fun _ ↦ 1) (fun V ↦ linkTP P a c p V)
      = wmean w (fun _ ↦ 1) (fun V ↦ 4 * linkTP P a c p V) :=
        (wmean_const_mul w (fun _ ↦ 1) (fun V ↦ linkTP P a c p V) 4).symm
    _ ≤ wmean w (fun _ ↦ 1)
          (fun V ↦ ∑ i ∈ atS Finset.univ c, linkStep P a c p σ Q i V) := hmono
    _ = ∑ i ∈ atS Finset.univ c,
          wmean w (fun _ ↦ 1) (fun V ↦ linkStep P a c p σ Q i V) :=
        wmean_sum hw hΦc (atS Finset.univ c) (fun i V ↦ linkStep P a c p σ Q i V)
          fun i ↦ continuous_linkStep P a c p σ Q i
    _ = ∑ i ∈ atS Finset.univ c, linkStepMean w P a c p σ Q i :=
        Finset.sum_congr rfl fun i _ ↦ wmean_linkStep hw P a c p σ Q i

/-- **The step with no step back against the weight of the slice, for a bond that ends at its
first site.** -/
theorem wmean_linkTP_closed_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) (a : Site3D M) (p : List (Step M)) (s σ : Link3D M → ℝ)
    (Q : Link3D M → ℝ[X])
    (hσ : ∀ i ∈ atS Finset.univ a, 0 ≤ σ i)
    (hq : ∀ i ∈ atS Finset.univ a, SNN (P i - C (s i)))
    (hd : ∀ i ∈ atS Finset.univ a, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ atS Finset.univ a,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    4 * wmean w (fun _ ↦ 1) (fun V ↦ linkTP P a a p V) ≤
      2 * wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkStepMean w P a a p σ Q i := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have cA : Continuous fun V : Link3D M → SU2Group ↦
      2 * (χ (walkVal p V) ^ 2 * linkPP P V) := continuous_const.mul (continuous_sq_linkPP P p)
  have cB : Continuous fun V : Link3D M → SU2Group ↦
      ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V :=
    continuous_finsetSum (atS Finset.univ a) fun i _ ↦ continuous_linkStep P a a p σ Q i
  have hmono : wmean w (fun _ ↦ 1) (fun V ↦ 4 * linkTP P a a p V) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V) :=
    wmean_mono hw hw0 hΦc hΦ0
      (continuous_const.mul (continuous_linkTP P a a p)) (cA.add cB)
      (fun V ↦ linkTP_closed_le2 hloop P hP a p s σ Q hσ hq hd hρ V)
  have e1 : wmean w (fun _ ↦ 1) (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V) +
        ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V) =
      wmean w (fun _ ↦ 1) (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V)) +
        wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V) :=
    wmean_add hw hΦc cA cB
  have e2 : wmean w (fun _ ↦ 1) (fun V ↦ 2 * (χ (walkVal p V) ^ 2 * linkPP P V)) =
      2 * wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) :=
    wmean_const_mul w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) 2
  have e3 : wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ atS Finset.univ a, linkStep P a a p σ Q i V) =
      ∑ i ∈ atS Finset.univ a, linkStepMean w P a a p σ Q i :=
    (wmean_sum hw hΦc (atS Finset.univ a) (fun i V ↦ linkStep P a a p σ Q i V)
      fun i ↦ continuous_linkStep P a a p σ Q i).trans
      (Finset.sum_congr rfl fun i _ ↦ wmean_linkStep hw P a a p σ Q i)
  have e0 : wmean w (fun _ ↦ 1) (fun V ↦ 4 * linkTP P a a p V) =
      4 * wmean w (fun _ ↦ 1) (fun V ↦ linkTP P a a p V) :=
    wmean_const_mul w (fun _ ↦ 1) (fun V ↦ linkTP P a a p V) 4
  rw [e0, e1, e2, e3] at hmono
  exact hmono

/-- **The start at the spin one against the weight of the slice.** -/
theorem wmean_linkPP_spin_one_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) (g : Link3D M) (hPg : P g = sP 2) (s σ : Link3D M → ℝ)
    (Q : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ σ i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hd : ∀ i ∈ (atS Finset.univ (far g)).erase g, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    5 * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) ≤
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStepMean w (Function.update P g X) g.1 (far g) [(g, false)] σ Q i := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hmono : wmean w (fun _ ↦ 1) (fun V ↦ 5 * linkPP P V) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i V) :=
    wmean_mono hw hw0 hΦc hΦ0
      (continuous_const.mul (continuous_linkPP P))
      (continuous_finsetSum ((atS Finset.univ (far g)).erase g) fun i _ ↦
        continuous_linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i)
      (fun V ↦ linkPP_spin_one_start hloop P hP g hPg s σ Q hs hσ hq hd hρ V)
  have e0 : wmean w (fun _ ↦ 1) (fun V ↦ 5 * linkPP P V) =
      5 * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) :=
    wmean_const_mul w (fun _ ↦ 1) (fun V ↦ linkPP P V) 5
  have e3 : wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i V) =
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStepMean w (Function.update P g X) g.1 (far g) [(g, false)] σ Q i :=
    (wmean_sum hw hΦc ((atS Finset.univ (far g)).erase g)
      (fun i V ↦ linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i V)
      fun i ↦ continuous_linkStep (Function.update P g X) g.1 (far g) [(g, false)] σ Q i).trans
      (Finset.sum_congr rfl fun i _ ↦
        wmean_linkStep hw (Function.update P g X) g.1 (far g) [(g, false)] σ Q i)
  rw [e0, e3] at hmono
  exact hmono

/-- **The start at a spin from three halves against the weight of the slice.** -/
theorem wmean_linkPP_spin_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hloop : ∀ e : Link3D M, far e ≠ e.1) {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) (P : Link3D M → ℝ[X])
    (hP : ∀ e, SNN (P e)) (g : Link3D M) (k : ℕ) (hPg : P g = sP (k + 3))
    (s σ : Link3D M → ℝ) (Q : Link3D M → ℝ[X]) (hs : ∀ i, 0 ≤ s i)
    (hσ : ∀ i ∈ (atS Finset.univ (far g)).erase g, 0 ≤ σ i)
    (hq : ∀ i ∈ (atS Finset.univ (far g)).erase g, SNN (P i - C (s i)))
    (hd : ∀ i ∈ (atS Finset.univ (far g)).erase g, derivative (P i) = C (σ i) * X + Q i)
    (hρ : ∀ i ∈ (atS Finset.univ (far g)).erase g,
      SNN (X * derivative (P i) - (P i - C (s i)) - C (σ i))) :
    ((k : ℝ) + 6) * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) ≤
      (k : ℝ) * wmean w (fun _ ↦ 1) (fun V ↦ linkPP (Function.update P g (sP (k + 1))) V) +
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkStepMean w (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i := by
  have hΦc : Continuous fun _ : Link3D M → SU2Group ↦ (1 : ℝ) := continuous_const
  have hΦ0 : ∀ _ : Link3D M → SU2Group, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have cA : Continuous fun V : Link3D M → SU2Group ↦
      (k : ℝ) * linkPP (Function.update P g (sP (k + 1))) V :=
    continuous_const.mul (continuous_linkPP _)
  have cB : Continuous fun V : Link3D M → SU2Group ↦
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V :=
    continuous_finsetSum _ fun i _ ↦
      continuous_linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i
  have hmono : wmean w (fun _ ↦ 1) (fun V ↦ ((k : ℝ) + 6) * linkPP P V) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ (k : ℝ) * linkPP (Function.update P g (sP (k + 1))) V +
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V) :=
    wmean_mono hw hw0 hΦc hΦ0
      (continuous_const.mul (continuous_linkPP P)) (cA.add cB)
      (fun V ↦ linkPP_spin_start hloop P hP g k hPg s σ Q hs hσ hq hd hρ V)
  have e0 : wmean w (fun _ ↦ 1) (fun V ↦ ((k : ℝ) + 6) * linkPP P V) =
      ((k : ℝ) + 6) * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) :=
    wmean_const_mul w (fun _ ↦ 1) (fun V ↦ linkPP P V) ((k : ℝ) + 6)
  have e1 : wmean w (fun _ ↦ 1) (fun V ↦ (k : ℝ) * linkPP (Function.update P g (sP (k + 1))) V +
        ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V) =
      wmean w (fun _ ↦ 1) (fun V ↦ (k : ℝ) * linkPP (Function.update P g (sP (k + 1))) V) +
        wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
          linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V) :=
    wmean_add hw hΦc cA cB
  have e2 : wmean w (fun _ ↦ 1)
        (fun V ↦ (k : ℝ) * linkPP (Function.update P g (sP (k + 1))) V) =
      (k : ℝ) * wmean w (fun _ ↦ 1) (fun V ↦ linkPP (Function.update P g (sP (k + 1))) V) :=
    wmean_const_mul w (fun _ ↦ 1)
      (fun V ↦ linkPP (Function.update P g (sP (k + 1))) V) (k : ℝ)
  have e3 : wmean w (fun _ ↦ 1) (fun V ↦ ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V) =
      ∑ i ∈ (atS Finset.univ (far g)).erase g,
        linkStepMean w (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i :=
    (wmean_sum hw hΦc ((atS Finset.univ (far g)).erase g)
      (fun i V ↦ linkStep (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i V)
      fun i ↦ continuous_linkStep (Function.update P g (sP (k + 2))) g.1 (far g)
        [(g, false)] σ Q i).trans
      (Finset.sum_congr rfl fun i _ ↦
        wmean_linkStep hw (Function.update P g (sP (k + 2))) g.1 (far g) [(g, false)] σ Q i)
  rw [e0, e1, e2, e3] at hmono
  exact hmono

/-! ## Section 4. The ceiling of a closed walk, and the growth with the family -/

/-- **The ceiling.** -/
theorem wmean_sq_linkPP_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (P : Link3D M → ℝ[X]) (hP : ∀ e, SNN (P e)) (p : List (Step M))
    (D : Finset (Link3D M)) {m : ℝ} (hm : MomentCeilingOff w p D m)
    (hfree : ∀ e ∈ p.map Prod.fst, e ∉ D → ∃ k : ℝ, P e = C k) :
    wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) ≤
      m * wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) := by
  have h := hm (fun V ↦ linkPP P V) (continuous_linkPP P) (fun V ↦ linkPP_nonneg P hP V)
    (fun e he heD V y ↦ by
      obtain ⟨k, hk⟩ := hfree e he heD
      exact linkPP_update_field P hk V y)
  have eL : wmean w (fun _ ↦ 1) (fun V ↦ χ (walkVal p V) ^ 2 * linkPP P V) =
      ∫ V, χ (walkVal p V) ^ 2 * linkPP P V * spatW SU2Group w V
        ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change χ (walkVal p V) ^ 2 * linkPP P V * 1 * spatW SU2Group w V =
      χ (walkVal p V) ^ 2 * linkPP P V * spatW SU2Group w V
    ring
  have eR : wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) =
      ∫ V, linkPP P V * spatW SU2Group w V ∂(sliceHaar3D SU2Group M) := by
    unfold wmean
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change linkPP P V * 1 * spatW SU2Group w V = linkPP P V * spatW SU2Group w V
    ring
  rw [eL, eR]
  exact h

/-- The mean of `linkPP` grows with the family. -/
theorem wmean_linkPP_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) {P P' : Link3D M → ℝ[X]}
    (hP : ∀ e, SNN (P e)) (hP' : ∀ e, SNN (P' e)) (h : ∀ e, SNN (P' e - P e)) :
    wmean w (fun _ ↦ 1) (fun V ↦ linkPP P V) ≤ wmean w (fun _ ↦ 1) (fun V ↦ linkPP P' V) :=
  wmean_mono hw hw0 continuous_const (fun _ ↦ zero_le_one) (continuous_linkPP P)
    (continuous_linkPP P') fun V ↦
      PP_mono_fam _ far V (fun i _ ↦ hP i) (fun i _ ↦ hP' i) fun i _ ↦ h i

/-- The mean of `linkTP` grows with the family. -/
theorem wmean_linkTP_mono {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {w : Plane4 → SU2Group → ℝ}
    (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g) {P P' : Link3D M → ℝ[X]}
    (hP : ∀ e, SNN (P e)) (hP' : ∀ e, SNN (P' e)) (h : ∀ e, SNN (P' e - P e))
    (a c : Site3D M) (p : List (Step M)) :
    wmean w (fun _ ↦ 1) (fun V ↦ linkTP P a c p V) ≤
      wmean w (fun _ ↦ 1) (fun V ↦ linkTP P' a c p V) :=
  wmean_mono hw hw0 continuous_const (fun _ ↦ zero_le_one) (continuous_linkTP P a c p)
    (continuous_linkTP P' a c p) fun V ↦
      TP_mono_fam _ far V (fun i _ ↦ hP i) (fun i _ ↦ hP' i) (fun i _ ↦ h i) a c _

end

end Aperanton.RulesOfABondThroughTheLinks4D
