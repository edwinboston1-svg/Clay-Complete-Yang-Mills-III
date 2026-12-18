/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D
import Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D

/-!
# The slope at tilt zero of the stapled step from terms on two slices, and the step with the
curvature of the tilt

Namespace
`Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D`.

The slope at tilt zero of the stapled step is `2 ⟨R_h⟩ - ⟨R_f⟩`, the means under Wilson's weight
at the colder coupling of the remainders of the half box and of the full box (the logarithm of
the ratio of the carried weight to Wilson's weight). If the two remainders lie, at every
configuration, between a constant plus a sum of terms on two slices,

`R_h ≤ κ_h + ∑ Φ i (q i)`,   `κ_f + ∑ (Φ i (p i) + Φ i (p' i)) ≤ R_f`,

then that slope is at most `2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1)`, `r` a bound of the
comparison of the box of half the side at the colder coupling. With a bound `c_hi` of the
curvature of the tilt (twice the tilted variance of `R_h` less the tilted variance of `R_f`) the
step follows with the second-order part `c_hi / 2`, in which the two boxes are centred.

* `ymExpect4D_polymerRem_stapled_congr_coarse`: the mean of the remainder of the stapled step is
  carried along an equality of the sides of the coarse box.
* `continuous_polymerRem_stapled`: the remainder of the stapled step is continuous.
* `tiltSlope_zero_le_of_twoSlice_sandwich`: the bound of the slope at tilt zero, at the side `2N`
  with the coarse boxes written `cons4 (2N) (slice4 N)` and `cons4 (4N) (slice4 N)`.
* `swapDefect4D_le_of_twoSlice_sandwich_and_curvature`:
  `A(β; 4N) ≤ A(b; 2N) + 2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1) + c_hi / 2`.
* `StapledTwoSliceSandwich`, `swapDefect4D_le_of_stapledTwoSliceSandwich`: the sandwich, the
  bound of the curvature and the budget `2 κ_h - κ_f + (∑ C i) σ + c_hi / 2 ≤ δ` as one
  statement; where the box of the side `K` reads at most `r ≤ 1/40` and
  `6 (exp (43 r) - 1) ≤ σ` it gives `A(β; 4K) ≤ A(b; 2K) + δ`.
* `simple_gap_along_lastCold_and_tendsto_of_stapledTwoSliceSandwich_where_cold_at_a_depth`: for
  every compact connected simple Lie group, cold boxes at unbounded couplings, the mass gap
  `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence, from the sandwich
  at the half side `K = 2 ^ J N · N` at some sharpness, with the factor `516 deepBar (J N)` and
  the budget `1 / 45 - deepBar (J N + 1)`, asked only where the boxes of the sides `K` and `2K`
  at the colder coupling read at most `deepBar (J N)` and `deepBar (J N + 1)`:

  `2 κ_h - κ_f + 516 (∑ C i) deepBar (J N) + c_hi / 2 + deepBar (J N + 1) ≤ 1 / 45`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSlab4D (boxHalf4D_two_mul_eq_cons4)
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

noncomputable section

/-! ## Part 1. The remainder of the stapled step on a coarse box written in two ways -/

section General

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of the remainder of the stapled step is carried along an equality of the sides of
    the coarse box. -/
lemma ymExpect4D_polymerRem_stapled_congr_coarse {Nf Nc Nc' : Fin 4 → ℕ}
    [∀ μ, NeZero (Nf μ)] [h1 : ∀ μ, NeZero (Nc μ)] [h2 : ∀ μ, NeZero (Nc' μ)] (h : Nc = Nc')
    (s : G → ℝ) (a β b : ℝ) :
    ymExpect4D G s b Nc (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) =
      ymExpect4D G s b Nc'
        (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc') s a) s β b) := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- The remainder of the stapled step is continuous. -/
lemma continuous_polymerRem_stapled {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) :
    Continuous (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) := by
  have hfun : polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b =
      fun V ↦ coarseEffAction G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V -
        wilsonAction4D s b V := funext (polymerRem_stapled_eq G hs a β b)
  rw [hfun]
  exact (continuous_coarseEffAction_stapled G hs a β).sub (continuous_wilsonAction4D_eff G hs b)

end General

/-! ## Part 2. The slope at tilt zero from a sandwich by terms on two slices, and the step -/

section Step

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The slope at tilt zero of the stapled step from a sandwich of the two remainders by terms
    on two slices.** At the side `2N`, for the plaquette function of a representation, a
    sharpness `a`, couplings `β` and `b ≥ 0`: let `Φ i`, `i ∈ S`, be finitely many continuous
    functions of two slices, gauge invariant in each, with `|Φ i| ≤ C i`, read on two slices
    `n i + 1 ≤ N` stops apart, and suppose that at every configuration of the coarse half box
    the remainder is at most `κ_h + ∑ Φ i (q i)` and at every configuration of the coarse full
    box the remainder is at least `κ_f + ∑ (Φ i (p i) + Φ i (p' i))`. Then, with `r ≤ 1/40` a
    bound of the comparison of the side `N` at `b`, the slope at tilt zero is at most
    `2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1)`. -/
theorem tiltSlope_zero_le_of_twoSlice_sandwich {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ}
    (hb : 0 ≤ b) (a β : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {r : ℝ} (hr : swapDefect4D G (charPlaq G R) b N ≤ r) (hr40 : r ≤ 1 / 40)
    {ι : Type*} (S : Finset ι)
    (Φ : ι → (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : ∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦ Φ i x.1 x.2))
    (hΦl : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb)
    (hΦr : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ Va Vb : Link3D (slice4 N) → G, |Φ i Va Vb| ≤ C i)
    (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (p p' : ι → ZMod (2 * (2 * N))) (q : ι → ZMod (2 * N)) {κh κf : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf + ∑ i ∈ S, (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V) ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V) :
    tiltSlope G (charPlaq G R) a β b (2 * N) 0 ≤
      2 * κh - κf + 6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  obtain ⟨h0, -, -⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b (2 * N)
  have eh : ymExpect4D G (charPlaq G R) b (boxHalf4D (2 * N))
        (remHalf G (charPlaq G R) a β b (2 * N)) =
      ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) :=
    ymExpect4D_polymerRem_stapled_congr_coarse G (boxHalf4D_two_mul_eq_cons4 N)
      (charPlaq G R) a β b
  have ef : ymExpect4D G (charPlaq G R) b (boxFull4D (2 * N))
        (remFull G (charPlaq G R) a β b (2 * N)) =
      ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) :=
    ymExpect4D_polymerRem_stapled_congr_coarse G (boxFull4D_two_mul_eq_cons4 N)
      (charPlaq G R) a β b
  rw [h0, eh, ef]
  have hcq : ∀ i ∈ S, Continuous (pairAt (L := 2 * N) (Φ i) (n i) (q i)) := fun i hi ↦
    continuous_pairAt (hΦ i hi) (n i) (q i)
  have hcp : ∀ i ∈ S, Continuous (pairAt (L := 2 * (2 * N)) (Φ i) (n i) (p i)) := fun i hi ↦
    continuous_pairAt (hΦ i hi) (n i) (p i)
  have hcp' : ∀ i ∈ S, Continuous (pairAt (L := 2 * (2 * N)) (Φ i) (n i) (p' i)) :=
    fun i hi ↦ continuous_pairAt (hΦ i hi) (n i) (p' i)
  have hEh : Continuous fun V : Link4D (cons4 (2 * N) (slice4 N)) → G ↦
      ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V := continuous_finsetSum S hcq
  have hEf : Continuous fun V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G ↦
      ∑ i ∈ S, (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V) :=
    continuous_finsetSum S fun i hi ↦ (hcp i hi).add (hcp' i hi)
  -- the two means of the remainders against the means of the energies
  have hmonoh : ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) ≤
      ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (fun V ↦ κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) :=
    ymExpect4D_mono G hs b (cons4 (2 * N) (slice4 N))
      (continuous_polymerRem_stapled G (Nf := boxHalf4D (2 * (2 * N)))
        (Nc := cons4 (2 * N) (slice4 N)) hs a β b)
      (continuous_const.add hEh) hup
  have hmonof : ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ κf + ∑ i ∈ S,
          (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)) ≤
      ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b) :=
    ymExpect4D_mono G hs b (cons4 (2 * (2 * N)) (slice4 N))
      (continuous_const.add hEf)
      (continuous_polymerRem_stapled G (Nf := boxFull4D (2 * (2 * N)))
        (Nc := cons4 (2 * (2 * N)) (slice4 N)) hs a β b) hlo
  have hconsth : ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (fun V ↦ κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) =
      κh + ∑ i ∈ S, ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (pairAt (Φ i) (n i) (q i)) := by
    rw [ymExpect4D_add G hs b (cons4 (2 * N) (slice4 N)) (continuous_const (y := κh)) hEh,
      ymExpect4D_const G hs b (cons4 (2 * N) (slice4 N)) κh,
      Aperanton.Peristrophe.ymExpect4D_sum hs b S (fun i ↦ pairAt (Φ i) (n i) (q i)) hcq]
  have hconstf : ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
        (fun V ↦ κf + ∑ i ∈ S,
          (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)) =
      κf + ∑ i ∈ S, (ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p i)) +
        ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p' i))) := by
    rw [ymExpect4D_add G hs b (cons4 (2 * (2 * N)) (slice4 N)) (continuous_const (y := κf)) hEf,
      ymExpect4D_const G hs b (cons4 (2 * (2 * N)) (slice4 N)) κf,
      Aperanton.Peristrophe.ymExpect4D_sum hs b S
        (fun i (V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G) ↦
          pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V)
        fun i hi ↦ (hcp i hi).add (hcp' i hi)]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦
      ymExpect4D_add G hs b (cons4 (2 * (2 * N)) (slice4 N)) (hcp i hi) (hcp' i hi)
  have hfam := box_twoSliceFn_family_mean_shift_of_le G R hb N hr hr40 S Φ hΦ hΦl hΦr C hC n
    hn p p' q
  have hsum : ∑ i ∈ S, (ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
            (pairAt (Φ i) (n i) (p i)) +
          ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
            (pairAt (Φ i) (n i) (p' i)) -
          2 * ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
            (pairAt (Φ i) (n i) (q i))) =
      ∑ i ∈ S, (ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p i)) +
        ymExpect4D G (charPlaq G R) b (cons4 (2 * (2 * N)) (slice4 N))
          (pairAt (Φ i) (n i) (p' i))) -
      2 * ∑ i ∈ S, ymExpect4D G (charPlaq G R) b (cons4 (2 * N) (slice4 N))
        (pairAt (Φ i) (n i) (q i)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have hlow := (abs_le.mp hfam).1
  linarith [hmonoh, hmonof, hconsth, hconstf, hlow, hsum]

/-- **The step of the stapled kernel from a sandwich of the remainders by terms on two slices
    and the curvature of the tilt.** With the data of `tiltSlope_zero_le_of_twoSlice_sandwich`,
    `β ≥ 0`, `b ≥ 0` and a bound `c_hi` of the curvature of the tilt on `[0, 1]`:

    `A(β; 4N) ≤ A(b; 2N) + 2 κ_h - κ_f + 6 (∑ C i) (exp (43 r) - 1) + c_hi / 2`. -/
theorem swapDefect4D_le_of_twoSlice_sandwich_and_curvature {d : ℕ} (R : ContUnitaryRep G d)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (a : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] {r : ℝ} (hr : swapDefect4D G (charPlaq G R) b N ≤ r)
    (hr40 : r ≤ 1 / 40) {ι : Type*} (S : Finset ι)
    (Φ : ι → (Link3D (slice4 N) → G) → (Link3D (slice4 N) → G) → ℝ)
    (hΦ : ∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 N) → G) × (Link3D (slice4 N) → G) ↦ Φ i x.1 x.2))
    (hΦl : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb)
    (hΦr : ∀ i ∈ S, ∀ (g : Site3D (slice4 N) → G) (Va Vb : Link3D (slice4 N) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb)
    (C : ι → ℝ) (hC : ∀ i ∈ S, ∀ Va Vb : Link3D (slice4 N) → G, |Φ i Va Vb| ≤ C i)
    (n : ι → ℕ) (hn : ∀ i ∈ S, n i + 1 ≤ N)
    (p p' : ι → ZMod (2 * (2 * N))) (q : ι → ZMod (2 * N)) {κh κf c_hi : ℝ}
    (hup : ∀ V : Link4D (cons4 (2 * N) (slice4 N)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * N)))
          (Nc := cons4 (2 * N) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V)
    (hlo : ∀ V : Link4D (cons4 (2 * (2 * N)) (slice4 N)) → G,
      κf + ∑ i ∈ S, (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V) ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * N)))
          (Nc := cons4 (2 * (2 * N)) (slice4 N)) (charPlaq G R) a) (charPlaq G R) β b V)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      tiltCurvature G (charPlaq G R) a β b (2 * N) τ ≤ c_hi) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) +
        (2 * κh - κf + 6 * ((∑ i ∈ S, C i) * (Real.exp (43 * r) - 1)) + (1 / 2 : ℝ) * c_hi) := by
  obtain ⟨_, hup', _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature
    (continuous_charPlaq G R) a β b (2 * N)
  have h2 := (hup' hcurv).2 hβ hb
  have h3 := tiltSlope_zero_le_of_twoSlice_sandwich G R hb a β N hr hr40 S Φ hΦ hΦl hΦr C hC n
    hn p p' q hup hlo
  linarith

end Step

/-! ## Part 3. The sandwich as one statement, and the gap along the last cold couplings -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The sandwich of the remainders of the stapled step by terms on two slices, as one
    statement.** At the half side `K`, the sharpness `a`, the hotter coupling `β` and the colder
    coupling `b`: there are finitely many continuous functions `Φ i` of two slices, gauge
    invariant in each, with `|Φ i| ≤ C i`, read on two slices `n i + 1 ≤ K` stops apart at the
    places `q i` of the coarse half box and `p i`, `p' i` of the coarse full box, constants
    `κ_h`, `κ_f` and a number `c_hi` with

    `R_h ≤ κ_h + ∑ Φ i (q i)`,   `κ_f + ∑ (Φ i (p i) + Φ i (p' i)) ≤ R_f`

    at every configuration, `R_h`, `R_f` the remainders of the stapled step on the two coarse
    boxes, the curvature of the tilt at most `c_hi` on `[0, 1]`, and

    `2 κ_h - κ_f + (∑ C i) σ + c_hi / 2 ≤ δ`. -/
def StapledTwoSliceSandwich {d : ℕ} (R : ContUnitaryRep G d) (a β b σ δ : ℝ) (K : ℕ)
    [NeZero K] [NeZero (2 * K)] [NeZero (2 * (2 * K))] : Prop :=
  ∃ (ι : Type) (S : Finset ι)
    (Φ : ι → (Link3D (slice4 K) → G) → (Link3D (slice4 K) → G) → ℝ) (C : ι → ℝ)
    (n : ι → ℕ) (p p' : ι → ZMod (2 * (2 * K))) (q : ι → ZMod (2 * K)) (κh κf c_hi : ℝ),
    (∀ i ∈ S, Continuous
      (fun x : (Link3D (slice4 K) → G) × (Link3D (slice4 K) → G) ↦ Φ i x.1 x.2)) ∧
    (∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (Va Vb : Link3D (slice4 K) → G),
      Φ i (gauge3D g Va) Vb = Φ i Va Vb) ∧
    (∀ i ∈ S, ∀ (g : Site3D (slice4 K) → G) (Va Vb : Link3D (slice4 K) → G),
      Φ i Va (gauge3D g Vb) = Φ i Va Vb) ∧
    (∀ i ∈ S, ∀ Va Vb : Link3D (slice4 K) → G, |Φ i Va Vb| ≤ C i) ∧
    (∀ i ∈ S, n i + 1 ≤ K) ∧
    (∀ V : Link4D (cons4 (2 * K) (slice4 K)) → G,
      polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * (2 * K)))
          (Nc := cons4 (2 * K) (slice4 K)) (charPlaq G R) a) (charPlaq G R) β b V ≤
        κh + ∑ i ∈ S, pairAt (Φ i) (n i) (q i) V) ∧
    (∀ V : Link4D (cons4 (2 * (2 * K)) (slice4 K)) → G,
      κf + ∑ i ∈ S, (pairAt (Φ i) (n i) (p i) V + pairAt (Φ i) (n i) (p' i) V) ≤
        polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * (2 * K)))
          (Nc := cons4 (2 * (2 * K)) (slice4 K)) (charPlaq G R) a) (charPlaq G R) β b V) ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G (charPlaq G R) a β b (2 * K) τ ≤ c_hi) ∧
    2 * κh - κf + (∑ i ∈ S, C i) * σ + (1 / 2 : ℝ) * c_hi ≤ δ

/-- **The sandwich gives the comparison of the doubled side.** Where the box of the side `K` at
    the colder coupling `b` reads at most `r ≤ 1/40` and `6 (exp (43 r) - 1) ≤ σ`, the sandwich
    with the factor `σ` and the budget `δ` gives `A(β; 4K) ≤ A(b; 2K) + δ`. -/
theorem swapDefect4D_le_of_stapledTwoSliceSandwich {d : ℕ} (R : ContUnitaryRep G d)
    {a β b σ δ r : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) b K ≤ r) (hr40 : r ≤ 1 / 40)
    (hσ : 6 * (Real.exp (43 * r) - 1) ≤ σ) (h : StapledTwoSliceSandwich R a β b σ δ K) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) b (2 * K) + δ := by
  obtain ⟨ι, S, Φ, C, n, p, p', q, κh, κf, c_hi, hΦ, hΦl, hΦr, hC, hn, hup, hlo, hcurv,
    hbud⟩ := h
  have hw := swapDefect4D_le_of_twoSlice_sandwich_and_curvature G R hb hβ a K hr hr40 S Φ hΦ
    hΦl hΦr C hC n hn p p' q hup hlo hcurv
  have hc0 : 0 ≤ ∑ i ∈ S, C i := Finset.sum_nonneg fun i hi ↦
    (abs_nonneg _).trans (hC i hi (fun _ ↦ 1) (fun _ ↦ 1))
  have hfirst := mul_le_mul_of_nonneg_left hσ hc0
  linarith

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the sandwich of the remainders of the stapled step by terms on two slices
    and the curvature of the tilt, asked where the colder boxes are deep cold.** Let `(G, L)` be
    a compact connected simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing, `Δ > 0` a
    shift and `J` any function of the side. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there is a colder coupling
    `β_c` of `[0, β_f - Δ]` such that, where the boxes of the sides `K = 2 ^ J N · N` and `2K` at
    `β_c` read at most `deepBar (J N)` and `deepBar (J N + 1)`, some sharpness has the sandwich
    at the half side `K` with the factor `516 deepBar (J N)` and the budget
    `1 / 45 - deepBar (J N + 1)`, that is

    `2 κ_h - κ_f + 516 (∑ C i) deepBar (J N) + c_hi / 2 + deepBar (J N + 1) ≤ 1 / 45`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_stapledTwoSliceSandwich_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 ^ J N * N) ≤ deepBar (J N) →
          swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ a : ℝ, StapledTwoSliceSandwich L.carrier.rep a β_f β_c (516 * deepBar (J N))
            (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
    refine simple_unboundedCold_of_two_deep_step_below L J hΔ ?_
    intro β_f N hN hβ
    have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
    have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
    have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
    have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
      ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
    obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, fun hcoldK hcold ↦ ?_⟩
    obtain ⟨a, hT⟩ := hS hcoldK hcold
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    rw [hplaq] at hcoldK hcold ⊢
    have hy' : 0 ≤ β_f := by
      have h0 := (simple_dobrushin_cold_window G L).1
      linarith
    have hbar := deepBar_le (J N)
    have hpos := deepBar_pos (J N)
    have hx := exp_fortythree_mul_sub_one_le hpos.le (by linarith)
    have hσ : 6 * (Real.exp (43 * deepBar (J N)) - 1) ≤ 516 * deepBar (J N) := by linarith
    have hw := swapDefect4D_le_of_stapledTwoSliceSandwich L.carrier.rep h1 hy' (2 ^ J N * N)
      hcoldK (by linarith) hσ hT
    linarith
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Simple

end

end Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D
