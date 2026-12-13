/-
  DefectSlopeLocalShift4D: the slope of the swap defect in its local form, and the contract
  UR6b on one plaquette per plane (the slope page's section 111; seat iii-5e, 2026-11-20).

  * LS1 `ymExpect4D_plaqSum_eq_card_mul` (every compact group, every box, every site `x₀`):
    `E[plaqSum s] = (number of sites) * Σ_pq E[s (U_(x₀, pq))]`, the sum over the six planes.
  * LS2 `defectSlope_eq_localShift`: `defectSlope s β L = 16 L⁴ * localShift s β L`, with
    `localShift` the sum over the planes of the difference of the mean plaquette at the site
    zero between the half box `(L, 2L, 2L, 2L)` and the full box `(2L)⁴`.
  * LS3 `unboundedCold_of_local_shift`: the contract UR6b
    (`RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes`) with its hypothesis in the
    local form.
  * LS4 `su2_meanAction_eq_force`, `su2_defectSlope_eq_force`: for SU(2) on a box with every
    side at least two, `E[plaqSum] = (β / 4) * Σ_e E[linkForce e ^ 2]`, and the slope in that
    form.

  WHAT IT IS.  A re-typing of the hypothesis of a contract of the kernel.  No slope is bounded
  here.  LS1 to LS3 hold for every compact group, the circle among them.  `(UNB)` is not proved.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.RungOrbitUnboundedCold4D
import Aperanton.LinkForceSchwingerDyson4D

set_option linter.style.header false
set_option linter.style.setOption false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.LinkForceSchwingerDyson4D

namespace Aperanton.DefectSlopeLocalShift4D

noncomputable section

/-! ## 1. The numbers of sites of the two boxes -/

/-- The half box `(L, 2L, 2L, 2L)` has `8 L⁴` sites. -/
theorem card_site4D_half (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
  have h : (∏ μ : Fin 4, boxHalf4D L μ) = L * (2 * L) * (2 * L) * (2 * L) := by
    rw [Fin.prod_univ_four]
    rfl
  rw [card_site4D, h]
  ring

/-- The full box `(2L)⁴` has `16 L⁴` sites. -/
theorem card_site4D_full (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxFull4D L)) = 16 * L ^ 4 := by
  have h : (∏ μ : Fin 4, boxFull4D L μ) = 2 * L * (2 * L) * (2 * L) * (2 * L) := by
    rw [Fin.prod_univ_four]
    rfl
  rw [card_site4D, h]
  ring

/-! ## 2. LS1 and LS2: the mean action and the slope through one plaquette per plane -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **LS1, THE MEAN ACTION THROUGH ONE PLAQUETTE PER PLANE.**  On every box and at every site
`x₀`, the mean action is the number of sites times the sum over the six planes of the mean of
the plaquette of the plane at `x₀`. -/
theorem ymExpect4D_plaqSum_eq_card_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (x₀ : Site4D N) :
    ymExpect4D G s β N (plaqSum s) =
      (Fintype.card (Site4D N) : ℝ) * ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (x₀, pq))) := by
  have hpt : (plaqSum s : (Link4D N → G) → ℝ) =
      fun U ↦ ∑ x : Site4D N, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        s (plaquetteHolonomy4D U (x, pq)) := by
    funext U
    unfold plaqSum
    exact Fintype.sum_prod_type _
  have hsum : ymExpect4D G s β N (fun U ↦ ∑ x : Site4D N,
      ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s (plaquetteHolonomy4D U (x, pq))) =
      ∑ x : Site4D N, ymExpect4D G s β N (fun U ↦
        ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s (plaquetteHolonomy4D U (x, pq))) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun (x : Site4D N) (U : Link4D N → G) ↦
        ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, s (plaquetteHolonomy4D U (x, pq)))
      (fun x _ ↦ continuous_finsetSum _ fun pq _ ↦
        hs.comp (continuous_plaquetteHolonomy4D G (x, pq)))
  have hx : ∀ x : Site4D N,
      ymExpect4D G s β N (fun U ↦ ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        s (plaquetteHolonomy4D U (x, pq))) =
      ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (x₀, pq))) := by
    intro x
    have hpl : ymExpect4D G s β N (fun U ↦ ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        s (plaquetteHolonomy4D U (x, pq))) =
        ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U (x, pq))) :=
      Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun (pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) (U : Link4D N → G) ↦
          s (plaquetteHolonomy4D U (x, pq)))
        (fun pq _ ↦ hs.comp (continuous_plaquetteHolonomy4D G (x, pq)))
    rw [hpl]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    obtain ⟨⟨a, b⟩, hab⟩ := pq
    exact ymExpect4D_plaqVal_site_indep s β (fun r ↦ r) a b hab x x₀
  rw [hpt, hsum, Finset.sum_congr rfl (fun x _ ↦ hx x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

end General

section Shift

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The local shift of the side `L`: the sum over the six planes of the difference of the mean
plaquette at the site zero between the half box `(L, 2L, 2L, 2L)` and the full box `(2L)⁴`
(`0` at the side `0`). -/
def localShift (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      (ymExpect4D G s β (boxHalf4D L)
          (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D L)), pq))) -
        ymExpect4D G s β (boxFull4D L)
          (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D L)), pq))))
  else 0

lemma localShift_of_pos (s : G → ℝ) (β : ℝ) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    localShift s β L = ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      (ymExpect4D G s β (boxHalf4D L)
          (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxHalf4D L)), pq))) -
        ymExpect4D G s β (boxFull4D L)
          (fun U ↦ s (plaquetteHolonomy4D U ((0 : Site4D (boxFull4D L)), pq)))) := by
  unfold localShift
  simp [hL]

end Shift

section GeneralSlope

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **LS2, THE SLOPE IS A FINITE-SIZE SHIFT.**  At every side `L`, the slope of the swap defect
is `16 L⁴` times the local shift. -/
theorem defectSlope_eq_localShift {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : ℕ) :
    defectSlope s β L = 16 * (L : ℝ) ^ 4 * localShift s β L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    unfold defectSlope
    rw [meanActionHalf_side_zero, meanActionFull_side_zero]
    simp
  · have : NeZero L := ⟨hL.ne'⟩
    have hH := ymExpect4D_plaqSum_eq_card_mul hs β (0 : Site4D (boxHalf4D L))
    have hF := ymExpect4D_plaqSum_eq_card_mul hs β (0 : Site4D (boxFull4D L))
    rw [card_site4D_half] at hH
    rw [card_site4D_full] at hF
    unfold defectSlope
    rw [meanActionHalf_of_pos s β hL, meanActionFull_of_pos s β hL, localShift_of_pos s β hL,
      hH, hF, Finset.sum_sub_distrib]
    push_cast
    ring

end GeneralSlope

/-! ## 3. LS3: the contract UR6b in local form -/

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L₀ : IsCompactConnectedSimpleLieGroup G)

/-- **LS3, THE CONTRACT UR6b IN LOCAL FORM.**  If on the sublevel of every doubling of a base
side (at or above its last cold coupling, with the defect at most `1/75`) the number
`16 (2^k M)⁴` times the local shift is at most `c (k + 1)`, then there are cold boxes at
couplings as large as asked.  The slope is not bounded here: this is the hypothesis of
`RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes` on one plaquette per plane. -/
theorem unboundedCold_of_local_shift {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hloc : ∀ (k : ℕ) (β : ℝ), lastColdOf G L₀ (2 ^ k * M) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      16 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 * localShift L₀.carrier.wilsonPlaq β (2 ^ k * M) ≤
        c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes G L₀ hM hc
    fun k β hβ hdef ↦ by
      rw [defectSlope_eq_localShift L₀.carrier.continuous_wilsonPlaq β (2 ^ k * M)]
      exact hloc k β hβ hdef

end Simple

/-! ## 4. LS4: the virial form for SU(2) -/

/-- **LS4, THE VIRIAL FORM.**  For SU(2) with its plaquette function, on every box with every
side at least two and at every real `β`: the mean action is `β / 4` times the sum over the
links of the mean square of the force. -/
theorem su2_meanAction_eq_force {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN : ∀ μ : Fin 4, 2 ≤ N μ) (β : ℝ) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (plaqSum (charPlaq SU2Group su2FundRep)) =
      β / 4 * ∑ e : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ linkForce e U ^ 2) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have hsum : ∑ e : Link4D N, β * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ linkForce e U ^ 2) =
      ∑ e : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e) :=
    Finset.sum_congr rfl fun e _ ↦ su2_force_identity hN e β
  have hE : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ ∑ e : Link4D N, stapleSum e U) =
      ∑ e : Link4D N, ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (stapleSum e) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
      (fun (e : Link4D N) (U : Link4D N → SU2Group) ↦ stapleSum e U)
      (fun e _ ↦ continuous_stapleSum e)
  have hpt : (fun U : Link4D N → SU2Group ↦ ∑ e : Link4D N, stapleSum e U) =
      fun U ↦ 4 * plaqSum (charPlaq SU2Group su2FundRep) U := by
    funext U
    unfold stapleSum plaqSum
    exact sum_staple_eq_four_mul hN
      (fun p ↦ charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p))
  have h4 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
      (fun U ↦ 4 * plaqSum (charPlaq SU2Group su2FundRep) U) =
      4 * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (plaqSum (charPlaq SU2Group su2FundRep)) :=
    ymExpect4D_const_mul SU2Group (charPlaq SU2Group su2FundRep) β N 4
      (plaqSum (charPlaq SU2Group su2FundRep))
  rw [hpt, h4] at hE
  rw [← Finset.mul_sum] at hsum
  linarith

/-- **LS4, the slope.**  For SU(2) at a side `L ≥ 2`: the slope of the swap defect is `β / 4`
times twice the sum over the links of the half box of the mean square of the force minus the
same sum on the full box. -/
theorem su2_defectSlope_eq_force {L : ℕ} [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    defectSlope (charPlaq SU2Group su2FundRep) β L =
      β / 4 * (2 * ∑ e : Link4D (boxHalf4D L),
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L)
            (fun U ↦ linkForce e U ^ 2) -
        ∑ e : Link4D (boxFull4D L),
          ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D L)
            (fun U ↦ linkForce e U ^ 2)) := by
  have hL0 : 0 < L := by omega
  have hh : ∀ μ : Fin 4, 2 ≤ boxHalf4D L μ := by
    intro μ
    fin_cases μ <;> simp [boxHalf4D] <;> omega
  have hf : ∀ μ : Fin 4, 2 ≤ boxFull4D L μ := by
    intro μ
    fin_cases μ <;> simp [boxFull4D] <;> omega
  have hH := su2_meanAction_eq_force hh β
  have hF := su2_meanAction_eq_force hf β
  unfold defectSlope
  rw [meanActionHalf_of_pos (charPlaq SU2Group su2FundRep) β hL0,
    meanActionFull_of_pos (charPlaq SU2Group su2FundRep) β hL0, hH, hF]
  ring

end

end Aperanton.DefectSlopeLocalShift4D

#print axioms Aperanton.DefectSlopeLocalShift4D.ymExpect4D_plaqSum_eq_card_mul
#print axioms Aperanton.DefectSlopeLocalShift4D.defectSlope_eq_localShift
#print axioms Aperanton.DefectSlopeLocalShift4D.unboundedCold_of_local_shift
#print axioms Aperanton.DefectSlopeLocalShift4D.su2_meanAction_eq_force
#print axioms Aperanton.DefectSlopeLocalShift4D.su2_defectSlope_eq_force
