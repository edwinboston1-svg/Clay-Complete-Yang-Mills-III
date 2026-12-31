/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClayCompleteJaffeWittenTarget4D

/-!
# Spatial transfer and wedge boosts

For every instance of the complete continuum target, the transfer through any fixed positive
Euclidean time fails invariance under the boosts in the 01 plane. This also holds after any
nonzero scalar normalization. Consequently the transfer cannot equal a boost-invariant operator
on the same Hilbert space with the same geometric action.

The proof uses the target's forward tube. Holomorphy and weak continuity give injectivity at
positive times. Adding the two oppositely boosted time vectors then tests invariance against
strict decay on the nonzero excitation in the target.
A rank-one test also separates a putative normalized transfer density from the vacuum on the
full algebra of bounded operators.

This is an obstruction to a literal operator identification. It does not compare states after
restriction to a wedge algebra, establish the Bisognano–Wichmann theorem, construct a continuum
model, or assert that a trace normalization exists.
-/

namespace Aperanton.SpatialTransferAndWedgeBoosts4D

open Filter Topology Set
open scoped InnerProductSpace
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.ClaySpecFieldAlgebra4D (timeVec timeVec_zero timeVec_add)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

private lemma time_closed {t : ℝ} (ht : 0 ≤ t) : timeVec t ∈ ClosedForwardCone4D := by
  exact ⟨by simpa [timeVec] using ht, by simpa [minkowskiSq4, timeVec] using sq_nonneg t⟩

private lemma time_open {t : ℝ} (ht : 0 < t) : timeVec t ∈ ForwardCone4D := by
  exact ⟨by simpa [timeVec] using ht, by simpa [minkowskiSq4, timeVec] using sq_pos_of_pos ht⟩

private lemma continuous_time : Continuous timeVec := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simpa only [timeVec, ite_eq_left hi] using (continuous_id' : Continuous (fun s : ℝ ↦ s))
  · simpa only [timeVec, ite_eq_right hi] using
      (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))

variable (Q : ClayCompleteYangMills4D G L)

private lemma time_holo (ψ : Q.H) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ⟪ψ, Q.U_tube (timeVec z.re) (timeVec z.im) ψ⟫_ℂ)
      {z : ℂ | 0 < z.im} := by
  intro z hz
  let p : ℂ → Fin 4 → ℂ := fun w ↦ Function.update 0 0 w
  have him (w : ℂ) : imVec4 (p w) = timeVec w.im := by
    funext i
    by_cases hi : i = 0 <;> simp [p, imVec4, timeVec, hi]
  have hre (w : ℂ) : (fun i ↦ (p w i).re) = timeVec w.re := by
    funext i
    by_cases hi : i = 0 <;> simp [p, timeVec, hi]
  have h := Q.cp10_tube_holo.hCoreTube_holo ψ ψ (p z) 0 (by rw [him]; exact time_open hz)
  have hup (w : ℂ) : Function.update (p z) 0 w = p w := Function.update_idem _ _ _
  have hval : p z 0 = z := by simp [p]
  simp only [hup, hre, him, hval] at h
  exact h.differentiableWithinAt

/-- A state killed by one finite transfer vanishes. Its diagonal matrix element vanishes
on an open half-plane by the semigroup law, then on the whole upper half-plane by analytic
continuation, and finally at the origin by weak continuity. -/
theorem timeTransfer_injective {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (Q.U_tube 0 (timeVec t)) := by
  suffices ker : ∀ ψ : Q.H, Q.U_tube 0 (timeVec t) ψ = 0 → ψ = 0 by
    intro u v huv
    exact sub_eq_zero.mp (ker (u - v) (by rw [map_sub, huv, sub_self]))
  intro ψ hψ
  let F : ℂ → ℂ := fun z ↦ ⟪ψ, Q.U_tube (timeVec z.re) (timeVec z.im) ψ⟫_ℂ
  have hzero : EqOn F (fun _ ↦ 0) {z : ℂ | t < z.im} := by
    intro z hz
    have h := Q.hTube_semigroup (timeVec z.re) (timeVec (z.im - t)) 0 (timeVec t)
      (time_closed (sub_nonneg.mpr (le_of_lt hz))) (time_closed ht)
    rw [add_zero, ← timeVec_add, sub_add_cancel] at h
    simp [F, h, hψ]
  have hop : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hpre := (convex_halfSpace_im_gt 0).isPreconnected
  let w : ℂ := ⟨0, t + 1⟩
  have hw : t < w.im := by change t < t + 1; linarith
  have hall : EqOn F (fun _ ↦ 0) {z : ℂ | 0 < z.im} :=
    ((time_holo Q ψ).analyticOnNhd hop).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hpre (show w ∈ {z : ℂ | 0 < z.im} from ht.trans_lt hw)
      (hzero.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw))
  let f : ℝ → ℂ := fun s ↦ ⟪ψ, Q.U_tube 0 (timeVec s) ψ⟫_ℂ
  have hf : EqOn f (fun _ ↦ 0) (Ioi 0) := by
    intro s hs
    have h := hall (show (⟨0, s⟩ : ℂ) ∈ {z : ℂ | 0 < z.im} from hs)
    simpa [F, f, timeVec_zero] using h
  have hc : ContinuousOn f (Ici 0) :=
    (Q.cp10_tube_holo.hCoreTube_cont ψ ψ).comp (f := fun s ↦ ((0 : Spacetime4), timeVec s))
      (continuous_const.prodMk continuous_time).continuousOn
      (fun _ hs ↦ ⟨trivial, time_closed hs⟩)
  have h := hf.of_subset_closure hc continuousOn_const Ioi_subset_Ici_self
    (closure_Ioi (0 : ℝ)).ge (self_mem_Ici : (0 : ℝ) ∈ Ici 0)
  have hunit : Q.U_tube 0 0 = ContinuousLinearMap.id ℂ Q.H := (Q.hTube_real 0).trans Q.hU_one
  have hs : ⟪ψ, ψ⟫_ℂ = 0 := by simpa [f, timeVec_zero, hunit] using h
  exact inner_self_eq_zero.mp hs

/-- For the probe |ψ⟩⟨φ| the density pairing is ⟨φ, ρψ⟩. A single such global probe
distinguishes every nonzero scalar multiple of the transfer at this time from the vacuum.
There is no assertion that this probe belongs to a wedge algebra. -/
theorem transfer_separated_from_vacuum {t : ℝ} (ht : 0 ≤ t) :
    ∃ ψ φ : Q.H, ∀ c : ℂ, c ≠ 0 →
      ⟪φ, (c • Q.U_tube 0 (timeVec t)) ψ⟫_ℂ ≠
        ⟪Q.Ω, InnerProductSpace.rankOne ℂ ψ φ Q.Ω⟫_ℂ := by
  obtain ⟨ψ, hperp, hne⟩ := Q.hExcited_nonempty
  let φ := Q.U_tube 0 (timeVec t) ψ
  have hφ : φ ≠ 0 := by
    intro h
    apply hne
    apply timeTransfer_injective Q ht
    rw [map_zero]
    exact h
  refine ⟨ψ, φ, fun c hc ↦ ?_⟩
  have hvac : ⟪Q.Ω, InnerProductSpace.rankOne ℂ ψ φ Q.Ω⟫_ℂ = 0 := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, hperp, mul_zero]
  rw [hvac]
  change ⟪φ, c • φ⟫_ℂ ≠ 0
  rw [inner_smul_right]
  exact mul_ne_zero hc (fun h ↦ hφ (inner_self_eq_zero.mp h))

private lemma boost_sum (χ t : ℝ) :
    Matrix.mulVec (boost01 χ).mat (timeVec t) +
      Matrix.mulVec ((boost01 χ)⁻¹).mat (timeVec t) =
        timeVec ((t + t) * Real.cosh χ) := by
  change Matrix.mulVec (boost01Mat χ) (timeVec t) +
    Matrix.mulVec (boost01Mat (-χ)) (timeVec t) = _
  funext i
  fin_cases i <;> simp [dotProduct, boost01Mat, timeVec]
  ring

/-- No nonidentity boost in the 01 plane fixes the transfer at any positive time. -/
theorem timeTransfer_ne_boostInvariant {t χ : ℝ} (ht : 0 < t) (hχ : χ ≠ 0) :
    (Q.U_poincare ⟨0, boost01 χ⟩).comp
      ((Q.U_tube 0 (timeVec t)).comp (Q.U_poincare ⟨0, (boost01 χ)⁻¹⟩)) ≠
        Q.U_tube 0 (timeVec t) := by
  intro heq
  let Λ := boost01 χ
  have hy := time_closed ht.le
  have hp := mem_closedForwardCone4D_mulVec Λ hy
  have hm := mem_closedForwardCone4D_mulVec Λ⁻¹ hy
  have ep : Q.U_tube 0 (Matrix.mulVec Λ.mat (timeVec t)) = Q.U_tube 0 (timeVec t) := by
    rw [Q.hTube_lorentz _ _ _ hy, Matrix.mulVec_zero] at heq
    exact heq
  have em : Q.U_tube 0 (Matrix.mulVec (Λ⁻¹).mat (timeVec t)) = Q.U_tube 0 (timeVec t) := by
    have h := Q.hTube_lorentz Λ⁻¹ 0 _ hp
    have hcancel : Matrix.mulVec (Λ⁻¹).mat (Matrix.mulVec Λ.mat (timeVec t)) = timeVec t := by
      change Matrix.mulVec Λ.invMat _ = _
      rw [Matrix.mulVec_mulVec, Λ.hinv_mul, Matrix.one_mulVec]
    rw [ep, Matrix.mulVec_zero, hcancel, Q.hTube_lorentz _ _ _ hy, Matrix.mulVec_zero] at h
    exact h
  have hb := Q.hTube_semigroup 0 _ 0 _ hp hm
  rw [add_zero, ep, em, boost_sum] at hb
  have ha := Q.hTube_semigroup 0 _ 0 _ hy hy
  rw [add_zero, ← timeVec_add] at ha
  let d := (t + t) * (Real.cosh χ - 1)
  have hd : 0 < d := mul_pos (add_pos ht ht) (sub_pos.mpr (Real.one_lt_cosh.mpr hχ))
  have ht₂ : 0 ≤ t + t := (add_pos ht ht).le
  have hsum : t + t + d = (t + t) * Real.cosh χ := by unfold d; ring
  have hc := Q.hTube_semigroup 0 _ 0 _ (time_closed ht₂) (time_closed hd.le)
  rw [add_zero, ← timeVec_add, hsum, hb, ← ha] at hc
  obtain ⟨ψ, hperp, hne⟩ := Q.hExcited_nonempty
  have hfix : Q.U_tube 0 (timeVec d) ψ = ψ :=
    timeTransfer_injective Q ht₂ (congrArg (fun A : Q.H →L[ℂ] Q.H ↦ A ψ) hc.symm)
  have hgap := Q.hTube_massGap ψ 0 _ hperp (time_closed hd.le)
  have hτ : properTime4D (timeVec d) = d := by
    simp [properTime4D, minkowskiSq4, timeVec, Real.sqrt_sq hd.le]
  rw [hfix, hτ] at hgap
  have hlt : Real.exp (-Q.Δ * d) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Q.hΔ_pos) hd)
  exact (not_lt_of_ge hgap) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hlt)

/-- A boost-invariant operator on the continuum Hilbert space cannot be a nonzero scalar
multiple of spatial transfer, even at a single chosen time. -/
theorem boostInvariant_ne_normalized_transfer {t χ : ℝ} (ht : 0 < t) (hχ : χ ≠ 0)
    {ρ : Q.H →L[ℂ] Q.H}
    (hρ : (Q.U_poincare ⟨0, boost01 χ⟩).comp
      (ρ.comp (Q.U_poincare ⟨0, (boost01 χ)⁻¹⟩)) = ρ)
    {c : ℂ} (hc : c ≠ 0) : ρ ≠ c • Q.U_tube 0 (timeVec t) := by
  intro eq
  rw [eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at hρ
  exact timeTransfer_ne_boostInvariant Q ht hχ (smul_right_injective _ hc hρ)

end Aperanton.SpatialTransferAndWedgeBoosts4D
