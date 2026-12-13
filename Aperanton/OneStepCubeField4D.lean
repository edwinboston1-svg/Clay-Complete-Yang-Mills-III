/-
  Aperanton/OneStepCubeField4D.lean -- THE SMEARED 24-FACE CUBE FIELD IS A COMBINATION OF THE
  PLAQUETTE FUNCTIONS: ITS COEFFICIENTS, ITS WINDOW, ITS POSITIVE COEFFICIENT AT THE LATTICE
  TIME `2`.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 8 (staked before this module, commit a67280a98a); prediction S8.  The field is lane
  ΕΥΚΥΚΛΙΑ's `ContinuumO4Restoration4D.plaqCubeCellField`.

  `cubeKappa c s₁`: the coefficient of the plaquette `(y, pq)` is `(∑ c(y - ε)) / (24 s₁)`, the
     sum over the faces of the cube in the plane `pq`, that is over the four shifts `ε` of the two
     directions transverse to `pq`.
  `smeared_plaqCube_eq_Fobs`: `∑_σ c(σ) plaqCubeCellField s σ U = Fobs s 0 (cubeKappa c (s 1)) U`.
  `cubeKappa_win`: if `c` vanishes off the lattice times `2 … n - 3`, the coefficients vanish
     off the window.
  `cubeKappa_ne_zero`: for `c ≥ 0`, the coefficient of a plaquette of space at a site where `c`
     is positive is not `0`.

  What is NOT in this module.  The reflected form and the schedule for the cube field.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepScheduleFit4D
import Aperanton.ContinuumO4Restoration4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D

noncomputable section

section CubeField

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The site moved back by a binary shift. -/
def cubeUnshiftSite (y : Site4D N) (ε : Fin 4 → Bool) : Site4D N :=
  fun ν ↦ y ν - if ε ν then 1 else 0

omit [∀ μ, NeZero (N μ)] in
lemma cubeShift_cubeUnshift (y : Site4D N) (ε : Fin 4 → Bool) :
    cubeShiftSite (cubeUnshiftSite y ε) ε = y := by
  funext ν
  show y ν - (if ε ν then 1 else 0) + (if ε ν then 1 else 0) = y ν
  rw [sub_add_cancel]

omit [∀ μ, NeZero (N μ)] in
lemma cubeUnshift_cubeShift (σ : Site4D N) (ε : Fin 4 → Bool) :
    cubeUnshiftSite (cubeShiftSite σ ε) ε = σ := by
  funext ν
  show σ ν + (if ε ν then 1 else 0) - (if ε ν then 1 else 0) = σ ν
  rw [add_sub_cancel_right]

/-- The coefficient of a plaquette in the smeared cube field. -/
def cubeKappa (c : Site4D N → ℝ) (s₁ : ℝ) (Q : Plaquette4D N) : ℝ :=
  (∑ f : CubeFace4D, if f.1.2 = Q.2 then c (cubeUnshiftSite Q.1 f.1.1) else 0) / (24 * s₁)

variable {G : Type*} [Group G]

/-- **THE SMEARED CUBE FIELD IS A COMBINATION OF THE PLAQUETTE FUNCTIONS.** -/
theorem smeared_plaqCube_eq_Fobs (s : G → ℝ) (c : Site4D N → ℝ) (U : Link4D N → G) :
    ∑ σ : Site4D N, c σ * plaqCubeCellField s σ U = Fobs s 0 (cubeKappa c (s 1)) U := by
  have L1 : ∑ σ : Site4D N, c σ * plaqCubeCellField s σ U =
      (∑ f : CubeFace4D, ∑ σ : Site4D N,
        c σ * s (plaquetteHolonomy4D U (cubeShiftSite σ f.1.1, f.1.2))) / (24 * s 1) := by
    have hswap : ∑ f : CubeFace4D, ∑ σ : Site4D N,
          c σ * s (plaquetteHolonomy4D U (cubeShiftSite σ f.1.1, f.1.2)) =
        ∑ σ : Site4D N, ∑ f : CubeFace4D,
          c σ * s (plaquetteHolonomy4D U (cubeShiftSite σ f.1.1, f.1.2)) := Finset.sum_comm
    rw [hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    unfold plaqCubeCellField
    rw [← Finset.mul_sum, mul_div_assoc]
  have hface : ∀ f : CubeFace4D, ∑ y : Site4D N,
      c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) =
      ∑ σ : Site4D N, c σ * s (plaquetteHolonomy4D U (cubeShiftSite σ f.1.1, f.1.2)) := by
    intro f
    rw [← Equiv.sum_comp (⟨fun σ ↦ cubeShiftSite σ f.1.1, fun y ↦ cubeUnshiftSite y f.1.1,
      fun σ ↦ cubeUnshift_cubeShift σ f.1.1, fun y ↦ cubeShift_cubeUnshift y f.1.1⟩ :
      Site4D N ≃ Site4D N)
      (fun y ↦ c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    show c (cubeUnshiftSite (cubeShiftSite σ f.1.1) f.1.1) *
        s (plaquetteHolonomy4D U (cubeShiftSite σ f.1.1, f.1.2)) =
      c σ * s (plaquetteHolonomy4D U (cubeShiftSite σ f.1.1, f.1.2))
    rw [cubeUnshift_cubeShift]
  have L2 : Fobs s 0 (cubeKappa c (s 1)) U =
      (∑ f : CubeFace4D, ∑ y : Site4D N,
        c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2))) / (24 * s 1) := by
    unfold Fobs
    rw [zero_add, Fintype.sum_prod_type]
    have hterm : ∀ (y : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }),
        cubeKappa c (s 1) (y, pq) * s (plaquetteHolonomy4D U (y, pq)) =
        (∑ f : CubeFace4D, (if f.1.2 = pq then
          c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) else 0)) /
          (24 * s 1) := by
      intro y pq
      unfold cubeKappa
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : f.1.2 = pq
      · simp only [hf, ↓reduceIte]
      · simp only [hf, ↓reduceIte, zero_mul]
    have hsum : ∑ y : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        cubeKappa c (s 1) (y, pq) * s (plaquetteHolonomy4D U (y, pq)) =
        (∑ y : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ f : CubeFace4D,
          (if f.1.2 = pq then
            c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) else 0)) /
          (24 * s 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun pq _ ↦ hterm y pq
    rw [hsum]
    congr 1
    calc ∑ y : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ f : CubeFace4D,
          (if f.1.2 = pq then
            c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) else 0)
        = ∑ y : Site4D N, ∑ f : CubeFace4D, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (if f.1.2 = pq then
            c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) else 0) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
      _ = ∑ f : CubeFace4D, ∑ y : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (if f.1.2 = pq then
            c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) else 0) :=
          Finset.sum_comm
      _ = ∑ f : CubeFace4D, ∑ y : Site4D N,
          c (cubeUnshiftSite y f.1.1) * s (plaquetteHolonomy4D U (y, f.1.2)) := by
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, ↓reduceIte]
  rw [L1, L2]
  congr 1
  exact Finset.sum_congr rfl fun f _ ↦ (hface f).symm

/-- **THE WINDOW.** -/
theorem cubeKappa_win {n : ℕ} (hN0 : N 0 = 2 * n) {c : Site4D N → ℝ} (s₁ : ℝ)
    (hc : ∀ σ : Site4D N, c σ ≠ 0 → 2 ≤ (σ 0).val ∧ (σ 0).val + 3 ≤ n) (Q : Plaquette4D N)
    (hQ : cubeKappa c s₁ Q ≠ 0) : Win n Q := by
  have hsum : (∑ f : CubeFace4D, if f.1.2 = Q.2 then c (cubeUnshiftSite Q.1 f.1.1) else 0) ≠ 0 := by
    intro h0
    apply hQ
    unfold cubeKappa
    rw [h0, zero_div]
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  by_cases hpq : f.1.2 = Q.2
  · simp only [hpq, ↓reduceIte] at hf
    have hb := hc _ hf
    have htime : cubeUnshiftSite Q.1 f.1.1 0 = Q.1 0 - if f.1.1 0 then 1 else 0 := rfl
    rw [htime] at hb
    unfold Win
    by_cases htl : Q.2.1.1 = 0
    · have hε : f.1.1 0 = false := by
        have h1 := f.2.1
        rw [hpq, htl] at h1
        exact h1
      rw [hε] at hb
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hb
      simp only [htl, ↓reduceIte]
      exact hb
    · simp only [htl, ↓reduceIte]
      by_cases hε : f.1.1 0 = true
      · rw [hε] at hb
        simp only [↓reduceIte] at hb
        have e : Q.1 0 - 1 + 1 = Q.1 0 := sub_add_cancel _ _
        have hv := val_add_one_of_lt (a := Q.1 0 - 1) (by omega) (by omega)
        rw [e] at hv
        omega
      · have hε' : f.1.1 0 = false := by simpa using hε
        rw [hε'] at hb
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hb
        omega
  · simp only [hpq, ↓reduceIte] at hf
    exact absurd rfl hf

/-- **THE COEFFICIENT OF A PLAQUETTE OF A SITE WHERE `c` IS POSITIVE**, for `c ≥ 0`. -/
theorem cubeKappa_ne_zero {c : Site4D N → ℝ} {s₁ : ℝ} (hs₁ : s₁ ≠ 0)
    (hnn : ∀ σ : Site4D N, 0 ≤ c σ) {σ : Site4D N} (hcσ : 0 < c σ)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    cubeKappa c s₁ ((σ, pq) : Plaquette4D N) ≠ 0 := by
  have hterm : ∀ f : CubeFace4D,
      0 ≤ (if f.1.2 = pq then c (cubeUnshiftSite σ f.1.1) else 0) := by
    intro f
    by_cases hf : f.1.2 = pq
    · simp only [hf, ↓reduceIte]
      exact hnn _
    · simp only [hf, ↓reduceIte]
      exact le_rfl
  have hzero : cubeUnshiftSite σ (fun _ : Fin 4 ↦ false) = σ := by
    funext ν
    show σ ν - (if (false : Bool) = true then 1 else 0) = σ ν
    simp
  have hle := Finset.single_le_sum (f := fun f : CubeFace4D ↦
      if f.1.2 = pq then c (cubeUnshiftSite σ f.1.1) else 0) (fun f _ ↦ hterm f)
    (Finset.mem_univ (⟨(fun _ : Fin 4 ↦ false, pq), rfl, rfl⟩ : CubeFace4D))
  have hpos : 0 < ∑ f : CubeFace4D, if f.1.2 = pq then c (cubeUnshiftSite σ f.1.1) else 0 := by
    have e : (if pq = pq then c (cubeUnshiftSite σ (fun _ : Fin 4 ↦ false)) else 0) = c σ := by
      simp only [↓reduceIte]
      rw [hzero]
    have h : (if pq = pq then c (cubeUnshiftSite σ (fun _ : Fin 4 ↦ false)) else 0) ≤
        ∑ f : CubeFace4D, if f.1.2 = pq then c (cubeUnshiftSite σ f.1.1) else 0 := hle
    rw [e] at h
    exact lt_of_lt_of_le hcσ h
  show (∑ f : CubeFace4D, if f.1.2 = pq then c (cubeUnshiftSite σ f.1.1) else 0) / (24 * s₁) ≠ 0
  exact div_ne_zero hpos.ne' (mul_ne_zero (by norm_num) hs₁)

end CubeField

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.smeared_plaqCube_eq_Fobs
#print axioms Aperanton.OneStep4D.cubeKappa_win
#print axioms Aperanton.OneStep4D.cubeKappa_ne_zero
