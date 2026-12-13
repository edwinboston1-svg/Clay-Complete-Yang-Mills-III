/-
  Aperanton/OffDiagBoostPair4D.lean -- ROW C3 UNDER THE TWO KERNELS: THE GRAM OF TWO MOLLIFIED
  VECTORS OF THE DATUM WITH A TIME TRANSLATION AND A TRANSLATION ALONG THE FIRST AXIS BETWEEN THEM
  IS THE GRAM OF THE TWO MOLLIFIED CURVES AT OPPOSITE ANGLES WITH ONE TIME TRANSLATION.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 55
  (staked alone, `f801a968ee`, before any line of this file), row D3.

  `T t = Cx.map (osSemigroup D t)`, `V a = Cx.map (spaceOp hS (sinVec a))`; `[P]` is `chainVec hS P`;
  `w_x = wc (curveV hS) (·.δ) x`.

  What is proved.
   `inner_mol_op_mol`: with no datum, `⟪mol w₁ k s, B (mol w₂ l t)⟫` as an iterated integral, for a
       bounded operator `B`.
   `map_semigroup_chainVec`, `map_spaceOp_chainVec`: on the vector of a generator the two operators
       are the shift and the translation of the generator.
   `inner_curveV_boost`: the identity at one pair of angles, from row C3 (`kern_rot_translate`).
   D3  `inner_mol_boost`: for `x, y : RotGen`, kernels `k, l` of radii `r, r'`, `ρ ≥ 0`,
       `ρ cos σ ≥ 0`, `r + |σ| ≤ x.δ`, `r' + |σ| ≤ y.δ`:
       `⟪mol w_x k 0, T (ρ cos σ) (V (ρ sin σ) (mol w_y l 0))⟫ = ⟪mol w_x k σ, T ρ (mol w_y l (-σ))⟫`.

  NOT proved here: anything about a measure of a vector, a complex angle, or the cone.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBoostTranslate4D
import Aperanton.OffDiagSpaceTime4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle rot01Angle_zero rot01Angle_add)

noncomputable section

/-! ## The Gram of two mollified vectors with an operator between them (no datum) -/

/-- **THE GRAM OF TWO MOLLIFIED VECTORS WITH A BOUNDED OPERATOR BETWEEN THEM**, as an iterated
integral. -/
theorem inner_mol_op_mol {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {w₁ w₂ : ℝ → K} (h₁ : Integrable w₁) (h₂ : Integrable w₂) {r r' : ℝ}
    {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l) (B : K →L[ℂ] K) (s t : ℝ) :
    inner ℂ (mol w₁ k s) (B (mol w₂ l t)) =
      ∫ φ, (l φ : ℂ) * ∫ θ, (k θ : ℂ) * inner ℂ (w₁ (θ + s)) (B (w₂ (φ + t))) := by
  rw [← ContinuousLinearMap.adjoint_inner_left B (mol w₂ l t) (mol w₁ k s),
    inner_mol_right h₂ hl _ t]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  show (l φ : ℂ) * inner ℂ (ContinuousLinearMap.adjoint B (mol w₁ k s)) (w₂ (φ + t)) =
    (l φ : ℂ) * ∫ θ, (k θ : ℂ) * inner ℂ (w₁ (θ + s)) (B (w₂ (φ + t)))
  rw [ContinuousLinearMap.adjoint_inner_left, inner_mol_left h₁ hk _ s]

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-! ## The two operators on the vector of a generator -/

/-- The time semigroup on the vector of a generator is the shift of the generator. -/
lemma map_semigroup_chainVec (hS : OffDiagOSHyp S) {t : ℝ} (ht : 0 ≤ t) (Q : PChain) :
    Cx.map (osSemigroup (osDataOfOffDiag hS) t) (chainVec hS Q) = chainVec hS (Q.shift t ht) := by
  have e : (osDataOfOffDiag hS).shift t (Finsupp.single Q 1) =
      Finsupp.single (Q.shift t ht) 1 := by
    show shiftLin t (Finsupp.single Q 1) = Finsupp.single (Q.shift t ht) 1
    rw [shiftLin_apply, Finsupp.mapDomain_single, shiftT_of_nonneg ht]
  unfold chainVec
  rw [Cx.map_ofReal, osSemigroup_embed (osDataOfOffDiag hS) ht, e]

/-- The translation of the space on the vector of a generator is the translation of the
generator. -/
lemma map_spaceOp_chainVec (hS : OffDiagOSHyp S) (s : Fin 3 → ℝ) (Q : PChain) :
    Cx.map (spaceOp hS s) (chainVec hS Q) = chainVec hS (Q.strans s) := by
  unfold chainVec
  rw [Cx.map_ofReal, spaceOp_embed, stransLin_apply, Finsupp.mapDomain_single]

/-! ## The identity at one pair of angles -/

/-- **ROW C3 ON THE CURVES.**  For the curves of two generators at the angles `θ`, `φ`:
`⟪[P_θ], T (ρ cos σ) (V (ρ sin σ) [Q_φ])⟫ = ⟪[P_{θ+σ}], T ρ [Q_{φ-σ}]⟫`, the four angles in the
radii. -/
lemma inner_curveV_boost (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {ρ σ θ φ : ℝ} (hρ : 0 ≤ ρ) (hρc : 0 ≤ ρ * Real.cos σ)
    (hθ : |θ| ≤ x.δ) (hθσ : |θ + σ| ≤ x.δ) (hφ : |φ| ≤ y.δ) (hφσ : |φ + -σ| ≤ y.δ) :
    inner ℂ (curveV hS x θ)
        (Cx.map (osSemigroup (osDataOfOffDiag hS) (ρ * Real.cos σ))
          (Cx.map (spaceOp hS (sinVec (ρ * Real.sin σ))) (curveV hS y φ))) =
      inner ℂ (curveV hS x (θ + σ))
        (Cx.map (osSemigroup (osDataOfOffDiag hS) ρ) (curveV hS y (φ + -σ))) := by
  have e1 : rot01Angle σ * rot01Angle θ = rot01Angle (θ + σ) := by
    rw [← rot01Angle_add]
    congr 1
    ring
  have e2 : rot01Angle (-σ) * rot01Angle φ = rot01Angle (φ + -σ) := by
    rw [← rot01Angle_add]
    congr 1
    ring
  have hP : (x.P.o4 (rot01Angle θ)).O4Adm (rot01Angle σ) := by
    rw [PChain.o4Adm_o4_iff (x.adm hθ), e1]
    exact x.adm hθσ
  have hQ : (y.P.o4 (rot01Angle φ)).O4Adm (rot01Angle (-σ)) := by
    rw [PChain.o4Adm_o4_iff (y.adm hφ), e2]
    exact y.adm hφσ
  have h := kern_rot_translate ho4 hρc hρ hP hQ
  rw [PChain.o4_o4 _ (x.adm hθ), e1, PChain.o4_o4 _ (y.adm hφ), e2, PChain.strans_shift] at h
  unfold curveV
  rw [map_spaceOp_chainVec, map_semigroup_chainVec hS hρc, map_semigroup_chainVec hS hρ,
    inner_chainVec, inner_chainVec, h]

/-! ## D3. Row C3 under the two kernels -/

/-- **D3: ROW C3 UNDER THE TWO KERNELS.**  For `x, y : RotGen`, kernels `k, l` of radii `r, r'`,
`ρ ≥ 0` and `σ` with `ρ cos σ ≥ 0`, `r + |σ| ≤ x.δ`, `r' + |σ| ≤ y.δ`:
`⟪mol w_x k 0, T (ρ cos σ) (V (ρ sin σ) (mol w_y l 0))⟫ = ⟪mol w_x k σ, T ρ (mol w_y l (-σ))⟫`. -/
theorem inner_mol_boost (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {r r' : ℝ} {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l) {ρ σ : ℝ}
    (hρ : 0 ≤ ρ) (hρc : 0 ≤ ρ * Real.cos σ) (hx : r + |σ| ≤ x.δ) (hy : r' + |σ| ≤ y.δ) :
    inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
        (Cx.map (osSemigroup (osDataOfOffDiag hS) (ρ * Real.cos σ))
          (Cx.map (spaceOp hS (sinVec (ρ * Real.sin σ)))
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0))) =
      inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k σ)
        (Cx.map (osSemigroup (osDataOfOffDiag hS) ρ)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l (-σ))) := by
  have hSC := datum_sumCurves hS ho4
  have hwx := hSC.integrable_wc x
  have hwy := hSC.integrable_wc y
  have hL : inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
      (Cx.map (osSemigroup (osDataOfOffDiag hS) (ρ * Real.cos σ))
        (Cx.map (spaceOp hS (sinVec (ρ * Real.sin σ)))
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0))) =
      ∫ φ, (l φ : ℂ) * ∫ θ, (k θ : ℂ) *
        inner ℂ (wc (curveV hS) (fun x : RotGen ↦ x.δ) x (θ + 0))
          (Cx.map (osSemigroup (osDataOfOffDiag hS) (ρ * Real.cos σ))
            (Cx.map (spaceOp hS (sinVec (ρ * Real.sin σ)))
              (wc (curveV hS) (fun x : RotGen ↦ x.δ) y (φ + 0)))) :=
    inner_mol_op_mol hwx hwy hk hl
      ((Cx.map (osSemigroup (osDataOfOffDiag hS) (ρ * Real.cos σ))).comp
        (Cx.map (spaceOp hS (sinVec (ρ * Real.sin σ))))) 0 0
  rw [hL, inner_mol_op_mol hwx hwy hk hl (Cx.map (osSemigroup (osDataOfOffDiag hS) ρ)) σ (-σ)]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  dsimp only
  by_cases hφ0 : l φ = 0
  · rw [hφ0, Complex.ofReal_zero, zero_mul, zero_mul]
  have hφ : |φ| ≤ r' := hl.supp φ hφ0
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  by_cases hθ0 : k θ = 0
  · rw [hθ0, Complex.ofReal_zero, zero_mul, zero_mul]
  have hθ : |θ| ≤ r := hk.supp θ hθ0
  congr 1
  have a1 : |θ| ≤ x.δ := by linarith [abs_nonneg σ]
  have a2 : |θ + σ| ≤ x.δ :=
    abs_le.mpr ⟨by linarith [neg_abs_le θ, neg_abs_le σ], by linarith [le_abs_self θ, le_abs_self σ]⟩
  have a3 : |φ| ≤ y.δ := by linarith [abs_nonneg σ]
  have a4 : |φ + -σ| ≤ y.δ :=
    abs_le.mpr ⟨by linarith [neg_abs_le φ, le_abs_self σ], by linarith [le_abs_self φ, neg_abs_le σ]⟩
  rw [add_zero, add_zero,
    wc_of_abs_le (v := curveV hS) (δ := fun x : RotGen ↦ x.δ) (x := x) a1,
    wc_of_abs_le (v := curveV hS) (δ := fun x : RotGen ↦ x.δ) (x := y) a3,
    wc_of_abs_le (v := curveV hS) (δ := fun x : RotGen ↦ x.δ) (x := x) a2,
    wc_of_abs_le (v := curveV hS) (δ := fun x : RotGen ↦ x.δ) (x := y) a4]
  exact inner_curveV_boost hS ho4 x y hρ hρc a1 a2 a3 a4

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.inner_mol_op_mol
#print axioms Aperanton.OffDiagBoostCurves.map_semigroup_chainVec
#print axioms Aperanton.OffDiagBoostCurves.map_spaceOp_chainVec
#print axioms Aperanton.OffDiagBoostCurves.inner_curveV_boost
#print axioms Aperanton.OffDiagBoostCurves.inner_mol_boost
