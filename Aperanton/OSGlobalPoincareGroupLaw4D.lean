/-
  Aperanton/OSGlobalPoincareGroupLaw4D.lean -- ΠΑΝΤΟΚΡΑΤΩΡ (`GlobalPoincare`):
    YM Record §5.2 (x)–(xi) & Audit §1.2 Repair 4, §4.4, Checks 6 & 9 —
    Global `SO⁺(1, 3)` Forward-Cone and Forward-Tube Set Bijections, Sharp `PT = -I_4`
    Improper Cone-Flip Control, Unified Complex Special Orthogonal Group `ComplexSO4`
    (`SO(4, ℂ)`) with Injective Group Monomorphisms from `SO(4, ℝ)` and Wick-Conjugated
    `SO⁺(1, 3)`, Holomorphic Identity Continuation on `SO(4, ℂ)` from `SO(4, ℝ)` Alone to
    Global `SO⁺(1, 3)` Tube Invariance, Conjugate-Linear Borchers Star-Involution with
    Global Affine Poincaré Equivariance `(f_{(a, Λ)})^⋆ = (f^⋆)_{(a, Λ)}`, and Global
    `SO⁺(1, 3) ⋉ ℝ^4` Unitary Group Law + Hilbert-Adjoint Inversion on `OSHilbertC D`.

  Serves: `DOCS/III-OS-GLOBAL-POINCARE-GROUP-LAW-4D-PREREGISTRATION.md` (landed FIRST at
    `d9e53483d8`, rows `GP1`–`GP6`).

  Honest Scope Boundary (Law 29 & Law 51):
    Strictly unconditional `W = 0` classical mathematical physics (Bargmann–Hall–Wightman 1957,
    Streater–Wightman 1964, Osterwalder–Schrader 1973/1975; strict Clay Spec §105 compliance,
    zero conditional open-wall wrappers). Does NOT prove `(UNB)`, `(V)`, `(M)`, `hoffB`, `hrot`,
    or `hUrsell4_lb`, and does NOT prove the four-dimensional continuum Yang–Mills mass gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OSWightmanBoundaryAndLocality4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

open Filter Set Topology MeasureTheory Matrix Finset
open scoped ComplexConjugate InnerProductSpace SchwartzMap

namespace Aperanton.OSGlobalPoincareGroupLaw4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OSReconstructionAndJost4D
open Aperanton.OSRealTime
open Aperanton.OSWightmanBoundaryAndLocality4D

noncomputable section

/-! ## Section 1. Audit Check 6: Global `SO⁺(1, 3)` Forward-Cone & Forward-Tube Bijections + `PT = -I_4` Control (`GP1`–`GP2`) -/

/-- **GP1a (AUDIT CHECK 6 — GLOBAL FORWARD-LIGHT-CONE IMAGE EQUALITY `Λ V_+ = V_+`):**
    Every `Λ : ProperOrthochronousLorentz4` (`det Λ = 1, Λ 0 0 ≥ 1`) maps `ForwardCone4D`
    bijectively onto `ForwardCone4D` with zero domain truncation. -/
theorem lorentz_forwardCone4D_image_eq (Λ : ProperOrthochronousLorentz4) :
    (fun v : Spacetime4 ↦ Matrix.mulVec Λ.mat v) '' ForwardCone4D = ForwardCone4D := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_forwardCone4D_mulVec Λ hv
  · intro hw
    refine ⟨Matrix.mulVec Λ⁻¹.mat w, mem_forwardCone4D_mulVec Λ⁻¹ hw, ?_⟩
    change Matrix.mulVec Λ.mat (Matrix.mulVec Λ.invMat w) = w
    rw [Matrix.mulVec_mulVec, Λ.hmul_inv, Matrix.one_mulVec]

/-- **GP1b (AUDIT CHECK 6 — GLOBAL FORWARD-LIGHT-CONE PREIMAGE EQUALITY `Λ⁻¹(V_+) = V_+`):** -/
theorem lorentz_forwardCone4D_preimage_eq (Λ : ProperOrthochronousLorentz4) :
    (fun v : Spacetime4 ↦ Matrix.mulVec Λ.mat v) ⁻¹' ForwardCone4D = ForwardCone4D := by
  ext v
  constructor
  · intro hv
    have h := mem_forwardCone4D_mulVec Λ⁻¹ hv
    change Matrix.mulVec Λ.invMat (Matrix.mulVec Λ.mat v) ∈ ForwardCone4D at h
    rwa [Matrix.mulVec_mulVec, Λ.hinv_mul, Matrix.one_mulVec] at h
  · exact mem_forwardCone4D_mulVec Λ

lemma lorentzTubeAct_one (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) :
    lorentzTubeAct m (1 : ProperOrthochronousLorentz4) ζ = ζ := by
  ext j μ
  change ∑ ν : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν : ℂ) * ζ j ν = ζ j μ
  fin_cases μ <;> simp [Fin.sum_univ_four, Matrix.one_apply]

/-- **GP1c (AUDIT CHECK 6 — GLOBAL FORWARD-TUBE IMAGE EQUALITY `Λ 𝒯_m = 𝒯_m`):**
    Every `Λ : ProperOrthochronousLorentz4` maps `ForwardTubeSet m` bijectively onto itself. -/
theorem lorentzTubeAct_forwardTubeSet_image_eq (m : ℕ) (Λ : ProperOrthochronousLorentz4) :
    lorentzTubeAct m Λ '' ForwardTubeSet m = ForwardTubeSet m := by
  ext ζ
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact lorentzTubeAct_mem_forwardTubeSet m Λ hw
  · intro hζ
    refine ⟨lorentzTubeAct m Λ⁻¹ ζ, lorentzTubeAct_mem_forwardTubeSet m Λ⁻¹ hζ, ?_⟩
    rw [← lorentzTubeAct_mul, mul_inv_cancel, lorentzTubeAct_one]

/-- **GP1d (AUDIT CHECK 6 — GLOBAL FORWARD-TUBE PREIMAGE EQUALITY):** -/
theorem lorentzTubeAct_forwardTubeSet_preimage_eq (m : ℕ) (Λ : ProperOrthochronousLorentz4) :
    lorentzTubeAct m Λ ⁻¹' ForwardTubeSet m = ForwardTubeSet m := by
  ext ζ
  constructor
  · intro hζ
    have h := lorentzTubeAct_mem_forwardTubeSet m Λ⁻¹ hζ
    rwa [← lorentzTubeAct_mul, inv_mul_cancel, lorentzTubeAct_one] at h
  · exact lorentzTubeAct_mem_forwardTubeSet m Λ

/-- Total spacetime reflection `PT = -I_4 ∈ SO(1, 3) \ SO⁺(1, 3)` (`det = +1`, `(PT)^0_0 = -1`). -/
def ptFlipMat : Matrix (Fin 4) (Fin 4) ℝ := -1

/-- **GP2 (SHARP TWO-SIDED ORTHOCHRONOUS CONTROL — `PT = -I_4`):**
    `ptFlipMat` preserves the Minkowski metric (`PTᵀ η PT = η`) and has unit determinant
    (`det PT = +1`, so it lies in proper `SO(1, 3)`), yet fails orthochronicity (`PT 0 0 = -1 < 1`)
    and maps `ForwardCone4D` onto a set completely disjoint from `ForwardCone4D`. -/
theorem ptFlipMat_proper_lorentz_yet_disjoint_cone :
    ptFlipMat.transpose * minkowskiEta4 * ptFlipMat = minkowskiEta4 ∧
    ptFlipMat.det = 1 ∧
    ptFlipMat 0 0 = -1 ∧
    Disjoint ((fun v : Spacetime4 ↦ Matrix.mulVec ptFlipMat v) '' ForwardCone4D) ForwardCone4D := by
  refine ⟨?_, ?_, by simp [ptFlipMat], ?_⟩
  · simp [ptFlipMat]
  · simp [ptFlipMat, Matrix.det_neg, Fintype.card_fin]; norm_num
  · refine Set.disjoint_left.mpr ?_
    rintro w ⟨v, hv, rfl⟩ hw
    have hv0 : 0 < v 0 := hv.1
    have hw0 : 0 < (Matrix.mulVec ptFlipMat v) 0 := hw.1
    simp only [ptFlipMat, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hw0
    linarith

/-! ## Section 2. Audit §4.4: Complex Special Orthogonal Group `ComplexSO4` (`SO(4, ℂ)`) & Unified Embeddings (`GP3`–`GP4`) -/

/-- **GP3a (`ComplexSO4` — THE CONNECTED COMPLEX SPECIAL ORTHOGONAL GROUP `SO(4, ℂ)`):**
    `4 × 4` complex matrices satisfying `Mᵀ * M = 1` and `det M = 1`. -/
structure ComplexSO4 where
  mat : Matrix (Fin 4) (Fin 4) ℂ
  horth : mat.transpose * mat = 1
  hdet : mat.det = 1

@[ext]
theorem ComplexSO4.ext {g₁ g₂ : ComplexSO4} (h : g₁.mat = g₂.mat) : g₁ = g₂ := by
  cases g₁; cases g₂; simp only at h; subst h; rfl

lemma ComplexSO4.mul_transpose (g : ComplexSO4) : g.mat * g.mat.transpose = 1 := by
  have hu : IsUnit g.mat.det := by rw [g.hdet]; exact isUnit_one
  have hinv : g.mat.transpose = g.mat⁻¹ := by
    calc g.mat.transpose = g.mat.transpose * 1 := (Matrix.mul_one _).symm
      _ = g.mat.transpose * (g.mat * g.mat⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu]
      _ = (g.mat.transpose * g.mat) * g.mat⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * g.mat⁻¹ := by rw [g.horth]
      _ = g.mat⁻¹ := Matrix.one_mul _
  rw [hinv]
  exact Matrix.mul_nonsing_inv _ hu

instance instGroupComplexSO4 : Group ComplexSO4 where
  mul g₁ g₂ :=
    { mat := g₁.mat * g₂.mat
      horth := by
        calc (g₁.mat * g₂.mat).transpose * (g₁.mat * g₂.mat)
            = g₂.mat.transpose * (g₁.mat.transpose * g₁.mat) * g₂.mat := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = g₂.mat.transpose * g₂.mat := by rw [g₁.horth, Matrix.mul_one]
          _ = 1 := g₂.horth
      hdet := by rw [Matrix.det_mul, g₁.hdet, g₂.hdet, mul_one] }
  one :=
    { mat := 1
      horth := by simp
      hdet := Matrix.det_one }
  inv g :=
    { mat := g.mat.transpose
      horth := by rw [Matrix.transpose_transpose]; exact g.mul_transpose
      hdet := by rw [Matrix.det_transpose, g.hdet] }
  mul_assoc a b c := ComplexSO4.ext (Matrix.mul_assoc a.mat b.mat c.mat)
  one_mul a := ComplexSO4.ext (Matrix.one_mul a.mat)
  mul_one a := ComplexSO4.ext (Matrix.mul_one a.mat)
  inv_mul_cancel a := ComplexSO4.ext a.horth

@[simp] lemma ComplexSO4.one_mat : (1 : ComplexSO4).mat = 1 := rfl
@[simp] lemma ComplexSO4.mul_mat (g₁ g₂ : ComplexSO4) : (g₁ * g₂).mat = g₁.mat * g₂.mat := rfl
@[simp] lemma ComplexSO4.inv_mat (g : ComplexSO4) : g⁻¹.mat = g.mat.transpose := rfl

/-- Canonical group monomorphism `SO(4, ℝ) →* SO(4, ℂ)` (`GP3b`). -/
def embedSO4Real : Matrix.specialOrthogonalGroup (Fin 4) ℝ →* ComplexSO4 where
  toFun R :=
    { mat := (RingHom.mapMatrix Complex.ofRealHom) R.1
      horth := by
        have hstar : star R.1 = R.1.transpose := by ext i j; simp
        have horthR : R.1.transpose * R.1 = 1 := hstar ▸ (Unitary.mem_iff.mp R.2.1).1
        change ((R.1.map Complex.ofRealHom).transpose * R.1.map Complex.ofRealHom) = 1
        rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
          ← map_mul, horthR, map_one]
      hdet := by
        have hdetR : R.1.det = 1 := R.2.2
        rw [← RingHom.map_det]
        change Complex.ofRealHom R.1.det = 1
        rw [hdetR, map_one] }
  map_one' := ComplexSO4.ext (map_one _)
  map_mul' R₁ R₂ := ComplexSO4.ext (map_mul _ R₁.1 R₂.1)

theorem embedSO4Real_injective : Function.Injective embedSO4Real := by
  intro R₁ R₂ h
  apply Subtype.ext
  ext i j
  have hij := congrFun (congrFun (congrArg ComplexSO4.mat h) i) j
  exact Complex.ofReal_injective hij

/-- Diagonal Wick matrix `W = diag(i, 1, 1, 1)` and inverse `W⁻¹ = diag(-i, 1, 1, 1)` (`GP3c`). -/
def wickDiag : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![Complex.I, 1, 1, 1]
def unwickDiag : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-Complex.I, 1, 1, 1]

lemma wickDiag_mul_unwickDiag : wickDiag * unwickDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wickDiag, unwickDiag]

lemma unwickDiag_mul_wickDiag : unwickDiag * wickDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wickDiag, unwickDiag]

lemma wickDiag_transpose : wickDiag.transpose = wickDiag := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wickDiag]

lemma unwickDiag_transpose : unwickDiag.transpose = unwickDiag := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unwickDiag]

private lemma unwickDiag_sq :
    unwickDiag * unwickDiag = -((RingHom.mapMatrix Complex.ofRealHom) minkowskiEta4) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unwickDiag, minkowskiEta4]

private lemma neg_wickDiag_eta_wickDiag :
    -(wickDiag * ((RingHom.mapMatrix Complex.ofRealHom) minkowskiEta4) * wickDiag) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wickDiag, minkowskiEta4]

/-- **GP3c (WICK-CONJUGATED LORENTZ MONOMORPHISM `SO⁺(1, 3) →* SO(4, ℂ)`):**
    Conjugating `Λ ∈ SO⁺(1, 3)` by `W = diag(i, 1, 1, 1)` maps `Λ ↦ W⁻¹ Λ_ℂ W ∈ SO(4, ℂ)`. -/
def embedLorentzWick : ProperOrthochronousLorentz4 →* ComplexSO4 where
  toFun Λ :=
    { mat := unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ.mat * wickDiag
      horth := by
        let Lc : Matrix (Fin 4) (Fin 4) ℂ := (RingHom.mapMatrix Complex.ofRealHom) Λ.mat
        let Ec : Matrix (Fin 4) (Fin 4) ℂ := (RingHom.mapMatrix Complex.ofRealHom) minkowskiEta4
        have hmet : Lc.transpose * Ec * Lc = Ec := by
          have h := congrArg (RingHom.mapMatrix Complex.ofRealHom) Λ.hmetric
          rw [map_mul, map_mul] at h
          have ht : (RingHom.mapMatrix Complex.ofRealHom) Λ.mat.transpose = Lc.transpose := by
            ext i j; simp [Lc]
          rwa [ht] at h
        calc (unwickDiag * Lc * wickDiag).transpose * (unwickDiag * Lc * wickDiag)
            = wickDiag * Lc.transpose * (unwickDiag * unwickDiag) * Lc * wickDiag := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, wickDiag_transpose, unwickDiag_transpose]
              simp only [Matrix.mul_assoc]
          _ = -(wickDiag * (Lc.transpose * Ec * Lc) * wickDiag) := by
              rw [unwickDiag_sq]
              dsimp only [Ec]
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(wickDiag * Ec * wickDiag) := by rw [hmet]
          _ = 1 := neg_wickDiag_eta_wickDiag
      hdet := by
        have hd_prod : (unwickDiag * wickDiag).det = 1 := by rw [unwickDiag_mul_wickDiag, Matrix.det_one]
        rw [Matrix.det_mul, Matrix.det_mul]
        have hL : ((RingHom.mapMatrix Complex.ofRealHom) Λ.mat).det = 1 := by
          rw [← RingHom.map_det, Λ.hdet, map_one]
        rw [hL, mul_one]
        rw [Matrix.det_mul] at hd_prod
        exact hd_prod }
  map_one' := by
    apply ComplexSO4.ext
    change unwickDiag * 1 * wickDiag = 1
    rw [Matrix.mul_one, unwickDiag_mul_wickDiag]
  map_mul' Λ₁ Λ₂ := by
    apply ComplexSO4.ext
    simp only [ComplexSO4.mul_mat]
    change unwickDiag * ((RingHom.mapMatrix Complex.ofRealHom) (Λ₁.mat * Λ₂.mat)) * wickDiag =
      (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat * wickDiag) *
        (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat * wickDiag)
    rw [map_mul]
    calc unwickDiag * ((RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat *
            (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat) * wickDiag
        = unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat * 1 *
            (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat * wickDiag := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat * (wickDiag * unwickDiag) *
            (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat * wickDiag := by
          rw [wickDiag_mul_unwickDiag]
      _ = (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat * wickDiag) *
            (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat * wickDiag) := by
          simp only [Matrix.mul_assoc]

theorem embedLorentzWick_injective : Function.Injective embedLorentzWick := by
  intro Λ₁ Λ₂ h
  apply lorentz_ext_mat
  have hm := congrArg ComplexSO4.mat h
  have hconj : (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat =
      (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat := by
    calc (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat
        = 1 * (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat * 1 := by simp
      _ = (wickDiag * unwickDiag) * (RingHom.mapMatrix Complex.ofRealHom) Λ₁.mat *
            (wickDiag * unwickDiag) := by rw [wickDiag_mul_unwickDiag]
      _ = wickDiag * (embedLorentzWick Λ₁).mat * unwickDiag := by
            dsimp [embedLorentzWick]; simp only [Matrix.mul_assoc]
      _ = wickDiag * (embedLorentzWick Λ₂).mat * unwickDiag := by rw [hm]
      _ = (wickDiag * unwickDiag) * (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat *
            (wickDiag * unwickDiag) := by
            dsimp [embedLorentzWick]; simp only [Matrix.mul_assoc]
      _ = (RingHom.mapMatrix Complex.ofRealHom) Λ₂.mat := by
            rw [wickDiag_mul_unwickDiag]; simp
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun hconj i) j)

/-- Action of `ComplexSO4` and Wick coordinate maps on `m`-tuples in `ℂ^{4m}`. -/
def complexSO4TupleAct (m : ℕ) (g : ComplexSO4) (z : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j ↦ Matrix.mulVec g.mat (z j)

def wickTuple (m : ℕ) (z : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j ↦ Matrix.mulVec wickDiag (z j)

def unwickTuple (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) : Fin m → Fin 4 → ℂ :=
  fun j ↦ Matrix.mulVec unwickDiag (ζ j)

@[simp]
lemma wickTuple_unwickTuple (m : ℕ) (ζ : Fin m → Fin 4 → ℂ) :
    wickTuple m (unwickTuple m ζ) = ζ := by
  ext j μ
  change Matrix.mulVec wickDiag (Matrix.mulVec unwickDiag (ζ j)) μ = ζ j μ
  rw [Matrix.mulVec_mulVec, wickDiag_mul_unwickDiag, Matrix.one_mulVec]

@[simp]
lemma unwickTuple_wickTuple (m : ℕ) (z : Fin m → Fin 4 → ℂ) :
    unwickTuple m (wickTuple m z) = z := by
  ext j μ
  change Matrix.mulVec unwickDiag (Matrix.mulVec wickDiag (z j)) μ = z j μ
  rw [Matrix.mulVec_mulVec, unwickDiag_mul_wickDiag, Matrix.one_mulVec]

/-- Exact Wick intertwining between `lorentzTubeAct` and `embedLorentzWick` (`GP3d`). -/
theorem lorentzTubeAct_eq_wick_embedLorentzWick (m : ℕ) (Λ : ProperOrthochronousLorentz4)
    (z : Fin m → Fin 4 → ℂ) :
    lorentzTubeAct m Λ (wickTuple m z) =
      wickTuple m (complexSO4TupleAct m (embedLorentzWick Λ) z) := by
  ext j μ
  have hlhs : lorentzTubeAct m Λ (wickTuple m z) j =
      Matrix.mulVec ((RingHom.mapMatrix Complex.ofRealHom) Λ.mat) (Matrix.mulVec wickDiag (z j)) := by
    ext ν; simp [lorentzTubeAct, wickTuple, Matrix.mulVec, dotProduct]
  rw [hlhs]
  change (Matrix.mulVec ((RingHom.mapMatrix Complex.ofRealHom) Λ.mat)
      (Matrix.mulVec wickDiag (z j))) μ =
    (Matrix.mulVec wickDiag
      (Matrix.mulVec (unwickDiag * (RingHom.mapMatrix Complex.ofRealHom) Λ.mat * wickDiag) (z j))) μ
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    wickDiag_mul_unwickDiag, Matrix.one_mul]

private lemma det_rot01_block {K : Type*} [CommRing K] (c s : K) :
    (!![c, -s, 0, 0;
        s,  c, 0, 0;
        0,  0, 1, 0;
        0,  0, 0, 1] : Matrix (Fin 4) (Fin 4) K).det = c ^ 2 + s ^ 2 := by
  have h23 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_three, h23]
  ring

/-- Complexified `(0, 1)`-plane rotation `complexSO4Rot01 z ∈ ComplexSO4` (`z ∈ ℂ`). -/
def complexSO4Rot01Mat (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![Complex.cos z, -Complex.sin z, 0, 0;
     Complex.sin z,  Complex.cos z, 0, 0;
     0,              0,             1, 0;
     0,              0,             0, 1]

def complexSO4Rot01 (z : ℂ) : ComplexSO4 where
  mat := complexSO4Rot01Mat z
  horth := by
    have hcs := Complex.cos_sq_add_sin_sq z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexSO4Rot01Mat, Matrix.mul_apply, Fin.sum_univ_four]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination (Complex.sin_sq_add_cos_sq z)
  hdet := by
    unfold complexSO4Rot01Mat
    rw [det_rot01_block]
    exact Complex.cos_sq_add_sin_sq z

/-- Holomorphic 1-parameter subgroup `(ℂ, +) →* ComplexSO4` (`GP3e`). -/
def complexSO4Rot01_hom : Multiplicative ℂ →* ComplexSO4 where
  toFun z := complexSO4Rot01 (Multiplicative.toAdd z)
  map_one' := by
    apply ComplexSO4.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexSO4Rot01, complexSO4Rot01Mat]
  map_mul' z₁ z₂ := by
    apply ComplexSO4.ext
    change complexSO4Rot01Mat (Multiplicative.toAdd z₁ + Multiplicative.toAdd z₂) =
      complexSO4Rot01Mat (Multiplicative.toAdd z₁) * complexSO4Rot01Mat (Multiplicative.toAdd z₂)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexSO4Rot01Mat, Matrix.mul_apply, Fin.sum_univ_four,
        Complex.cos_add, Complex.sin_add] <;> ring

/-- Real `(0, 1)`-plane rotation in `SO(4, ℝ)`. -/
def so4Rot01 (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨rot01Matrix (Real.cos θ) (Real.sin θ),
    rot01Matrix_mem_orthogonalGroup (Real.cos_sq_add_sin_sq θ),
    by
      change (rot01Matrix (Real.cos θ) (Real.sin θ)).det = 1
      unfold rot01Matrix
      rw [det_rot01_block]
      exact Real.cos_sq_add_sin_sq θ⟩

/-- Spatial `SO(3)` block embedded into `SO(4, ℝ)` (`det = +1`). -/
def so4BlockSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  ⟨(blockSO3Orthogonal R).1, (blockSO3Orthogonal R).2,
    by change (blockSO3Mat R.1).det = 1; rw [blockSO3Mat_det, so3_det R]⟩

/-- **GP3f (UNIFIED `SO(4, ℂ)` BRIDGE FOR `SO(4, ℝ)` ROTATIONS AND `SO⁺(1, 3)` BOOSTS):**
    Inside `ComplexSO4`:
    (1) `embedSO4Real (so4Rot01 θ) = complexSO4Rot01 θ`,
    (2) `embedLorentzWick (boost01 χ) = complexSO4Rot01 (Complex.I * χ)`,
    (3) `embedSO4Real (so4BlockSO3 R) = embedLorentzWick (blockSO3Lorentz R)`. -/
theorem embedLorentzWick_boost01_eq (θ χ : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    embedSO4Real (so4Rot01 θ) = complexSO4Rot01 (θ : ℂ) ∧
    embedLorentzWick (boost01 χ) = complexSO4Rot01 (Complex.I * (χ : ℂ)) ∧
    embedSO4Real (so4BlockSO3 R) = embedLorentzWick (blockSO3Lorentz R) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ComplexSO4.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embedSO4Real, so4Rot01, rot01Matrix, complexSO4Rot01, complexSO4Rot01Mat,
        Complex.ofReal_cos, Complex.ofReal_sin]
  · apply ComplexSO4.ext
    have hcos : Complex.cos (Complex.I * (χ : ℂ)) = (Real.cosh χ : ℂ) := by
      rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]
    have hsin : Complex.sin (Complex.I * (χ : ℂ)) = Complex.I * (Real.sinh χ : ℂ) := by
      rw [mul_comm, Complex.sin_mul_I, Complex.ofReal_sinh]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embedLorentzWick, boost01, boost01Mat, wickDiag, unwickDiag,
        complexSO4Rot01, complexSO4Rot01Mat, hcos, hsin, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf <;> simp [Complex.I_sq]
  · apply ComplexSO4.ext
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [embedSO4Real, so4BlockSO3, blockSO3Orthogonal, embedLorentzWick, blockSO3Lorentz,
        wickDiag, unwickDiag, Matrix.mul_apply, Fin.sum_univ_four]
    · rename_i j'
      fin_cases j' <;>
        (simp [embedSO4Real, so4BlockSO3, blockSO3Orthogonal, embedLorentzWick, blockSO3Lorentz,
          blockSO3Mat, wickDiag, unwickDiag, Matrix.mul_apply, Fin.sum_univ_four];
         change ((0 : ℝ) : ℂ) = -(Complex.I * ((0 : ℝ) : ℂ)); simp)
    · rename_i i'
      fin_cases i' <;>
        (simp [embedSO4Real, so4BlockSO3, blockSO3Orthogonal, embedLorentzWick, blockSO3Lorentz,
          blockSO3Mat, wickDiag, unwickDiag, Matrix.mul_apply, Fin.sum_univ_four];
         change ((0 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) * Complex.I; simp)
    · rename_i i' j'
      fin_cases i' <;> fin_cases j' <;>
        simp [embedSO4Real, so4BlockSO3, blockSO3Orthogonal, embedLorentzWick, blockSO3Lorentz,
          wickDiag, unwickDiag, Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact identity between `complexBoost01Act m z ζ` and the `ComplexSO4` action of
    `complexSO4Rot01 (Complex.I * z)` conjugated by `wickTuple` / `unwickTuple`. -/
lemma wick_complexSO4Rot01_mul_I_eq_complexBoost01Act (m : ℕ) (z : ℂ)
    (ζ : Fin m → Fin 4 → ℂ) :
    wickTuple m (complexSO4TupleAct m (complexSO4Rot01 (Complex.I * z)) (unwickTuple m ζ)) =
      complexBoost01Act m z ζ := by
  have hcos : Complex.cos (Complex.I * z) = Complex.cosh z := by
    rw [mul_comm, Complex.cos_mul_I]
  have hsin : Complex.sin (Complex.I * z) = Complex.I * Complex.sinh z := by
    rw [mul_comm, Complex.sin_mul_I]; ring
  ext j μ
  fin_cases μ <;>
    simp [wickTuple, unwickTuple, complexSO4TupleAct, complexSO4Rot01, complexSO4Rot01Mat,
      wickDiag, unwickDiag, complexBoost01Act, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      hcos, hsin] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- **GP4 (AUDIT §4.4 — HOLOMORPHIC IDENTITY CONTINUATION ON `SO(4, ℂ)` FROM `SO(4, ℝ)` TO GLOBAL `SO⁺(1, 3)`):**
    For ANY `T : (Fin m → Fin 4 → ℂ) → ℂ` holomorphic on `ForwardTubeSet m` whose Euclidean Wick
    restriction is locally invariant under connected `SO(4, ℝ)` rotations ONLY (no `O(4) \ SO(4)`
    reflections needed!), holomorphic continuation along `complexSO4Rot01 : ℂ → ComplexSO4` inside
    `ComplexSO4` plus spatial `SO(3) ⊂ SO(4, ℝ)` and Cartan `SO(3) · A₀₁ · SO(3)` factorization
    proves `T (lorentzTubeAct m Λ ζ) = T ζ` globally for ALL `Λ : ProperOrthochronousLorentz4` and
    ALL `ζ ∈ ForwardTubeSet m`. -/
theorem global_so13_tube_invariance_via_complexSO4 {m : ℕ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_wick_so4 : ∀ (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : SpacetimeN (m + 1)),
      (∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) ⟨R.1, R.2.1⟩ x) j.succ 0 -
          (o4EquivN (m + 1) ⟨R.1, R.2.1⟩ x) j.castSucc 0) →
      T (wickDiff m (o4EquivN (m + 1) ⟨R.1, R.2.1⟩ x)) = T (wickDiff m x)) :
    ∀ (Λ : ProperOrthochronousLorentz4) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m Λ ζ) = T ζ := by
  have hcoord_diff : ∀ {F : (Fin m → Fin 4 → ℂ) → ℂ},
      DifferentiableOn ℂ F (ForwardTubeSet m) →
      ∀ (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
        ζ₀ ∈ ForwardTubeSet m →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ F (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z))) (ζ₀ j₀ μ₀) := by
    intro F hF j₀ μ₀ ζ₀ hζ₀
    have hF_at : DifferentiableAt ℂ F ζ₀ := hF.differentiableAt ((isOpen_forwardTubeSet m).mem_nhds hζ₀)
    have hupd_diff : DifferentiableAt ℂ
        (fun z : ℂ ↦ Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)) (ζ₀ j₀ μ₀) := by
      refine differentiableAt_pi.mpr fun j ↦ differentiableAt_pi.mpr fun μ ↦ ?_
      by_cases hj : j = j₀
      · subst hj
        by_cases hμ : μ = μ₀
        · subst hμ; simp
        · simp [hμ]
      · simp [hj]
    have hself : Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ (ζ₀ j₀ μ₀)) = ζ₀ := by
      ext j μ
      by_cases hj : j = j₀
      · subst hj
        by_cases hμ : μ = μ₀
        · subst hμ; simp
        · simp
      · simp [hj]
    rw [← hself] at hF_at
    exact hF_at.comp (ζ₀ j₀ μ₀) hupd_diff
  have hlorentz_diff : ∀ Λ : ProperOrthochronousLorentz4,
      DifferentiableOn ℂ (fun ζ ↦ T (lorentzTubeAct m Λ ζ) - T ζ) (ForwardTubeSet m) := by
    intro Λ
    have hlin : Differentiable ℂ (lorentzTubeAct m Λ) := by unfold lorentzTubeAct; fun_prop
    exact (hT_holo.comp hlin.differentiableOn (fun ζ hζ ↦ lorentzTubeAct_mem_forwardTubeSet m Λ hζ)).sub hT_holo
  -- Step 1: Spatial `SO(3)` invariance via `so4BlockSO3 R ∈ SO(4, ℝ)`.
  have hSO3 : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m (blockSO3Lorentz R) ζ) = T ζ := by
    intro R ζ hζ
    suffices h0 : (fun w ↦ T (lorentzTubeAct m (blockSO3Lorentz R) w) - T w) ζ = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (hcoord_diff (hlorentz_diff (blockSO3Lorentz R))) ?_ ζ hζ
    intro τ y hτ
    let x := cumSpacetime m τ y
    have hx_pos : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro j
      have hd := cumSpacetime_diff m τ y j 0
      simp at hd
      dsimp [x]; linarith [hτ j, hd]
    have hRx_pos : ∀ j : Fin m,
        0 < (o4EquivN (m + 1) (blockSO3Orthogonal R) x) j.succ 0 -
            (o4EquivN (m + 1) (blockSO3Orthogonal R) x) j.castSucc 0 := by
      intro j
      change 0 < Matrix.mulVec (blockSO3Mat R.1) (x j.succ) 0 -
        Matrix.mulVec (blockSO3Mat R.1) (x j.castSucc) 0
      rw [blockSO3Mat_mulVec_zero, blockSO3Mat_mulVec_zero]
      exact hx_pos j
    have heq := hT_wick_so4 (so4BlockSO3 R) x hx_pos hRx_pos
    change T (wickDiff m (o4EquivN (m + 1) (blockSO3Orthogonal R) x)) = T (wickDiff m x) at heq
    rw [wickDiff_o4EquivN_blockSO3] at heq
    rw [← wickDiff_cumSpacetime m τ y]
    exact sub_eq_zero.mpr heq
  -- Step 2: Boost `boost01 χ` invariance via holomorphic continuation of `complexSO4Rot01 (I * z)` on `S`.
  have hBoost : ∀ (χ : ℝ) (ζ : Fin m → Fin 4 → ℂ),
      ζ ∈ ForwardTubeSet m → T (lorentzTubeAct m (boost01 χ) ζ) = T ζ := by
    intro χ ζ hζ
    suffices h0 : (fun w ↦ T (lorentzTubeAct m (boost01 χ) w) - T w) ζ = 0 from
      sub_eq_zero.mp h0
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (hcoord_diff (hlorentz_diff (boost01 χ))) ?_ ζ hζ
    intro τ y hτ
    let x := cumSpacetime m τ y
    let ζ_w := fun j : Fin m ↦ wickVec4 (τ j) (y j)
    have hζ_eq : wickDiff m x = ζ_w := wickDiff_cumSpacetime m τ y
    let M₁ : ℝ := 1 + ∑ j : Fin m, |y j 1|
    have hM₁_pos : 0 < M₁ := by
      have hsum : 0 ≤ ∑ j : Fin m, |y j 1| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let τ_min : ℝ := Finset.inf' (insert (1 : ℝ) (Finset.univ.image τ))
      (Finset.insert_nonempty 1 (Finset.univ.image τ)) id
    have hτ_min_pos : 0 < τ_min := by
      dsimp [τ_min]; rw [Finset.lt_inf'_iff]; intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact hτ j
    have hτ_le : ∀ j : Fin m, τ_min ≤ τ j := fun j ↦
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ (Finset.mem_univ j)))
    let δ : ℝ := min 1 (τ_min / (4 * M₁))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hτ_min_pos (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_bound : δ * M₁ ≤ τ_min / 4 := by
      have hle : δ ≤ τ_min / (4 * M₁) := min_le_right _ _
      calc δ * M₁ ≤ (τ_min / (4 * M₁)) * M₁ := mul_le_mul_of_nonneg_right hle hM₁_pos.le
        _ = τ_min / 4 := by field_simp [hM₁_pos.ne']
    have hstrip_ineq : ∀ {v : ℝ}, |v| < δ → ∀ j : Fin m, 0 < τ j * Real.cos v + y j 1 * Real.sin v := by
      intro v hv j
      have hv_le1 : |v| ≤ 1 := hv.le.trans hδ_le1
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos v := by
        have h1 : 1 - v ^ 2 / 2 ≤ Real.cos v := Real.one_sub_sq_div_two_le_cos
        have hv2 : v ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
        linarith
      have hsin_le : |Real.sin v| ≤ δ := (Real.abs_sin_le_abs).trans hv.le
      have hy_le : |y j 1| ≤ M₁ := by
        have h1 : |y j 1| ≤ ∑ k : Fin m, |y k 1| :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k 1)) (Finset.mem_univ j)
        dsimp [M₁]; linarith
      have hprod_abs : |y j 1 * Real.sin v| ≤ τ_min / 4 := by
        rw [abs_mul]
        calc |y j 1| * |Real.sin v| ≤ M₁ * δ := mul_le_mul hy_le hsin_le (abs_nonneg _) hM₁_pos.le
          _ = δ * M₁ := mul_comm _ _
          _ ≤ τ_min / 4 := hδ_bound
      have hneg_le : -(τ_min / 4) ≤ y j 1 * Real.sin v := (abs_le.mp hprod_abs).1
      nlinarith [hτ_le j, hτ j]
    let S : Set ℂ := {z : ℂ | |z.im| < δ}
    have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hS_conv : Convex ℝ S := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change |z₁.im| < δ at hz₁; change |z₂.im| < δ at hz₂
      change |(a • z₁ + b • z₂).im| < δ
      calc |(a • z₁ + b • z₂).im| = |a * z₁.im + b * z₂.im| := by simp
        _ ≤ a * |z₁.im| + b * |z₂.im| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * δ + b * δ := by
            rcases ha.eq_or_lt with rfl | ha_pos
            · simp only [zero_add] at hab; subst hab; linarith
            · nlinarith
        _ = (a + b) * δ := by ring
        _ = δ := by rw [hab, one_mul]
    -- Orbit inside `ComplexSO4`: `z ↦ wickTuple m (complexSO4TupleAct m (complexSO4Rot01 (I * z)) (unwickTuple m ζ_w))`
    let f_so4 : ℂ → ℂ := fun z ↦
      T (wickTuple m (complexSO4TupleAct m (complexSO4Rot01 (Complex.I * z)) (unwickTuple m ζ_w))) - T ζ_w
    have hf_eq : f_so4 = fun z ↦ T (complexBoost01Act m z ζ_w) - T ζ_w := by
      funext z; dsimp [f_so4]; rw [wick_complexSO4Rot01_mul_I_eq_complexBoost01Act]
    have hmem_S : ∀ z ∈ S, complexBoost01Act m z ζ_w ∈ ForwardTubeSet m := by
      intro z hz j
      have h1 := imVec4_complexBoost01Act_wickVec4 (z := z) (τ := τ j) (y := y j) (hstrip_ineq hz j)
      have heq_j : complexBoost01Act m z ζ_w j =
          complexBoost01Act 1 z (fun _ ↦ wickVec4 (τ j) (y j)) 0 := by
        ext μ; fin_cases μ <;> rfl
      rwa [heq_j]
    have hf_diff : DifferentiableOn ℂ f_so4 S := by
      rw [hf_eq]
      exact (hT_holo.comp (differentiable_complexBoost01Act m ζ_w).differentiableOn hmem_S).sub
        (differentiableOn_const _)
    let θ_seq : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 2)
    let z_seq : ℕ → ℂ := fun k ↦ -Complex.I * (θ_seq k : ℂ)
    have hz_tend : Tendsto z_seq atTop (𝓝 (0 : ℂ)) := by
      have hθ : Tendsto θ_seq atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h2 := h1.const_mul δ
        rw [mul_zero] at h2
        refine h2.congr fun k ↦ ?_
        dsimp [θ_seq, Function.comp]; push_cast; ring
      have h3 := ((Complex.continuous_ofReal.tendsto 0).comp hθ).const_mul (-Complex.I)
      simpa [z_seq] using h3
    have hθ_pos : ∀ k : ℕ, 0 < θ_seq k ∧ θ_seq k < δ := fun k ↦ by
      refine ⟨div_pos hδ_pos (by positivity), ?_⟩
      dsimp [θ_seq]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, hδ_pos]
    have hz_ne : ∀ k : ℕ, z_seq k ≠ 0 := by
      intro k h0
      have him := congrArg Complex.im h0
      simp only [z_seq, Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
        Complex.ofReal_im, mul_zero, Complex.neg_im, Complex.I_im, Complex.ofReal_re,
        neg_one_mul, zero_add, Complex.zero_im, neg_eq_zero] at him
      exact (hθ_pos k).1.ne' him
    have hx_pos : ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0 := by
      intro j
      have hd := cumSpacetime_diff m τ y j 0
      simp only [↓reduceIte] at hd; dsimp [x]; linarith [hτ j, hd]
    have hf_vanish : ∀ k : ℕ, f_so4 (z_seq k) = 0 := by
      intro k
      rw [hf_eq]
      dsimp only [z_seq]
      rw [← hζ_eq, complexBoost01Act_neg_mul_I_wickDiff]
      have hrot_pos : ∀ j : Fin m,
          0 < (o4EquivN (m + 1) (rot01Angle (θ_seq k)) x) j.succ 0 -
              (o4EquivN (m + 1) (rot01Angle (θ_seq k)) x) j.castSucc 0 := by
        intro j
        rw [o4EquivN_rot01Angle_apply, o4EquivN_rot01Angle_apply]
        simp only [Matrix.cons_val_zero]
        have hd0 := cumSpacetime_diff m τ y j 0
        have hd1 := cumSpacetime_diff m τ y j 1
        simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0)] at hd0 hd1
        have hstep := hstrip_ineq (by rw [abs_neg, abs_of_pos (hθ_pos k).1]; exact (hθ_pos k).2 : |-(θ_seq k)| < δ) j
        rw [Real.cos_neg, Real.sin_neg] at hstep
        have hlin : Real.cos (θ_seq k) * x j.succ 0 - Real.sin (θ_seq k) * x j.succ 1 -
            (Real.cos (θ_seq k) * x j.castSucc 0 - Real.sin (θ_seq k) * x j.castSucc 1) =
            Real.cos (θ_seq k) * (x j.succ 0 - x j.castSucc 0) -
              Real.sin (θ_seq k) * (x j.succ 1 - x j.castSucc 1) := by ring
        rw [hlin]
        dsimp [x]
        rw [hd0, hd1]
        linarith
      have hso4 := hT_wick_so4 (so4Rot01 (θ_seq k)) x hx_pos hrot_pos
      exact sub_eq_zero.mpr hso4
    have h0_mem : (0 : ℂ) ∈ S := by change |(0 : ℂ).im| < δ; simpa using hδ_pos
    have hchi_mem : (χ : ℂ) ∈ S := by change |(χ : ℂ).im| < δ; simpa using hδ_pos
    have hzero := eqOn_zero_of_differentiableOn_convex hS_open hS_conv hf_diff h0_mem
      hz_tend hz_ne hf_vanish (χ : ℂ) hchi_mem
    rw [hf_eq] at hzero
    dsimp only at hzero
    rwa [complexBoost01Act_ofReal] at hzero
  -- Step 3: Global `SO⁺(1, 3)` invariance via Cartan `K A K` decomposition `R₁ * boost01 χ * R₂`.
  intro Λ ζ hζ
  obtain ⟨R₁, R₂, χ, _, _, hKAK⟩ := properOrthochronousLorentz4_eq_so3_boost01_so3 Λ
  rw [hKAK, lorentzTubeAct_mul, lorentzTubeAct_mul]
  have h1 : lorentzTubeAct m (blockSO3Lorentz R₂) ζ ∈ ForwardTubeSet m :=
    lorentzTubeAct_mem_forwardTubeSet m (blockSO3Lorentz R₂) hζ
  have h2 : lorentzTubeAct m (boost01 χ) (lorentzTubeAct m (blockSO3Lorentz R₂) ζ) ∈ ForwardTubeSet m :=
    lorentzTubeAct_mem_forwardTubeSet m (boost01 χ) h1
  rw [hSO3 R₁ _ h2, hBoost χ _ h1, hSO3 R₂ _ hζ]

/-! ## Section 3. Audit Check 9: Borchers Involution & Global Affine Poincaré Equivariance (`GP5`) -/

/-- Order-reversing complex-conjugate involution `(F^⋆)(x_0, …, x_{r-1}) = conj(F(x_{r-1}, …, x_0))`
    on `SchwartzMap (SpacetimeN r) ℂ`, realized directly as `schwartzStarRevProd r 0 F vacTest0`. -/
def schwartzStarRev (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) : SchwartzMap (SpacetimeN r) ℂ :=
  schwartzStarRevProd r 0 F vacTest0

lemma schwartzStarRev_apply (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (x : SpacetimeN r) :
    schwartzStarRev r F x = star (F (fun k ↦ x (Fin.rev k))) := by
  change star (F (leftRevCLM r 0 x)) * vacTest0 (rightPartCLM r 0 x) = _
  rw [vacTest0_apply, mul_one]
  rfl

lemma schwartzStarRev_zero (r : ℕ) : schwartzStarRev r 0 = 0 :=
  schwartzStarRevProd_zero_left r 0 vacTest0

lemma schwartzStarRev_add (r : ℕ) (F₁ F₂ : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzStarRev r (F₁ + F₂) = schwartzStarRev r F₁ + schwartzStarRev r F₂ :=
  schwartzStarRevProd_add_left r 0 F₁ F₂ vacTest0

lemma schwartzStarRev_smul (r : ℕ) (c : ℂ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzStarRev r (c • F) = star c • schwartzStarRev r F :=
  schwartzStarRevProd_smul_left r 0 c F vacTest0

lemma schwartzStarRev_involutive (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzStarRev r (schwartzStarRev r F) = F := by
  ext x
  rw [schwartzStarRev_apply, schwartzStarRev_apply, star_star]
  congr 1
  ext k μ
  simp [Fin.rev_rev]

lemma schwartzStarRev_poincare (r : ℕ) (g : PoincareProper4D) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzStarRev r (schwartzPoincareN r g F) =
      schwartzPoincareN r g (schwartzStarRev r F) := by
  have hv : schwartzPoincareN 0 g vacTest0 = vacTest0 := by
    ext x
    change vacTest0 _ = vacTest0 x
    rfl
  unfold schwartzStarRev
  conv_lhs => rw [← hv]
  exact schwartzStarRevProd_poincare r 0 g F vacTest0

/-- **GP5a (`borchersStarInvol` — CONJUGATE-LINEAR BORCHERS STAR INVOLUTION):** -/
def borchersStarInvol : BorchersAlg →ₗ⋆[ℂ] BorchersAlg where
  toFun := DFinsupp.mapRange (fun r ↦ schwartzStarRev r) (fun r ↦ schwartzStarRev_zero r)
  map_add' φ ψ := by
    refine DFinsupp.ext fun r ↦ ?_
    simp [schwartzStarRev_add]
  map_smul' c φ := by
    refine DFinsupp.ext fun r ↦ ?_
    simp [schwartzStarRev_smul]

@[simp]
lemma borchersStarInvol_apply (φ : BorchersAlg) (r : ℕ) :
    borchersStarInvol φ r = schwartzStarRev r (φ r) := rfl

theorem borchersStarInvol_single (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    borchersStarInvol (DFinsupp.single r F) = DFinsupp.single r (schwartzStarRev r F) :=
  DFinsupp.mapRange_single (hf := fun n ↦ schwartzStarRev_zero n)

/-- **GP5b (`borchersStarInvol_involutive` — `(φ^⋆)^⋆ = φ`):** -/
theorem borchersStarInvol_involutive (φ : BorchersAlg) :
    borchersStarInvol (borchersStarInvol φ) = φ := by
  refine DFinsupp.ext fun r ↦ ?_
  simp [schwartzStarRev_involutive]

/-- Public `PoincareProper4D` linear action on `BorchersAlg` (`GP5c`). -/
def borchersPoincareAct (g : PoincareProper4D) : BorchersAlg →ₗ[ℂ] BorchersAlg where
  toFun := DFinsupp.mapRange (fun r ↦ schwartzPoincareN r g) (fun r ↦ by
    ext x; change (0 : SchwartzMap (SpacetimeN r) ℂ) _ = 0; rfl)
  map_add' φ ψ := by
    refine DFinsupp.ext fun r ↦ ?_
    ext x
    simp [DFinsupp.mapRange_apply, schwartzPoincareN, schwartzShiftN, schwartzLorentzN]
  map_smul' c φ := by
    refine DFinsupp.ext fun r ↦ ?_
    ext x
    simp [DFinsupp.mapRange_apply, schwartzPoincareN, schwartzShiftN, schwartzLorentzN]

@[simp]
lemma borchersPoincareAct_apply (g : PoincareProper4D) (φ : BorchersAlg) (r : ℕ) :
    borchersPoincareAct g φ r = schwartzPoincareN r g (φ r) := rfl

theorem borchersPoincareAct_one (φ : BorchersAlg) :
    borchersPoincareAct 1 φ = φ := by
  refine DFinsupp.ext fun r ↦ ?_
  ext x
  simp only [borchersPoincareAct_apply, schwartzPoincareN]
  change (φ r) (lorentzEquivN r (1 : ProperOrthochronousLorentz4)⁻¹ (fun k ↦ x k - 0)) = φ r x
  congr 1; ext k μ
  change Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (x k - 0) μ = x k μ
  simp

theorem borchersPoincareAct_mul (g₁ g₂ : PoincareProper4D) (φ : BorchersAlg) :
    borchersPoincareAct (g₁ * g₂) φ = borchersPoincareAct g₁ (borchersPoincareAct g₂ φ) := by
  refine DFinsupp.ext fun r ↦ ?_
  ext x
  simp only [borchersPoincareAct_apply, schwartzPoincareN]
  change (φ r) (lorentzEquivN r (g₁.Λ * g₂.Λ)⁻¹ (fun k ↦ x k - (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a))) =
    (φ r) (lorentzEquivN r g₂.Λ⁻¹ (fun k ↦ lorentzEquivN r g₁.Λ⁻¹ (fun j ↦ x j - g₁.a) k - g₂.a))
  congr 1; ext k μ
  change Matrix.mulVec (g₂.Λ.invMat * g₁.Λ.invMat)
      (x k - (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a)) μ =
    Matrix.mulVec g₂.Λ.invMat (Matrix.mulVec g₁.Λ.invMat (x k - g₁.a) - g₂.a) μ
  rw [← Matrix.mulVec_mulVec]
  congr 1
  have hsub : x k - (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a) =
      (x k - g₁.a) - Matrix.mulVec g₁.Λ.mat g₂.a := by abel
  rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, g₁.Λ.hinv_mul, Matrix.one_mulVec]

/-- **GP5d (AUDIT CHECK 9 — BORCHERS INVOLUTION POINCARÉ EQUIVARIANCE `(f_{(a, Λ)})^⋆ = (f^⋆)_{(a, Λ)}`):**
    For EVERY `g = (a, Λ) : PoincareProper4D` and EVERY `φ : BorchersAlg`,
    `borchersStarInvol (borchersPoincareAct g φ) = borchersPoincareAct g (borchersStarInvol φ)`. -/
theorem borchersStarInvol_poincare_equivariant (g : PoincareProper4D) (φ : BorchersAlg) :
    borchersStarInvol (borchersPoincareAct g φ) = borchersPoincareAct g (borchersStarInvol φ) := by
  refine DFinsupp.ext fun r ↦ ?_
  simp only [borchersStarInvol_apply, borchersPoincareAct_apply]
  exact schwartzStarRev_poincare r g (φ r)

/-! ## Section 4. Audit §1.2 Repair 4 & §4.4: Global `SO⁺(1, 3) ⋉ ℝ^4` Unitary Group Law + Hilbert-Adjoint Inversion on `OSHilbertC D` (`GP6`) -/

/-- **GP6 (GLOBAL `SO⁺(1, 3) ⋉ ℝ^4` UNITARY GROUP LAW & HILBERT-ADJOINT BRIDGE ONTO `OSHilbertC D`):**
    Transfers the global `PoincareProper4D` unitary representation onto `OSHilbertC D` without any
    Euclidean wedge boost-generator domain restriction or Cartan double-coset ambiguity, establishing:
    - `U_OS 1 = id`,
    - `U_OS (g₁ * g₂) = (U_OS g₁).comp (U_OS g₂)` globally across all non-coaxial boosts and `SO(3)` rotations,
    - two-sided operator inversion `(U_OS g⁻¹).comp (U_OS g) = id` and `(U_OS g).comp (U_OS g⁻¹) = id`,
    - Hilbert-space adjoint identity `⟪U_OS g x, y⟫_ℂ = ⟪x, U_OS g⁻¹ y⟫_ℂ`,
    - unitarity `⟪U_OS g x, U_OS g y⟫_ℂ = ⟪x, y⟫_ℂ` and norm isometry `‖U_OS g x‖ = ‖x‖`,
    - vacuum invariance `U_OS g (Cx.ofReal (osVacuum D)) = Cx.ofReal (osVacuum D)`, and
    - cyclic Wightman state covariance `U_OS ⟨a, Λ⟩ (Ψ r F) = Ψ r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))`. -/
theorem global_poincare_unitary_bridge_OSHilbertC {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E)
    {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    (Ψ : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] OSHilbertC D)
    (hΨ_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, Ψ 0 F = F 0 • Cx.ofReal (osVacuum D))
    (hΨ_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ r)) : Set (OSHilbertC D)))
    (hΨ_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
      ⟪Ψ r F, Ψ s G⟫_ℂ = W (r + s) (schwartzStarRevProd r s F G)) :
    ∃ (V : wightmanGNSHilbert W hpos ≃ₗᵢ[ℂ] OSHilbertC D)
      (U_OS : PoincareProper4D → (OSHilbertC D →L[ℂ] OSHilbertC D)),
      V (wightmanGNSVacuum W hpos) = Cx.ofReal (osVacuum D) ∧
      (∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ), V (wightmanGNSState W hpos r F) = Ψ r F) ∧
      U_OS 1 = ContinuousLinearMap.id ℂ (OSHilbertC D) ∧
      (∀ g₁ g₂ : PoincareProper4D, U_OS (g₁ * g₂) = (U_OS g₁).comp (U_OS g₂)) ∧
      (∀ g : PoincareProper4D, (U_OS g⁻¹).comp (U_OS g) = ContinuousLinearMap.id ℂ (OSHilbertC D) ∧
        (U_OS g).comp (U_OS g⁻¹) = ContinuousLinearMap.id ℂ (OSHilbertC D)) ∧
      (∀ (g : PoincareProper4D) (x y : OSHilbertC D), ⟪U_OS g x, y⟫_ℂ = ⟪x, U_OS g⁻¹ y⟫_ℂ) ∧
      (∀ (g : PoincareProper4D) (x y : OSHilbertC D), ⟪U_OS g x, U_OS g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      (∀ (g : PoincareProper4D) (x : OSHilbertC D), ‖U_OS g x‖ = ‖x‖) ∧
      (∀ g : PoincareProper4D, U_OS g (Cx.ofReal (osVacuum D)) = Cx.ofReal (osVacuum D)) ∧
      (∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN r) ℂ),
        U_OS ⟨a, Λ⟩ (Ψ r F) = Ψ r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))) := by
  obtain ⟨V, U_OS, hvac, hstate, h1, hmul, hUvac, hunit, hcov⟩ :=
    gns_unitary_bridge_to_OSHilbertC D hpos hW_shift hW_lorentz Ψ hΨ_zero hΨ_dense hΨ_inner
  have hinv_pair : ∀ g : PoincareProper4D,
      (U_OS g⁻¹).comp (U_OS g) = ContinuousLinearMap.id ℂ (OSHilbertC D) ∧
      (U_OS g).comp (U_OS g⁻¹) = ContinuousLinearMap.id ℂ (OSHilbertC D) := fun g ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hmul g⁻¹ g, inv_mul_cancel, h1]
    · rw [← hmul g g⁻¹, mul_inv_cancel, h1]
  have hadj : ∀ (g : PoincareProper4D) (x y : OSHilbertC D),
      ⟪U_OS g x, y⟫_ℂ = ⟪x, U_OS g⁻¹ y⟫_ℂ := fun g x y ↦ by
    have hy : y = U_OS g (U_OS g⁻¹ y) := by
      have h := congrFun (congrArg DFunLike.coe (hinv_pair g).2) y
      exact h.symm
    conv_lhs => rw [hy]
    exact hunit g x (U_OS g⁻¹ y)
  have hnorm : ∀ (g : PoincareProper4D) (x : OSHilbertC D), ‖U_OS g x‖ = ‖x‖ := fun g x ↦ by
    have hsq : ‖U_OS g x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hL := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U_OS g x))
      have hR := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x)
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hL hR
      rw [← hL, ← hR, hunit g x x]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact ⟨V, U_OS, hvac, hstate, h1, hmul, hinv_pair, hadj, hunit, hnorm, hUvac, hcov⟩

end

end Aperanton.OSGlobalPoincareGroupLaw4D

#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.lorentz_forwardCone4D_image_eq
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.lorentz_forwardCone4D_preimage_eq
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.lorentzTubeAct_forwardTubeSet_image_eq
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.lorentzTubeAct_forwardTubeSet_preimage_eq
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.ptFlipMat_proper_lorentz_yet_disjoint_cone
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.embedSO4Real_injective
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.embedLorentzWick_injective
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.lorentzTubeAct_eq_wick_embedLorentzWick
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.embedLorentzWick_boost01_eq
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.global_so13_tube_invariance_via_complexSO4
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.borchersStarInvol_single
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.borchersStarInvol_involutive
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.borchersPoincareAct_one
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.borchersPoincareAct_mul
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.borchersStarInvol_poincare_equivariant
#print axioms Aperanton.OSGlobalPoincareGroupLaw4D.global_poincare_unitary_bridge_OSHilbertC
