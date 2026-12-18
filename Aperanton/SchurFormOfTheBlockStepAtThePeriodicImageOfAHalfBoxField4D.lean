/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedSchurSaddlePushforward4D

/-!
# The Schur form of the block step at the periodic image of a half-box field

Namespace `Aperanton.SchurFormOfTheBlockStepAtThePeriodicImageOfAHalfBoxField4D`.

The coarse lattices of one block step are the box of half the length and the box of the full
length of one side `N`; the second covers the first twice. A field of the half box has a
periodic image on the full box (its pull-back along the cover). For the stapled block kernel
at the sharpness `a > 0`, the tree-level action of the coarse field is the Schur form
`quadFormMat (schurCoarseMat Nc a)`, the minimum over the fluctuation of the joint quadratic
action `jointIntraBlockQuad` (`jointIntraBlockQuad_complete_square_and_min`).

* `pullFluct`, `pullField`: the periodic image of a fluctuation and of a real coarse field.
* `cellVal_pullFluct`, `cellPlaqCurl_pullFluct`, `cellFwdTrans_pullFluct`,
  `cellStapledPath_pullFluct`, `cellStapledAvg_pullFluct`: the cell values, the curl of a
  fine plaquette, the stapled paths and the stapled average of a coarse link of the periodic
  image are those of the field at the covered site.
* `jointIntraBlockQuad_pull`: the joint quadratic action of the periodic images is twice the
  joint quadratic action on the half box, exactly.
* `quadFormMat_schurCoarseMat_pullField_le`: the Schur form of the full box at the periodic
  image of `B` is at most twice the Schur form of the half box at `B`.
* `sum_quadFormMat_schurCoarseMat_pullField_le`: the same for a field with finitely many real
  components.
* `exp_schur_sq_le_exp_schur_pullField`: for `β ≥ 0` the square of the tree-level weight
  `exp (-(β / 2) S_half(B))` of the half box is at most the tree-level weight of the full box
  at the periodic image: the doubling of the lattice with the kernel, from above, at the tree
  level.
* `gaussian_blockWeight_sq_le_exp_mul_pullField`: the Gaussian weight of the block step, the
  product of the Gaussian total of the fluctuations `multidimGaussZ (β • nonTreeHessMat Nc a) ^ d`
  and the tree-level weight, for `d` real components: its square on the half box is at most
  `exp (784 d N³ θ^N / (1 - θ))` times its value on the full box at the periodic image,
  `θ = nonTreeContractionFactor a` (`multicomp_doubled_cover_gaussZ_log_ratio_le`). The
  exponent falls geometrically with the side `N`.
* `fibMean`, `meanFluct`: the mean over the two sheets of a function of the sites of the full
  box and of a fluctuation of the full box; `cellVal_meanFluct`, `cellPlaqCurl_meanFluct`,
  `cellFwdTrans_meanFluct`, `cellStapledPath_meanFluct`, `cellStapledAvg_meanFluct`: the
  cell values, the curls, the stapled paths and the stapled averages of the mean are the means.
* `two_mul_jointIntraBlockQuad_meanFluct_le`: twice the joint quadratic action of the half box
  at the mean of a fluctuation is at most the joint quadratic action of the full box at the
  periodic image of the field (the square of a mean of two numbers is at most the mean of
  their squares).
* `quadFormMat_schurCoarseMat_pullField`: the Schur form of the full box at the periodic image
  of `B` is EXACTLY twice the Schur form of the half box at `B`;
  `exp_schur_pullField_eq_sq`: the tree-level weight of the full box at the periodic image is
  the square of the tree-level weight of the half box.
* `abs_two_mul_log_gaussian_blockWeight_sub_log_pullField_le`: twice the logarithm of the
  Gaussian weight of the half box at `B` and the logarithm of the Gaussian weight of the full
  box at the periodic image differ by at most `784 d N³ θ^N / (1 - θ)` at every field `B`;
  `gaussian_blockWeight_pullField_le_exp_mul_sq`: the doubling from below.
-/

set_option autoImplicit false

namespace Aperanton.SchurFormOfTheBlockStepAtThePeriodicImageOfAHalfBoxField4D

open Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SmallFieldBrascampLiebFibre4D (coverSite4D coverSite4D_shiftSite4D sheetSiteEquiv
  coverSite4D_sheetSiteEquiv)
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.CurvedSchurSaddlePushforward4D

noncomputable section

variable {N : ℕ}

/-! ## Section 1. The periodic image of a fluctuation and of a coarse field -/

/-- The periodic image on the full box of a fluctuation of the half box. -/
def pullFluct (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ) :
    Site4D (boxFull4D N) × CellNonTreeIdx → ℝ :=
  fun i ↦ φ (coverSite4D i.1, i.2)

/-- The periodic image on the full box of a real coarse field of the half box. -/
def pullField (B : Link4D (boxHalf4D N) → ℝ) : Link4D (boxFull4D N) → ℝ :=
  fun ℓ ↦ B (coverSite4D ℓ.1, ℓ.2)

/-- The cell value of the periodic image is the cell value at the covered site. -/
theorem cellVal_pullFluct (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ)
    (x : Site4D (boxFull4D N)) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (pullFluct φ) x ξ ρ = cellVal φ (coverSite4D x) ξ ρ := by
  unfold cellVal pullFluct
  rfl

/-- The cover commutes with the step of a cell. -/
theorem coverSite4D_shiftCellSite (x : Site4D (boxFull4D N)) (ξ : Fin 4 → Bool) (ν : Fin 4) :
    coverSite4D (shiftCellSite x ξ ν) = shiftCellSite (coverSite4D x) ξ ν := by
  unfold shiftCellSite
  cases ξ ν with
  | false => rfl
  | true => exact coverSite4D_shiftSite4D x ν

/-- The curl of a fine plaquette of the periodic image. -/
theorem cellPlaqCurl_pullFluct (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ)
    (x : Site4D (boxFull4D N)) (ξ : Fin 4 → Bool) (μ ν : Fin 4) :
    cellPlaqCurl (pullFluct φ) x ξ μ ν = cellPlaqCurl φ (coverSite4D x) ξ μ ν := by
  unfold cellPlaqCurl
  simp only [cellVal_pullFluct, coverSite4D_shiftCellSite]

/-- The transverse path sum of the periodic image. -/
theorem cellFwdTrans_pullFluct (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ)
    (x : Site4D (boxFull4D N)) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans (pullFluct φ) x η σ = cellFwdTrans φ (coverSite4D x) η σ := by
  unfold cellFwdTrans
  simp only [cellVal_pullFluct]

/-- A stapled path of the periodic image. -/
theorem cellStapledPath_pullFluct (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ)
    (ℓ : Link4D (boxFull4D N)) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellStapledPath (pullFluct φ) ℓ η σ =
      cellStapledPath φ (coverSite4D ℓ.1, ℓ.2) η σ := by
  unfold cellStapledPath
  simp only [cellFwdTrans_pullFluct, cellVal_pullFluct, coverSite4D_shiftSite4D]

/-- The stapled average of a coarse link of the periodic image. -/
theorem cellStapledAvg_pullFluct (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ)
    (ℓ : Link4D (boxFull4D N)) :
    cellStapledAvg (pullFluct φ) ℓ = cellStapledAvg φ (coverSite4D ℓ.1, ℓ.2) := by
  unfold cellStapledAvg
  simp only [cellStapledPath_pullFluct]

/-! ## Section 2. The joint quadratic action doubles at the periodic images -/

/-- The sum of the squared curls of the fine plaquettes doubles at the periodic image. -/
theorem sum_sq_cellPlaqCurl_pullFluct [NeZero N]
    (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ) :
    (∑ x : Site4D (boxFull4D N), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (pullFluct φ) x ξ pq.1.1 pq.1.2) ^ 2) =
      2 * ∑ y : Site4D (boxHalf4D N), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ y ξ pq.1.1 pq.1.2) ^ 2 := by
  simp only [cellPlaqCurl_pullFluct]
  exact sum_coverSite4D_eq_two_mul (L_c := N)
    (fun y ↦ ∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      (cellPlaqCurl φ y ξ pq.1.1 pq.1.2) ^ 2)

/-- The sum of the squared departures of the coarse field from the stapled averages doubles
    at the periodic images. -/
theorem sum_sq_sub_cellStapledAvg_pull [NeZero N]
    (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ) (B : Link4D (boxHalf4D N) → ℝ) :
    (∑ ℓ : Link4D (boxFull4D N),
        (pullField B ℓ - cellStapledAvg (pullFluct φ) ℓ) ^ 2) =
      2 * ∑ ℓ : Link4D (boxHalf4D N), (B ℓ - cellStapledAvg φ ℓ) ^ 2 := by
  simp only [cellStapledAvg_pullFluct, pullField]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_coverSite4D_eq_two_mul (L_c := N)
    (fun y ↦ ∑ μ : Fin 4, (B (y, μ) - cellStapledAvg φ (y, μ)) ^ 2)

/-- **The joint quadratic action of the periodic images is twice the joint quadratic action
    on the half box.** -/
theorem jointIntraBlockQuad_pull [NeZero N] (a : ℝ)
    (φ : Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ) (B : Link4D (boxHalf4D N) → ℝ) :
    jointIntraBlockQuad (boxFull4D N) a (pullFluct φ) (pullField B) =
      2 * jointIntraBlockQuad (boxHalf4D N) a φ B := by
  unfold jointIntraBlockQuad
  rw [sum_sq_cellPlaqCurl_pullFluct, sum_sq_sub_cellStapledAvg_pull]
  ring

/-! ## Section 3. The Schur form at the periodic image -/

/-- **The Schur form of the full box at the periodic image of a field of the half box is at
    most twice the Schur form of the half box.** The periodic image of the saddle of the half
    box is a fluctuation of the full box, and the Schur form is the minimum of the joint
    quadratic action. -/
theorem quadFormMat_schurCoarseMat_pullField_le [NeZero N] {a : ℝ} (ha : 0 < a)
    (B : Link4D (boxHalf4D N) → ℝ) :
    quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField B) ≤
      2 * quadFormMat (schurCoarseMat (boxHalf4D N) a) B := by
  obtain ⟨-, -, -, hmin_f⟩ :=
    jointIntraBlockQuad_complete_square_and_min (Nc := boxFull4D N) ha
  obtain ⟨-, -, -, hmin_h⟩ :=
    jointIntraBlockQuad_complete_square_and_min (Nc := boxHalf4D N) ha
  have h1 := (hmin_f (pullFluct (schurSaddle (boxHalf4D N) a B)) (pullField B)).1
  have h2 := ((hmin_h (schurSaddle (boxHalf4D N) a B) B).2).mpr rfl
  rw [jointIntraBlockQuad_pull, h2] at h1
  exact h1

/-- The same for a coarse field with finitely many real components. -/
theorem sum_quadFormMat_schurCoarseMat_pullField_le [NeZero N] {a : ℝ} (ha : 0 < a)
    {ι : Type*} [Fintype ι] (B : ι → Link4D (boxHalf4D N) → ℝ) :
    (∑ c : ι, quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (B c))) ≤
      2 * ∑ c : ι, quadFormMat (schurCoarseMat (boxHalf4D N) a) (B c) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ quadFormMat_schurCoarseMat_pullField_le ha (B c)

/-- **The doubling of the lattice with the kernel, from above, at the tree level.** For
    `β ≥ 0` the square of the tree-level weight of the half box at `B` is at most the
    tree-level weight of the full box at the periodic image of `B`. -/
theorem exp_schur_sq_le_exp_schur_pullField [NeZero N] {a : ℝ} (ha : 0 < a) {β : ℝ}
    (hβ : 0 ≤ β) (B : Link4D (boxHalf4D N) → ℝ) :
    Real.exp (-(β / 2) * quadFormMat (schurCoarseMat (boxHalf4D N) a) B) ^ 2 ≤
      Real.exp (-(β / 2) * quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField B)) := by
  rw [sq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (quadFormMat_schurCoarseMat_pullField_le ha B)
    (by linarith : (0 : ℝ) ≤ β / 2)
  linarith

/-- The same for a coarse field with finitely many real components. -/
theorem exp_sum_schur_sq_le_exp_sum_schur_pullField [NeZero N] {a : ℝ} (ha : 0 < a) {β : ℝ}
    (hβ : 0 ≤ β) {ι : Type*} [Fintype ι] (B : ι → Link4D (boxHalf4D N) → ℝ) :
    Real.exp (-(β / 2) * ∑ c : ι, quadFormMat (schurCoarseMat (boxHalf4D N) a) (B c)) ^ 2 ≤
      Real.exp (-(β / 2) *
        ∑ c : ι, quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (B c))) := by
  rw [sq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (sum_quadFormMat_schurCoarseMat_pullField_le ha B)
    (by linarith : (0 : ℝ) ≤ β / 2)
  linarith

/-! ## Section 4. The Gaussian weight of the block step at the periodic image -/

/-- Two totals with `|2 log Z_h - log Z_f| ≤ η` and two weights with
    `exp x ^ 2 ≤ exp y`: `(Z_h exp x) ^ 2 ≤ exp η (Z_f exp y)`. -/
theorem sq_mul_exp_le_of_abs_log_le {Zh Zf η x y : ℝ} (hZh : 0 < Zh) (hZf : 0 < Zf)
    (hlog : |2 * Real.log Zh - Real.log Zf| ≤ η) (hxy : Real.exp x ^ 2 ≤ Real.exp y) :
    (Zh * Real.exp x) ^ 2 ≤ Real.exp η * (Zf * Real.exp y) := by
  have h1 : 2 * Real.log Zh - Real.log Zf ≤ η := (abs_le.mp hlog).2
  have h2 : Real.log (Zh ^ 2) ≤ η + Real.log Zf := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h3 : Zh ^ 2 ≤ Real.exp η * Zf := by
    have h4 := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log (pow_pos hZh 2), Real.exp_add, Real.exp_log hZf] at h4
  calc (Zh * Real.exp x) ^ 2 = Zh ^ 2 * Real.exp x ^ 2 := by ring
    _ ≤ (Real.exp η * Zf) * Real.exp y :=
        mul_le_mul h3 hxy (pow_nonneg (Real.exp_pos x).le 2)
          (mul_nonneg (Real.exp_pos η).le hZf.le)
    _ = Real.exp η * (Zf * Real.exp y) := by ring

/-- **The doubling of the Gaussian weight of the block step at the periodic image, from
    above.** For a side `N ≥ 3`, `d` real components, `a > 0` and `β > 0`: the square of the
    Gaussian weight of the half box at `B`, the Gaussian total of the fluctuations times the
    tree-level weight, is at most `exp (784 d N³ θ^N / (1 - θ))` times the Gaussian weight of
    the full box at the periodic image of `B`, with `θ = nonTreeContractionFactor a`. -/
theorem gaussian_blockWeight_sq_le_exp_mul_pullField [NeZero N] (hN : 3 ≤ N) (d : ℕ)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (B : Fin d → Link4D (boxHalf4D N) → ℝ) :
    ((multidimGaussZ (β • nonTreeHessMat (boxHalf4D N) a)) ^ d *
        Real.exp (-(β / 2) *
          ∑ c : Fin d, quadFormMat (schurCoarseMat (boxHalf4D N) a) (B c))) ^ 2 ≤
      Real.exp (784 * (d : ℝ) * (N : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ N /
          (1 - nonTreeContractionFactor a)) *
        ((multidimGaussZ (β • nonTreeHessMat (boxFull4D N) a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d,
              quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (B c)))) := by
  obtain ⟨hZh, hZf, hlog⟩ :=
    multicomp_doubled_cover_gaussZ_log_ratio_le (L_c := N) hN d ha hβ
  exact sq_mul_exp_le_of_abs_log_le hZh hZf hlog
    (exp_sum_schur_sq_le_exp_sum_schur_pullField ha hβ.le B)

/-! ## Section 5. The mean over the two sheets -/

/-- A step of a site along an axis is the addition of the unit of that axis. -/
theorem shiftSite4D_eq_add_single_pi {M : Fin 4 → ℕ} (y : Site4D M) (ν : Fin 4) :
    shiftSite4D y ν = y + Pi.single ν 1 := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D]
  · unfold shiftSite4D
    rw [Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- Two sites have the same step along an axis exactly when they are equal. -/
theorem shiftSite4D_eq_iff {M : Fin 4 → ℕ} (x y : Site4D M) (ν : Fin 4) :
    shiftSite4D x ν = shiftSite4D y ν ↔ x = y := by
  rw [shiftSite4D_eq_add_single_pi, shiftSite4D_eq_add_single_pi]
  exact add_left_inj _

/-- The mean of a function of the sites of the full box over the two sites above a site of the
    half box. -/
def fibMean [NeZero N] (f : Site4D (boxFull4D N) → ℝ) (y : Site4D (boxHalf4D N)) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Site4D (boxFull4D N), if coverSite4D x = y then f x else 0

/-- The mean over the two sheets, through the two lifts of the site. -/
theorem fibMean_eq_sheets [NeZero N] (f : Site4D (boxFull4D N) → ℝ)
    (y : Site4D (boxHalf4D N)) :
    fibMean f y =
      (f (sheetSiteEquiv N (false, y)) + f (sheetSiteEquiv N (true, y))) / 2 := by
  unfold fibMean
  rw [← Equiv.sum_comp (sheetSiteEquiv N)
    (fun x : Site4D (boxFull4D N) ↦ if coverSite4D x = y then f x else 0)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [coverSite4D_sheetSiteEquiv, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The mean of the zero function. -/
theorem fibMean_zero [NeZero N] (y : Site4D (boxHalf4D N)) :
    fibMean (fun _ : Site4D (boxFull4D N) ↦ (0 : ℝ)) y = 0 := by
  rw [fibMean_eq_sheets]
  norm_num

/-- The mean of a sum over a finite set is the sum of the means. -/
theorem fibMean_sum [NeZero N] {ι : Type*} (s : Finset ι)
    (f : ι → Site4D (boxFull4D N) → ℝ) (y : Site4D (boxHalf4D N)) :
    fibMean (fun x ↦ ∑ i ∈ s, f i x) y = ∑ i ∈ s, fibMean (f i) y := by
  simp only [fibMean_eq_sheets]
  rw [← Finset.sum_add_distrib, Finset.sum_div]

/-- The square of the mean is at most the mean of the square. -/
theorem sq_fibMean_le [NeZero N] (f : Site4D (boxFull4D N) → ℝ) (y : Site4D (boxHalf4D N)) :
    (fibMean f y) ^ 2 ≤ fibMean (fun x ↦ (f x) ^ 2) y := by
  rw [fibMean_eq_sheets, fibMean_eq_sheets]
  nlinarith [sq_nonneg (f (sheetSiteEquiv N (false, y)) - f (sheetSiteEquiv N (true, y)))]

/-- The sum of the means over the half box is half the sum over the full box. -/
theorem sum_fibMean [NeZero N] (g : Site4D (boxFull4D N) → ℝ) :
    (∑ y : Site4D (boxHalf4D N), fibMean g y) =
      (1 / 2 : ℝ) * ∑ x : Site4D (boxFull4D N), g x := by
  simp only [fibMean_eq_sheets]
  rw [← Equiv.sum_comp (sheetSiteEquiv N) g, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- The mean at a stepped site is the mean of the stepped function. -/
theorem fibMean_shift [NeZero N] (f : Site4D (boxFull4D N) → ℝ) (y : Site4D (boxHalf4D N))
    (ν : Fin 4) :
    fibMean f (shiftSite4D y ν) = fibMean (fun x ↦ f (shiftSite4D x ν)) y := by
  have hsh : ∀ x : Site4D (boxFull4D N),
      (Equiv.addRight (Pi.single ν 1 : Site4D (boxFull4D N))) x = shiftSite4D x ν := by
    intro x
    rw [shiftSite4D_eq_add_single_pi]
    rfl
  unfold fibMean
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (Pi.single ν 1 : Site4D (boxFull4D N)))
    (fun x : Site4D (boxFull4D N) ↦ if coverSite4D x = shiftSite4D y ν then f x else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [hsh x, coverSite4D_shiftSite4D, shiftSite4D_eq_iff]

/-- The mean over the two sheets of a fluctuation of the full box: a fluctuation of the half
    box. -/
def meanFluct [NeZero N] (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ) :
    Site4D (boxHalf4D N) × CellNonTreeIdx → ℝ :=
  fun i ↦ fibMean (fun x ↦ φ (x, i.2)) i.1

/-- The cell value of the mean is the mean of the cell values. -/
theorem cellVal_meanFluct [NeZero N] (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ)
    (y : Site4D (boxHalf4D N)) (ξ : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (meanFluct φ) y ξ ρ = fibMean (fun x ↦ cellVal φ x ξ ρ) y := by
  unfold cellVal
  by_cases h : isCellTreeLink (ξ, ρ) = false
  · simp only [dite_eq_left h]
    rfl
  · simp only [dite_eq_right h]
    exact (fibMean_zero y).symm

/-- The cell value of the mean after the step of a cell. -/
theorem cellVal_meanFluct_shiftCell [NeZero N]
    (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ) (y : Site4D (boxHalf4D N))
    (ξ : Fin 4 → Bool) (ν : Fin 4) (ξ' : Fin 4 → Bool) (ρ : Fin 4) :
    cellVal (meanFluct φ) (shiftCellSite y ξ ν) ξ' ρ =
      fibMean (fun x ↦ cellVal φ (shiftCellSite x ξ ν) ξ' ρ) y := by
  unfold shiftCellSite
  cases ξ ν with
  | false => exact cellVal_meanFluct φ y ξ' ρ
  | true =>
    exact (cellVal_meanFluct φ (shiftSite4D y ν) ξ' ρ).trans
      (fibMean_shift (fun x ↦ cellVal φ x ξ' ρ) y ν)

/-- The curl of a fine plaquette of the mean is the mean of the curls. -/
theorem cellPlaqCurl_meanFluct [NeZero N] (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ)
    (y : Site4D (boxHalf4D N)) (ξ : Fin 4 → Bool) (μ ν : Fin 4) :
    cellPlaqCurl (meanFluct φ) y ξ μ ν = fibMean (fun x ↦ cellPlaqCurl φ x ξ μ ν) y := by
  unfold cellPlaqCurl
  rw [cellVal_meanFluct_shiftCell φ y ξ μ, cellVal_meanFluct_shiftCell φ y ξ ν,
    cellVal_meanFluct φ y ξ μ, cellVal_meanFluct φ y ξ ν]
  simp only [fibMean_eq_sheets]
  ring

/-- The transverse path sum of the mean is the mean of the transverse path sums. -/
theorem cellFwdTrans_meanFluct [NeZero N] (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ)
    (y : Site4D (boxHalf4D N)) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans (meanFluct φ) y η σ = fibMean (fun x ↦ cellFwdTrans φ x η σ) y := by
  unfold cellFwdTrans
  simp only [cellVal_meanFluct, fibMean_eq_sheets]
  cases η (σ 0) <;> cases η (σ 1) <;> cases η (σ 2) <;> cases η (σ 3) <;>
    simp only [Bool.cond_true, Bool.cond_false] <;> ring

/-- The transverse path sum of the mean at a stepped site. -/
theorem cellFwdTrans_meanFluct_shift [NeZero N]
    (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ) (y : Site4D (boxHalf4D N)) (ν : Fin 4)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellFwdTrans (meanFluct φ) (shiftSite4D y ν) η σ =
      fibMean (fun x ↦ cellFwdTrans φ (shiftSite4D x ν) η σ) y :=
  (cellFwdTrans_meanFluct φ (shiftSite4D y ν) η σ).trans
    (fibMean_shift (fun x ↦ cellFwdTrans φ x η σ) y ν)

/-- A stapled path of the mean is the mean of the stapled paths. -/
theorem cellStapledPath_meanFluct [NeZero N] (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ)
    (y : Site4D (boxHalf4D N)) (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    cellStapledPath (meanFluct φ) (y, μ) η σ =
      fibMean (fun x ↦ cellStapledPath φ (x, μ) η σ) y := by
  unfold cellStapledPath
  dsimp only
  rw [cellFwdTrans_meanFluct_shift φ y μ η σ, cellFwdTrans_meanFluct φ y η σ,
    cellVal_meanFluct φ y η μ, cellVal_meanFluct φ y (Function.update η μ true) μ]
  simp only [fibMean_eq_sheets]
  ring

/-- The stapled average of a coarse link of the mean is the mean of the stapled averages. -/
theorem cellStapledAvg_meanFluct [NeZero N] (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ)
    (y : Site4D (boxHalf4D N)) (μ : Fin 4) :
    cellStapledAvg (meanFluct φ) (y, μ) = fibMean (fun x ↦ cellStapledAvg φ (x, μ)) y := by
  unfold cellStapledAvg
  dsimp only
  simp only [cellStapledPath_meanFluct, fibMean_eq_sheets, ← Finset.sum_div,
    Finset.sum_add_distrib]
  ring

/-- The mean over the two sheets of a real coarse field of the full box: a field of the half
    box. -/
def meanField [NeZero N] (B' : Link4D (boxFull4D N) → ℝ) : Link4D (boxHalf4D N) → ℝ :=
  fun ℓ ↦ fibMean (fun x ↦ B' (x, ℓ.2)) ℓ.1

/-- The mean of a function that factors through the cover is the function. -/
theorem fibMean_cover [NeZero N] (g : Site4D (boxHalf4D N) → ℝ) (y : Site4D (boxHalf4D N)) :
    fibMean (fun x : Site4D (boxFull4D N) ↦ g (coverSite4D x)) y = g y := by
  rw [fibMean_eq_sheets]
  simp only [coverSite4D_sheetSiteEquiv]
  ring

/-- The mean over the two sheets of the periodic image of a field is the field. -/
theorem meanField_pullField [NeZero N] (B : Link4D (boxHalf4D N) → ℝ) :
    meanField (pullField B) = B := by
  funext ℓ
  obtain ⟨y, μ⟩ := ℓ
  exact fibMean_cover (fun y' ↦ B (y', μ)) y

/-! ## Section 6. The joint quadratic action at the mean, and the Schur form from below -/

/-- Twice the sum of the squared curls of the mean is at most the sum of the squared curls. -/
theorem two_mul_sum_sq_cellPlaqCurl_meanFluct_le [NeZero N]
    (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ) :
    2 * (∑ y : Site4D (boxHalf4D N), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (meanFluct φ) y ξ pq.1.1 pq.1.2) ^ 2) ≤
      ∑ x : Site4D (boxFull4D N), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2 := by
  have hy : ∀ y : Site4D (boxHalf4D N),
      (∑ ξ : Fin 4 → Bool, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (meanFluct φ) y ξ pq.1.1 pq.1.2) ^ 2) ≤
        fibMean (fun x ↦ ∑ ξ : Fin 4 → Bool,
          ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
            (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) y := by
    intro y
    rw [fibMean_sum]
    refine Finset.sum_le_sum fun ξ _ ↦ ?_
    rw [fibMean_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    rw [cellPlaqCurl_meanFluct]
    exact sq_fibMean_le _ y
  have h : (∑ y : Site4D (boxHalf4D N), ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl (meanFluct φ) y ξ pq.1.1 pq.1.2) ^ 2) ≤
      ∑ y : Site4D (boxHalf4D N), fibMean (fun x ↦ ∑ ξ : Fin 4 → Bool,
        ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          (cellPlaqCurl φ x ξ pq.1.1 pq.1.2) ^ 2) y :=
    Finset.sum_le_sum fun y _ ↦ hy y
  rw [sum_fibMean] at h
  linarith

/-- Twice the sum of the squared departures of the mean of a field from the stapled averages
    of the mean of a fluctuation is at most the same sum on the full box. -/
theorem two_mul_sum_sq_sub_cellStapledAvg_meanFluct_le [NeZero N]
    (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ) (B' : Link4D (boxFull4D N) → ℝ) :
    2 * (∑ ℓ : Link4D (boxHalf4D N),
        (meanField B' ℓ - cellStapledAvg (meanFluct φ) ℓ) ^ 2) ≤
      ∑ ℓ : Link4D (boxFull4D N), (B' ℓ - cellStapledAvg φ ℓ) ^ 2 := by
  have hpt : ∀ (y : Site4D (boxHalf4D N)) (μ : Fin 4),
      meanField B' (y, μ) - cellStapledAvg (meanFluct φ) (y, μ) =
        fibMean (fun x ↦ B' (x, μ) - cellStapledAvg φ (x, μ)) y := by
    intro y μ
    rw [cellStapledAvg_meanFluct]
    simp only [meanField, fibMean_eq_sheets]
    ring
  have hy : ∀ y : Site4D (boxHalf4D N),
      (∑ μ : Fin 4, (meanField B' (y, μ) - cellStapledAvg (meanFluct φ) (y, μ)) ^ 2) ≤
        fibMean (fun x ↦ ∑ μ : Fin 4, (B' (x, μ) - cellStapledAvg φ (x, μ)) ^ 2) y := by
    intro y
    rw [fibMean_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    rw [hpt y μ]
    exact sq_fibMean_le _ y
  have h : (∑ y : Site4D (boxHalf4D N),
        ∑ μ : Fin 4, (meanField B' (y, μ) - cellStapledAvg (meanFluct φ) (y, μ)) ^ 2) ≤
      ∑ y : Site4D (boxHalf4D N), fibMean (fun x ↦ ∑ μ : Fin 4,
        (B' (x, μ) - cellStapledAvg φ (x, μ)) ^ 2) y :=
    Finset.sum_le_sum fun y _ ↦ hy y
  rw [sum_fibMean] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  linarith

/-- **Twice the joint quadratic action of the half box at the means over the two sheets of a
    fluctuation and of a field of the full box is at most the joint quadratic action of the
    full box.** -/
theorem two_mul_jointIntraBlockQuad_meanFluct_le [NeZero N] {a : ℝ} (ha : 0 ≤ a)
    (φ : Site4D (boxFull4D N) × CellNonTreeIdx → ℝ) (B' : Link4D (boxFull4D N) → ℝ) :
    2 * jointIntraBlockQuad (boxHalf4D N) a (meanFluct φ) (meanField B') ≤
      jointIntraBlockQuad (boxFull4D N) a φ B' := by
  unfold jointIntraBlockQuad
  have h1 := two_mul_sum_sq_cellPlaqCurl_meanFluct_le φ
  have h2 := mul_le_mul_of_nonneg_left
    (two_mul_sum_sq_sub_cellStapledAvg_meanFluct_le φ B') ha
  nlinarith [h1, h2]

/-- **Twice the Schur form of the half box at the mean of a field over the two sheets is at
    most the Schur form of the full box at the field**, at every field of the full box: the
    mean over the two sheets of the saddle of the full box is a fluctuation of the half box. -/
theorem two_mul_quadFormMat_schurCoarseMat_meanField_le [NeZero N] {a : ℝ} (ha : 0 < a)
    (B' : Link4D (boxFull4D N) → ℝ) :
    2 * quadFormMat (schurCoarseMat (boxHalf4D N) a) (meanField B') ≤
      quadFormMat (schurCoarseMat (boxFull4D N) a) B' := by
  obtain ⟨-, -, -, hmin_f⟩ :=
    jointIntraBlockQuad_complete_square_and_min (Nc := boxFull4D N) ha
  obtain ⟨-, -, -, hmin_h⟩ :=
    jointIntraBlockQuad_complete_square_and_min (Nc := boxHalf4D N) ha
  have h1 := ((hmin_f (schurSaddle (boxFull4D N) a B') B').2).mpr rfl
  have h2 := two_mul_jointIntraBlockQuad_meanFluct_le ha.le
    (schurSaddle (boxFull4D N) a B') B'
  have h3 := (hmin_h (meanFluct (schurSaddle (boxFull4D N) a B')) (meanField B')).1
  linarith

/-- Twice the Schur form of the half box is at most the Schur form of the full box at the
    periodic image. -/
theorem two_mul_quadFormMat_schurCoarseMat_le_pullField [NeZero N] {a : ℝ} (ha : 0 < a)
    (B : Link4D (boxHalf4D N) → ℝ) :
    2 * quadFormMat (schurCoarseMat (boxHalf4D N) a) B ≤
      quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField B) := by
  have h := two_mul_quadFormMat_schurCoarseMat_meanField_le ha (pullField B)
  rwa [meanField_pullField] at h

/-- **The Schur form of the full box at the periodic image of a field of the half box is
    exactly twice the Schur form of the half box.** -/
theorem quadFormMat_schurCoarseMat_pullField [NeZero N] {a : ℝ} (ha : 0 < a)
    (B : Link4D (boxHalf4D N) → ℝ) :
    quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField B) =
      2 * quadFormMat (schurCoarseMat (boxHalf4D N) a) B :=
  le_antisymm (quadFormMat_schurCoarseMat_pullField_le ha B)
    (two_mul_quadFormMat_schurCoarseMat_le_pullField ha B)

/-- **The tree-level weight of the full box at the periodic image is the square of the
    tree-level weight of the half box**, at every `β`. -/
theorem exp_schur_pullField_eq_sq [NeZero N] {a : ℝ} (ha : 0 < a) (β : ℝ)
    (B : Link4D (boxHalf4D N) → ℝ) :
    Real.exp (-(β / 2) * quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField B)) =
      Real.exp (-(β / 2) * quadFormMat (schurCoarseMat (boxHalf4D N) a) B) ^ 2 := by
  rw [quadFormMat_schurCoarseMat_pullField ha B, sq, ← Real.exp_add]
  congr 1
  ring

/-- **The periodic image of the mean over the two sheets has the smaller Schur form**: among
    the fields of the full box with one mean over the two sheets, the periodic one has the
    least tree-level action. -/
theorem quadFormMat_schurCoarseMat_pullField_meanField_le [NeZero N] {a : ℝ} (ha : 0 < a)
    (B' : Link4D (boxFull4D N) → ℝ) :
    quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (meanField B')) ≤
      quadFormMat (schurCoarseMat (boxFull4D N) a) B' := by
  rw [quadFormMat_schurCoarseMat_pullField ha (meanField B')]
  exact two_mul_quadFormMat_schurCoarseMat_meanField_le ha B'

/-- **The tree-level weight of the full box at any field is at most the square of the
    tree-level weight of the half box at the mean of the field over the two sheets**, for
    `β ≥ 0`. -/
theorem exp_schur_le_exp_schur_meanField_sq [NeZero N] {a : ℝ} (ha : 0 < a) {β : ℝ}
    (hβ : 0 ≤ β) (B' : Link4D (boxFull4D N) → ℝ) :
    Real.exp (-(β / 2) * quadFormMat (schurCoarseMat (boxFull4D N) a) B') ≤
      Real.exp (-(β / 2) * quadFormMat (schurCoarseMat (boxHalf4D N) a) (meanField B')) ^ 2 := by
  rw [sq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (two_mul_quadFormMat_schurCoarseMat_meanField_le ha B')
    (by linarith : (0 : ℝ) ≤ β / 2)
  linarith

/-- The quadratic form of a matrix at a sum of two vectors. -/
theorem quadFormMat_add {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    quadFormMat M (u + v) = quadFormMat M u + quadFormMat M v +
      ((∑ i : ι, ∑ j : ι, u i * M i j * v j) + ∑ i : ι, ∑ j : ι, v i * M i j * u j) := by
  unfold quadFormMat
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The bilinear form of a symmetric real matrix does not depend on the order of the two
    vectors. -/
theorem sum_mul_mul_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (u v : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, v i * M i j * u j) = ∑ i : ι, ∑ j : ι, u i * M i j * v j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : M j i = M i j := by
    have h0 := hM.apply i j
    simpa using h0
  rw [h]
  ring

/-- **The bilinear Schur form of the full box at two periodic images is twice the bilinear
    Schur form of the half box**: the Schur matrix of the half box is the Schur matrix of the
    full box summed over the lifts of its two links. -/
theorem sum_pullField_schurCoarseMat_pullField [NeZero N] {a : ℝ} (ha : 0 < a)
    (B₁ B₂ : Link4D (boxHalf4D N) → ℝ) :
    (∑ i : Link4D (boxFull4D N), ∑ j : Link4D (boxFull4D N),
        pullField B₁ i * schurCoarseMat (boxFull4D N) a i j * pullField B₂ j) =
      2 * ∑ i : Link4D (boxHalf4D N), ∑ j : Link4D (boxHalf4D N),
        B₁ i * schurCoarseMat (boxHalf4D N) a i j * B₂ j := by
  obtain ⟨hHf, -, -, -⟩ :=
    jointIntraBlockQuad_complete_square_and_min (Nc := boxFull4D N) ha
  obtain ⟨hHh, -, -, -⟩ :=
    jointIntraBlockQuad_complete_square_and_min (Nc := boxHalf4D N) ha
  have hadd : pullField (B₁ + B₂) = pullField B₁ + pullField B₂ := by
    funext ℓ
    rfl
  have h1 := quadFormMat_schurCoarseMat_pullField ha (B₁ + B₂)
  rw [hadd, quadFormMat_add, quadFormMat_add, quadFormMat_schurCoarseMat_pullField ha B₁,
    quadFormMat_schurCoarseMat_pullField ha B₂,
    sum_mul_mul_symm hHf (pullField B₁) (pullField B₂), sum_mul_mul_symm hHh B₁ B₂] at h1
  linarith

/-! ## Section 7. The Gaussian weight of the block step at the periodic image, on both sides -/

/-- Two totals with `|2 log Z_h - log Z_f| ≤ η` and exponents with `y = 2 x`:
    `|2 log (Z_h exp x) - log (Z_f exp y)| ≤ η`. -/
theorem abs_two_mul_log_mul_exp_sub_le {Zh Zf η x y : ℝ} (hZh : 0 < Zh) (hZf : 0 < Zf)
    (hlog : |2 * Real.log Zh - Real.log Zf| ≤ η) (hxy : y = 2 * x) :
    |2 * Real.log (Zh * Real.exp x) - Real.log (Zf * Real.exp y)| ≤ η := by
  rw [Real.log_mul hZh.ne' (Real.exp_pos x).ne', Real.log_mul hZf.ne' (Real.exp_pos y).ne',
    Real.log_exp, Real.log_exp, hxy]
  have heq : 2 * (Real.log Zh + x) - (Real.log Zf + 2 * x) =
      2 * Real.log Zh - Real.log Zf := by ring
  rw [heq]
  exact hlog

/-- Two positive weights with `|2 log W_h - log W_f| ≤ η`: `W_f ≤ exp η * W_h ^ 2`. -/
theorem le_exp_mul_sq_of_abs_log_le {Wh Wf η : ℝ} (hWh : 0 < Wh) (hWf : 0 < Wf)
    (h : |2 * Real.log Wh - Real.log Wf| ≤ η) : Wf ≤ Real.exp η * Wh ^ 2 := by
  have h1 : Real.log Wf ≤ η + Real.log (Wh ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith [(abs_le.mp h).1]
  have h2 := Real.exp_le_exp.mpr h1
  rwa [Real.exp_log hWf, Real.exp_add, Real.exp_log (pow_pos hWh 2)] at h2

/-- **The Gaussian weight of the block step doubles at the periodic image, on both sides.**
    For a side `N ≥ 3`, `d` real components, `a > 0` and `β > 0`, twice the logarithm of the
    Gaussian weight of the half box at `B` and the logarithm of the Gaussian weight of the full
    box at the periodic image of `B` differ by at most `784 d N³ θ^N / (1 - θ)`,
    `θ = nonTreeContractionFactor a`, at every field `B`. -/
theorem abs_two_mul_log_gaussian_blockWeight_sub_log_pullField_le [NeZero N] (hN : 3 ≤ N)
    (d : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (B : Fin d → Link4D (boxHalf4D N) → ℝ) :
    |2 * Real.log ((multidimGaussZ (β • nonTreeHessMat (boxHalf4D N) a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d, quadFormMat (schurCoarseMat (boxHalf4D N) a) (B c))) -
        Real.log ((multidimGaussZ (β • nonTreeHessMat (boxFull4D N) a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d,
              quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (B c))))| ≤
      784 * (d : ℝ) * (N : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ N /
        (1 - nonTreeContractionFactor a) := by
  obtain ⟨hZh, hZf, hlog⟩ :=
    multicomp_doubled_cover_gaussZ_log_ratio_le (L_c := N) hN d ha hβ
  have hsum : (∑ c : Fin d,
        quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (B c))) =
      2 * ∑ c : Fin d, quadFormMat (schurCoarseMat (boxHalf4D N) a) (B c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ quadFormMat_schurCoarseMat_pullField ha (B c)
  refine abs_two_mul_log_mul_exp_sub_le hZh hZf hlog ?_
  rw [hsum]
  ring

/-- **The doubling of the Gaussian weight of the block step at the periodic image, from
    below.** Under the hypotheses of the two-sided statement the Gaussian weight of the full
    box at the periodic image of `B` is at most `exp (784 d N³ θ^N / (1 - θ))` times the square
    of the Gaussian weight of the half box at `B`. -/
theorem gaussian_blockWeight_pullField_le_exp_mul_sq [NeZero N] (hN : 3 ≤ N) (d : ℕ)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (B : Fin d → Link4D (boxHalf4D N) → ℝ) :
    (multidimGaussZ (β • nonTreeHessMat (boxFull4D N) a)) ^ d *
        Real.exp (-(β / 2) *
          ∑ c : Fin d,
            quadFormMat (schurCoarseMat (boxFull4D N) a) (pullField (B c))) ≤
      Real.exp (784 * (d : ℝ) * (N : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ N /
          (1 - nonTreeContractionFactor a)) *
        ((multidimGaussZ (β • nonTreeHessMat (boxHalf4D N) a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d, quadFormMat (schurCoarseMat (boxHalf4D N) a) (B c))) ^ 2 := by
  obtain ⟨hZh, hZf, -⟩ :=
    multicomp_doubled_cover_gaussZ_log_ratio_le (L_c := N) hN d ha hβ
  exact le_exp_mul_sq_of_abs_log_le (mul_pos hZh (Real.exp_pos _))
    (mul_pos hZf (Real.exp_pos _))
    (abs_two_mul_log_gaussian_blockWeight_sub_log_pullField_le hN d ha hβ B)

/-- Two totals with `|2 log Z_h - log Z_f| ≤ η` and two weights with `exp y ≤ exp x ^ 2`:
    `Z_f exp y ≤ exp η (Z_h exp x) ^ 2`. -/
theorem mul_exp_le_exp_mul_sq_of_abs_log_le {Zh Zf η x y : ℝ} (hZh : 0 < Zh) (hZf : 0 < Zf)
    (hlog : |2 * Real.log Zh - Real.log Zf| ≤ η) (hxy : Real.exp y ≤ Real.exp x ^ 2) :
    Zf * Real.exp y ≤ Real.exp η * (Zh * Real.exp x) ^ 2 := by
  have h3 : Zf ≤ Real.exp η * Zh ^ 2 := le_exp_mul_sq_of_abs_log_le hZh hZf hlog
  calc Zf * Real.exp y ≤ (Real.exp η * Zh ^ 2) * Real.exp x ^ 2 :=
        mul_le_mul h3 hxy (Real.exp_pos y).le (mul_nonneg (Real.exp_pos η).le (sq_nonneg Zh))
    _ = Real.exp η * (Zh * Real.exp x) ^ 2 := by ring

/-- **The Gaussian weight of the full box at any field is at most the square of the Gaussian
    weight of the half box at the mean of the field over the two sheets**, up to the factor
    `exp (784 d N³ θ^N / (1 - θ))`: for a side `N ≥ 3`, `d` real components, `a > 0`,
    `β > 0` and every field `B'` of the full box. -/
theorem gaussian_blockWeight_le_exp_mul_meanField_sq [NeZero N] (hN : 3 ≤ N) (d : ℕ)
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (B' : Fin d → Link4D (boxFull4D N) → ℝ) :
    (multidimGaussZ (β • nonTreeHessMat (boxFull4D N) a)) ^ d *
        Real.exp (-(β / 2) *
          ∑ c : Fin d, quadFormMat (schurCoarseMat (boxFull4D N) a) (B' c)) ≤
      Real.exp (784 * (d : ℝ) * (N : ℝ) ^ 3 * (nonTreeContractionFactor a) ^ N /
          (1 - nonTreeContractionFactor a)) *
        ((multidimGaussZ (β • nonTreeHessMat (boxHalf4D N) a)) ^ d *
          Real.exp (-(β / 2) *
            ∑ c : Fin d,
              quadFormMat (schurCoarseMat (boxHalf4D N) a) (meanField (B' c)))) ^ 2 := by
  obtain ⟨hZh, hZf, hlog⟩ :=
    multicomp_doubled_cover_gaussZ_log_ratio_le (L_c := N) hN d ha hβ
  refine mul_exp_le_exp_mul_sq_of_abs_log_le hZh hZf hlog ?_
  rw [sq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum : 2 * ∑ c : Fin d,
        quadFormMat (schurCoarseMat (boxHalf4D N) a) (meanField (B' c)) ≤
      ∑ c : Fin d, quadFormMat (schurCoarseMat (boxFull4D N) a) (B' c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦
      two_mul_quadFormMat_schurCoarseMat_meanField_le ha (B' c)
  have h := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ β / 2)
  linarith

end

end Aperanton.SchurFormOfTheBlockStepAtThePeriodicImageOfAHalfBoxField4D
