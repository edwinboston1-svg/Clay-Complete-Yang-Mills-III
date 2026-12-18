/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D
import Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D

/-!
# A Gaussian weight on two copies of the coordinates, and the partition functions and connected
# coefficients of the blocks carried to one of the copies

Namespace `Aperanton.GaussianBlocksCarriedToACopyOfTheCoordinates4D`.

`e : I ⊕ I ≃ I'` presents the coordinates `I'` as two copies of the coordinates `I`. A function
of the part of a vector on the first copy, integrated against the weight of the matrix that is
`K` on the first copy and the identity on the second, is the integral of the function against
the weight of `K` times the normalisation. So the partition function of a set of blocks of a
system on `I'`, whose coordinates lie in the first copy and whose factors and entries of the
form are those of a system on `I`, is the partition function of the corresponding blocks of the
system on `I`; and the connected coefficients are equal.

## The statements
* `quadFormMat_copyMat`: the form of `copyMat e K` at `w` is the form of `K` at the part of `w`
  on the first copy plus the sum of the squares of the part on the second.
* `integral_copyMat`: `∫ F (pull₀ e w) exp (-(1/2) q_{copyMat e K} w) dw` is
  `(∫ F v exp (-(1/2) q_K v) dv) * gaussNorm I`; `gaussNorm_copy`: `gaussNorm I' = gaussNorm I ^ 2`.
* `partFn_image_of_copy`: `partFn blk' g' H' (Y.image s) = partFn blk g H Y` for an injective map
  `s` of the blocks, when the blocks of the first copy are carried by `s`, the blocks of the
  second copy lie outside `Y.image s`, and the factors and the entries of the form on the blocks
  of `Y` are carried.
* `conn_partRatio_image_of_copy`: under the same hypotheses on a set `X`,
  `conn (partRatio blk' g' H') (X.image s) = conn (partRatio blk g H) X`.
* `abs_log_partFn_sub_two_mul_log_partFn_le`: the comparison of root
  `ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D` for the partition functions of
  two systems of blocks whose single blocks correspond two to one.
-/

set_option autoImplicit false

namespace Aperanton.GaussianBlocksCarriedToACopyOfTheCoordinates4D

open MeasureTheory
open scoped BigOperators
open Aperanton.BalabanMultiscaleDescent4D (quadFormMat)
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D
open Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D
open Aperanton.GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D
open Aperanton.GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D
open Aperanton.GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D

noncomputable section

/-! ## Section 1. Two copies of the coordinates -/

section Copies

variable {I I' : Type*}

/-- The part of a vector on the first copy. -/
def pull₀ (e : I ⊕ I ≃ I') (w : I' → ℝ) : I → ℝ := fun i ↦ w (e (Sum.inl i))

/-- The part of a vector on the second copy. -/
def pull₁ (e : I ⊕ I ≃ I') (w : I' → ℝ) : I → ℝ := fun i ↦ w (e (Sum.inr i))

/-- The matrix on two copies of the coordinates: `K` on the first copy, the identity on the
    second, and no entry between the two. -/
def copyMat [DecidableEq I] (e : I ⊕ I ≃ I') (K : Matrix I I ℝ) : Matrix I' I' ℝ := fun a b ↦
  Sum.elim
    (fun i ↦ Sum.elim (fun j ↦ K i j) (fun _ ↦ (0 : ℝ)) (e.symm b))
    (fun i ↦ Sum.elim (fun _ ↦ (0 : ℝ)) (fun j ↦ if i = j then (1 : ℝ) else 0) (e.symm b))
    (e.symm a)

theorem copyMat_inl_inl [DecidableEq I] (e : I ⊕ I ≃ I') (K : Matrix I I ℝ) (i j : I) :
    copyMat e K (e (Sum.inl i)) (e (Sum.inl j)) = K i j := by
  unfold copyMat
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem copyMat_inl_inr [DecidableEq I] (e : I ⊕ I ≃ I') (K : Matrix I I ℝ) (i j : I) :
    copyMat e K (e (Sum.inl i)) (e (Sum.inr j)) = 0 := by
  unfold copyMat
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem copyMat_inr_inl [DecidableEq I] (e : I ⊕ I ≃ I') (K : Matrix I I ℝ) (i j : I) :
    copyMat e K (e (Sum.inr i)) (e (Sum.inl j)) = 0 := by
  unfold copyMat
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem copyMat_inr_inr [DecidableEq I] (e : I ⊕ I ≃ I') (K : Matrix I I ℝ) (i j : I) :
    copyMat e K (e (Sum.inr i)) (e (Sum.inr j)) = if i = j then 1 else 0 := by
  unfold copyMat
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The identity on the two copies is the identity. -/
theorem copyMat_one [DecidableEq I] [DecidableEq I'] (e : I ⊕ I ≃ I') :
    copyMat e (1 : Matrix I I ℝ) = 1 := by
  refine Matrix.ext fun a b ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  rcases x with i | i <;> rcases y with j | j
  · rw [copyMat_inl_inl, Matrix.one_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hij,
        ite_eq_right fun h ↦ hij (Sum.inl_injective (e.injective h))]
  · rw [copyMat_inl_inr, Matrix.one_apply,
      ite_eq_right fun h ↦ Sum.inl_ne_inr (e.injective h)]
  · rw [copyMat_inr_inl, Matrix.one_apply,
      ite_eq_right fun h ↦ Sum.inr_ne_inl (e.injective h)]
  · rw [copyMat_inr_inr, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hij,
        ite_eq_right fun h ↦ hij (Sum.inr_injective (e.injective h))]

/-- **The form of the matrix on two copies.** -/
theorem quadFormMat_copyMat [Fintype I] [DecidableEq I] [Fintype I'] (e : I ⊕ I ≃ I')
    (K : Matrix I I ℝ) (w : I' → ℝ) :
    quadFormMat (copyMat e K) w = quadFormMat K (pull₀ e w) + ∑ i, (pull₁ e w i) ^ 2 := by
  unfold quadFormMat
  have h1 : ∑ a : I', ∑ b : I', w a * copyMat e K a b * w b =
      ∑ x : I ⊕ I, ∑ y : I ⊕ I, w (e x) * copyMat e K (e x) (e y) * w (e y) := by
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ ↦ (Equiv.sum_comp e _).symm
  rw [h1, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, copyMat_inl_inl, copyMat_inl_inr, copyMat_inr_inl,
    copyMat_inr_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, mul_one, pow_two]
    rfl
  · intro j _ hji
    rw [ite_eq_right fun h ↦ hji h.symm, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **THE INTEGRAL AGAINST THE WEIGHT OF THE MATRIX ON TWO COPIES.** For a function `F` of the
    part of the vector on the first copy. -/
theorem integral_copyMat [Fintype I] [DecidableEq I] [Fintype I'] (e : I ⊕ I ≃ I')
    (K : Matrix I I ℝ) (F : (I → ℝ) → ℝ) :
    ∫ w : I' → ℝ, F (pull₀ e w) * Real.exp (-(1 / 2) * quadFormMat (copyMat e K) w) =
      (∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat K v)) * gaussNorm I := by
  have hA := volume_measurePreserving_piCongrLeft (fun _ : I' ↦ ℝ) e
  have hB := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : I ⊕ I ↦ ℝ)
  have hpt : ∀ p : (I → ℝ) × (I → ℝ),
      F (pull₀ e (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ ℝ)).symm p))) *
        Real.exp (-(1 / 2) * quadFormMat (copyMat e K)
          (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e
            ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ ℝ)).symm p))) =
      (F p.1 * Real.exp (-(1 / 2) * quadFormMat K p.1)) *
        Real.exp (-(1 / 2) * quadFormMat (1 : Matrix I I ℝ) p.2) := by
    intro p
    have h0 : pull₀ e (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ ℝ)).symm p)) = p.1 := by
      funext i
      unfold pull₀
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    have h1 : pull₁ e (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ ℝ)).symm p)) = p.2 := by
      funext i
      unfold pull₁
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    rw [quadFormMat_copyMat, h0, h1, quadFormMat_one, mul_add, Real.exp_add]
    ring
  have hprod : ∫ p : (I → ℝ) × (I → ℝ),
      (F p.1 * Real.exp (-(1 / 2) * quadFormMat K p.1)) *
        Real.exp (-(1 / 2) * quadFormMat (1 : Matrix I I ℝ) p.2) =
      (∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat K v)) *
        ∫ u : I → ℝ, Real.exp (-(1 / 2) * quadFormMat (1 : Matrix I I ℝ) u) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun v : I → ℝ ↦ F v * Real.exp (-(1 / 2) * quadFormMat K v))
      (fun u : I → ℝ ↦ Real.exp (-(1 / 2) * quadFormMat (1 : Matrix I I ℝ) u))
  calc ∫ w : I' → ℝ, F (pull₀ e w) * Real.exp (-(1 / 2) * quadFormMat (copyMat e K) w)
      = ∫ z : I ⊕ I → ℝ, F (pull₀ e (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e z)) *
          Real.exp (-(1 / 2) * quadFormMat (copyMat e K)
            (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e z)) :=
        (hA.integral_comp' (fun w : I' → ℝ ↦
          F (pull₀ e w) * Real.exp (-(1 / 2) * quadFormMat (copyMat e K) w))).symm
    _ = ∫ p : (I → ℝ) × (I → ℝ),
          F (pull₀ e (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e
            ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ ℝ)).symm p))) *
          Real.exp (-(1 / 2) * quadFormMat (copyMat e K)
            (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e
              ((MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I ↦ ℝ)).symm p))) :=
        (hB.integral_comp' (fun z : I ⊕ I → ℝ ↦
          F (pull₀ e (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e z)) *
            Real.exp (-(1 / 2) * quadFormMat (copyMat e K)
              (MeasurableEquiv.piCongrLeft (fun _ : I' ↦ ℝ) e z)))).symm
    _ = ∫ p : (I → ℝ) × (I → ℝ),
          (F p.1 * Real.exp (-(1 / 2) * quadFormMat K p.1)) *
            Real.exp (-(1 / 2) * quadFormMat (1 : Matrix I I ℝ) p.2) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ v : I → ℝ, F v * Real.exp (-(1 / 2) * quadFormMat K v)) * gaussNorm I := hprod

/-- The normalisation on two copies of the coordinates is the square of the normalisation. -/
theorem gaussNorm_copy [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I ⊕ I ≃ I') : gaussNorm I' = gaussNorm I * gaussNorm I := by
  have h := integral_copyMat e (1 : Matrix I I ℝ) (fun _ ↦ (1 : ℝ))
  rw [copyMat_one] at h
  simp only [one_mul] at h
  exact h

end Copies

/-! ## Section 2. The blocks carried to the first copy -/

section Blocks

variable {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- **THE PARTITION FUNCTION OF BLOCKS CARRIED TO THE FIRST COPY.** Let `e` present `I'` as two
    copies of `I` and let `s` be an injective map of the blocks. If the block of every
    coordinate of the first copy is the image of its block, the blocks of the coordinates of
    the second copy lie outside `Y.image s`, and the factors and the entries of the form on the
    blocks of `Y` are carried, then `partFn blk' g' H' (Y.image s) = partFn blk g H Y`. -/
theorem partFn_image_of_copy (e : I ⊕ I ≃ I') {s : V → V'} (hs : Function.Injective s)
    (blk : I → V) (blk' : I' → V') (g : V → (I → ℝ) → ℝ) (g' : V' → (I' → ℝ) → ℝ)
    (H : Matrix I I ℝ) (H' : Matrix I' I' ℝ) {Y : Finset V}
    (hblk : ∀ i, blk' (e (Sum.inl i)) = s (blk i))
    (hout : ∀ i, blk' (e (Sum.inr i)) ∉ Y.image s)
    (hgc : ∀ b ∈ Y, ∀ w, g' (s b) w = g b (pull₀ e w))
    (hHc : ∀ i j, blk i ∈ Y → blk j ∈ Y → H' (e (Sum.inl i)) (e (Sum.inl j)) = H i j) :
    partFn blk' g' H' (Y.image s) = partFn blk g H Y := by
  have hN : (0 : ℝ) < gaussNorm I := gaussNorm_pos
  have hmem0 : ∀ i, e (Sum.inl i) ∈ coords blk' (Y.image s) ↔ i ∈ coords blk Y := by
    intro i
    rw [mem_coords, mem_coords, hblk, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, hsb⟩
      rw [← hs hsb]
      exact hb
    · intro hi
      exact ⟨blk i, hi, rfl⟩
  have hmem1 : ∀ i, e (Sum.inr i) ∉ coords blk' (Y.image s) := fun i hi ↦
    hout i (mem_coords.mp hi)
  have hmat : pinchId (coords blk' (Y.image s)) H' =
      copyMat e (pinchId (coords blk Y) H) := by
    refine Matrix.ext fun a b ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rcases x with i | i <;> rcases y with j | j
    · rw [copyMat_inl_inl]
      by_cases hij : i ∈ coords blk Y ∧ j ∈ coords blk Y
      · rw [pinchId_in _ _ ((hmem0 i).mpr hij.1) ((hmem0 j).mpr hij.2),
          pinchId_in _ _ hij.1 hij.2]
        exact hHc i j (mem_coords.mp hij.1) (mem_coords.mp hij.2)
      · rw [pinchId_out _ _ (fun h ↦ hij ⟨(hmem0 i).mp h.1, (hmem0 j).mp h.2⟩),
          pinchId_out _ _ hij, Matrix.one_apply, Matrix.one_apply]
        by_cases hij' : i = j
        · subst hij'
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hij',
            ite_eq_right fun h ↦ hij' (Sum.inl_injective (e.injective h))]
    · rw [copyMat_inl_inr, pinchId_out _ _ (fun h ↦ hmem1 j h.2), Matrix.one_apply,
        ite_eq_right fun h ↦ Sum.inl_ne_inr (e.injective h)]
    · rw [copyMat_inr_inl, pinchId_out _ _ (fun h ↦ hmem1 i h.1), Matrix.one_apply,
        ite_eq_right fun h ↦ Sum.inr_ne_inl (e.injective h)]
    · rw [copyMat_inr_inr, pinchId_out _ _ (fun h ↦ hmem1 i h.1), Matrix.one_apply]
      by_cases hij' : i = j
      · subst hij'
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hij',
          ite_eq_right fun h ↦ hij' (Sum.inr_injective (e.injective h))]
  have hfac : ∀ w : I' → ℝ, ∏ b' ∈ Y.image s, g' b' w = ∏ b ∈ Y, g b (pull₀ e w) := by
    intro w
    rw [Finset.prod_image fun b _ b' _ h ↦ hs h]
    exact Finset.prod_congr rfl fun b hb ↦ hgc b hb w
  have hint := integral_copyMat e (pinchId (coords blk Y) H) (fun v ↦ ∏ b ∈ Y, g b v)
  unfold partFn
  simp only [hfac, hmat]
  rw [hint, gaussNorm_copy e, mul_div_mul_right _ _ hN.ne']

/-- **THE CONNECTED COEFFICIENTS OF BLOCKS CARRIED TO THE FIRST COPY.** With the hypotheses of
    `partFn_image_of_copy` on a set `X` of blocks: the connected coefficient of the ratio of
    the system on `I'` at `X.image s` is that of the system on `I` at `X`. -/
theorem conn_partRatio_image_of_copy (e : I ⊕ I ≃ I') {s : V → V'}
    (hs : Function.Injective s) (blk : I → V) (blk' : I' → V') (g : V → (I → ℝ) → ℝ)
    (g' : V' → (I' → ℝ) → ℝ) (H : Matrix I I ℝ) (H' : Matrix I' I' ℝ) {X : Finset V}
    (hblk : ∀ i, blk' (e (Sum.inl i)) = s (blk i))
    (hout : ∀ i, blk' (e (Sum.inr i)) ∉ X.image s)
    (hgc : ∀ b ∈ X, ∀ w, g' (s b) w = g b (pull₀ e w))
    (hHc : ∀ i j, blk i ∈ X → blk j ∈ X → H' (e (Sum.inl i)) (e (Sum.inl j)) = H i j) :
    conn (partRatio blk' g' H') (X.image s) = conn (partRatio blk g H) X := by
  have hpart : ∀ Y : Finset V, Y ⊆ X →
      partFn blk' g' H' (Y.image s) = partFn blk g H Y := fun Y hY ↦
    partFn_image_of_copy e hs blk blk' g g' H H' hblk
      (fun i hi ↦ hout i (Finset.image_subset_image hY hi))
      (fun b hb ↦ hgc b (hY hb)) (fun i j hi hj ↦ hHc i j (hY hi) (hY hj))
  refine conn_image hs (partRatio blk g H) (partRatio blk' g' H') fun Y hY ↦ ?_
  unfold partRatio
  rw [hpart Y hY, Finset.prod_image fun b _ b' _ h ↦ hs h]
  congr 1
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  have h1 := hpart {b} (Finset.singleton_subset_iff.mpr (hY hb))
  rwa [Finset.image_singleton] at h1

end Blocks

/-! ## Section 3. The partition functions of a system of blocks and of its double -/

section Double

variable {Ih If : Type*} [Fintype Ih] [DecidableEq Ih] [Fintype If] [DecidableEq If]
  {Vh Vf : Type*} [LinearOrder Vh] [Fintype Vh] [LinearOrder Vf] [Fintype Vf]

/-- **THE PARTITION FUNCTIONS OF A SYSTEM OF BLOCKS AND OF ITS DOUBLE.** Let the partition
    functions of all the blocks and of the single blocks of the two systems be positive, let the
    sum of the logarithms of the partition functions of the single blocks of the second system
    be twice that of the first, and let the ratios satisfy the hypotheses of
    `abs_log_sub_two_mul_log_le`. Then
    `|log (partFn_f univ) - 2 log (partFn_h univ)| ≤ |Vf| εf + 2 |Vh| εh`. -/
theorem abs_log_partFn_sub_two_mul_log_partFn_le (blkh : Ih → Vh) (gh : Vh → (Ih → ℝ) → ℝ)
    (Hh : Matrix Ih Ih ℝ) (blkf : If → Vf) (gf : Vf → (If → ℝ) → ℝ) (Hf : Matrix If If ℝ)
    (π : Vf → Vh) (G : Finset (Finset Vf)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {εh εf : ℝ}
    (hposh : 0 < partFn blkh gh Hh Finset.univ) (hposf : 0 < partFn blkf gf Hf Finset.univ)
    (hsh : ∀ b : Vh, 0 < partFn blkh gh Hh {b}) (hsf : ∀ b : Vf, 0 < partFn blkf gf Hf {b})
    (hsingle : ∑ b : Vf, Real.log (partFn blkf gf Hf {b}) =
      2 * ∑ b : Vh, Real.log (partFn blkh gh Hh {b}))
    (hcarry : ∀ Y ∈ G,
      conn (partRatio blkf gf Hf) Y = conn (partRatio blkh gh Hh) (Y.image π))
    (hcount : ∀ X : Finset Vh, conn (partRatio blkh gh Hh) X = 0 ∨
      (G.filter (fun Y ↦ Y.image π = X)).card = 2 ∨
      (n₀ ≤ X.card ∧ (G.filter (fun Y ↦ Y.image π = X)).card ≤ 2))
    (hrest : ∀ Y : Finset Vf, Y ∉ G → conn (partRatio blkf gf Hf) Y = 0 ∨ n₀ ≤ Y.card)
    (hh : ∀ b : Vh, ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ b ∈ X ∧ n₀ ≤ X.card), |conn (partRatio blkh gh Hh) X| ≤ εh)
    (hf : ∀ b : Vf, ∑ Y ∈ (Finset.univ : Finset (Finset Vf)).filter
      (fun Y ↦ b ∈ Y ∧ n₀ ≤ Y.card), |conn (partRatio blkf gf Hf) Y| ≤ εf) :
    |Real.log (partFn blkf gf Hf Finset.univ) -
        2 * Real.log (partFn blkh gh Hh Finset.univ)| ≤
      (Fintype.card Vf : ℝ) * εf + 2 * ((Fintype.card Vh : ℝ) * εh) := by
  have h := abs_log_sub_two_mul_log_le (partRatio blkh gh Hh) (partRatio blkf gf Hf) π G hn₀
    hcarry hcount hrest hh hf
  have eh : Real.log (partRatio blkh gh Hh Finset.univ) =
      Real.log (partFn blkh gh Hh Finset.univ) -
        ∑ b : Vh, Real.log (partFn blkh gh Hh {b}) := by
    unfold partRatio
    rw [Real.log_div hposh.ne' (Finset.prod_pos fun b _ ↦ hsh b).ne',
      Real.log_prod fun b _ ↦ (hsh b).ne']
  have ef : Real.log (partRatio blkf gf Hf Finset.univ) =
      Real.log (partFn blkf gf Hf Finset.univ) -
        ∑ b : Vf, Real.log (partFn blkf gf Hf {b}) := by
    unfold partRatio
    rw [Real.log_div hposf.ne' (Finset.prod_pos fun b _ ↦ hsf b).ne',
      Real.log_prod fun b _ ↦ (hsf b).ne']
  rw [eh, ef, hsingle] at h
  have e : Real.log (partFn blkf gf Hf Finset.univ) -
      2 * Real.log (partFn blkh gh Hh Finset.univ) =
      Real.log (partFn blkf gf Hf Finset.univ) -
          2 * ∑ b : Vh, Real.log (partFn blkh gh Hh {b}) -
        2 * (Real.log (partFn blkh gh Hh Finset.univ) -
          ∑ b : Vh, Real.log (partFn blkh gh Hh {b})) := by ring
  rw [e]
  exact h

end Double

end

end Aperanton.GaussianBlocksCarriedToACopyOfTheCoordinates4D
