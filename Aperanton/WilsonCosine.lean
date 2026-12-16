import Aperanton.WilsonSixPairs

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-!
# The cosine part of the curved Wilson Hessian is orthogonal to the paramagnetic part on two links of a plaquette

Namespace `Aperanton.WilsonCrossDirection`. The module imports `Aperanton.WilsonSixPairs`. The
notation is that of `WilsonSixPairs`: a periodic box `N`, a `LieSubalgebraFrame` `F` whose span
every `U e` and every `(U e)⁻¹` keep, a matrix `K` with `K i j = 0` whenever the directions of
`i` and `j` differ.

* `cos_on_two_links`: on a box with every period at least 3, the entry of `wilsonHessMatCos`
  between two different links of a plaquette `p` is `-(1 / 2)` times the inner product of the
  two transported generators, each multiplied by the adjoint of the holonomy of `p` minus one.
* `cos_para_color`: for two different links of a plaquette, the sum over the two generators of
  the product of the entries of `wilsonHessMatCos` and of `wilsonHessMatPara` is zero.
* `six_with_cos`: with
  `M = K + wilsonHessMatWeitz U F.T + wilsonHessMatCos U F.T + wilsonHessMatPara U F.T`, on each
  of the six pairs of a plaquette `p` the sum of the squares of the entries of
  `sectorOff direction M` is at least `(c_R / 4) * energy F U p`.
* `off_floor_with_cos`: with the same `M`,
  `(3 c_R / 2) ∑_p energy F U p ≤ ∑_{i, j} (sectorOff direction M i j)²`.

No sign of the product of the Weitzenböck part with the paramagnetic part is used: on the six
pairs the Weitzenböck part and `K` vanish.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.ParamagneticBlocks Aperanton.ParamagneticWholeField
open Aperanton.GeneralSimpleLieParaSplit4D
open Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D
open Aperanton.WeitzenbockSplitAndHaarJacobian4D
open Aperanton.CurlChannelOfTheBoxAndBlockForm4D
open Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D
namespace Aperanton.WilsonCrossDirection
noncomputable section
variable {N : Fin 4 → ℕ} {d m : ℕ} {c_R : ℝ}


variable [∀ μ, NeZero (N μ)]

lemma cos_on_two_links (hN : ∀ μ, 3 ≤ N μ) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) {a b : Fin 4} (hab : a ≠ b)
    (i j : Fin m) :
    wilsonHessMatCos U T (plaqLink p a, i) (plaqLink p b, j) =
      -(1/2:ℝ) * frobInner
        (plaqFrame U T p a i * ((plaquetteHolonomy4D U p).1 - 1)ᴴ)
        (plaqFrame U T p b j * ((plaquetteHolonomy4D U p).1 - 1)ᴴ) := by
  have hN2 : ∀ μ, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (hN μ)
  unfold wilsonHessMatCos
  rw [Matrix.of_apply, Finset.sum_eq_single p]
  · unfold wilsonPlaqBilinCos
    rw [covCurl_basis hN2, covCurl_basis hN2]
  · intro q _ hq
    unfold wilsonPlaqBilinCos
    by_cases ha : ∃ k, plaqLink q k = plaqLink p a
    · obtain ⟨k, hk⟩ := ha
      have hn : ∀ l, plaqLink q l ≠ plaqLink p b :=
        fun l hl ↦ hq (plaq_eq_of_two_links hN hab hk.symm hl.symm).symm
      rw [covCurl_eq_zero_of_not_link U T q hn j, Matrix.zero_mul, frobInner_symm,
        frobInner_zero_left, mul_zero]
    · rw [covCurl_eq_zero_of_not_link U T q (fun k hk ↦ ha ⟨k,hk⟩) i,
        Matrix.zero_mul, frobInner_zero_left, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ p) h

theorem cos_para_color (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (p : Plaquette4D N) {a b : Fin 4} (hab : a ≠ b) :
    ∑ i, ∑ j, wilsonHessMatCos U F.T (plaqLink p a,i) (plaqLink p b,j) *
      wilsonHessMatPara U F.T (plaqLink p a,i) (plaqLink p b,j) = 0 := by
  have hf := plaqFrame_isOrthBasisOf F U hU hUi p
  have ho := mixed_orthogonal_general F (hf a) (hf b)
    (unitarySinPart (plaquetteHolonomy4D U p).1) (((plaquetteHolonomy4D U p).1 - 1)ᴴ)
  let s : ℝ := if a < b then 1 else if b < a then -1 else 0
  have h := congrArg (fun x : ℝ ↦ -(s/4)*x) ho
  simp only [mul_zero, Finset.mul_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_) h
  have hN2 : ∀ μ, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (hN μ)
  rw [cos_on_two_links hN U F.T p hab, para_on_two_links hN U F.T p hab, para_entry hN2]
  unfold frobInner frobInnerC s
  ring

theorem six_with_cos (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (K : Matrix (Ix N m) (Ix N m) ℝ)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0)
    (p : Plaquette4D N) (k : Fin 6) :
    let M := K + wilsonHessMatWeitz U F.T + wilsonHessMatCos U F.T + wilsonHessMatPara U F.T
    c_R/4 * energy F U p ≤
      ∑ i, ∑ j, (sectorOff direction M (plaqLink p (left k),i) (plaqLink p (right k),j))^2 := by
  intro M
  let e := plaqLink p (left k)
  let f := plaqLink p (right k)
  let C (i j : Fin m) := wilsonHessMatCos U F.T (e,i) (f,j)
  let P (i j : Fin m) := wilsonHessMatPara U F.T (e,i) (f,j)
  obtain ⟨hd, hs⟩ := separate_sites (fun μ ↦ le_trans (by norm_num : 2 ≤ 3) (hN μ)) p k
  have he (i j : Fin m) : direction (e,i) ≠ direction (f,j) := hd
  have hw (i j : Fin m) : wilsonHessMatWeitz U F.T (e,i) (f,j) = 0 :=
    weitz_same_site U F.T _ _ hs
  have base := six_blocks hN F U hU hUi K hK p k
  have hcross : ∑ i, ∑ j, C i j * P i j = 0 := cos_para_color hN F U hU hUi p (distinct k)
  change (∑ i, ∑ j, (sectorOff direction _ (e,i) (f,j))^2) = _ at base
  change _ ≤ ∑ i, ∑ j, (sectorOff direction M (e,i) (f,j))^2
  simp only [M, sectorOff_apply, he, ↓reduceIte, Matrix.add_apply, fun i j ↦ hK _ _ (he i j),
    hw, zero_add] at base ⊢
  change ∑ i, ∑ j, (P i j)^2 = _ at base
  change _ ≤ ∑ i, ∑ j, (C i j + P i j)^2
  have hsquare (i j : Fin m) : (C i j + P i j)^2 = (C i j)^2 + 2*(C i j * P i j) + (P i j)^2 := by ring
  simp only [hsquare, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, base, mul_zero, add_zero]
  exact le_add_of_nonneg_left (by positivity)

theorem off_floor_with_cos (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (K : Matrix (Ix N m) (Ix N m) ℝ)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0) :
    let M := K + wilsonHessMatWeitz U F.T + wilsonHessMatCos U F.T + wilsonHessMatPara U F.T
    (3*c_R/2) * ∑ p, energy F U p ≤ ∑ i, ∑ j, (sectorOff direction M i j)^2 := by
  intro M
  let B (w : Link4D N × Link4D N) :=
    ∑ i, ∑ j, (sectorOff direction M (w.1,i) (w.2,j))^2
  have hsum : ∑ i, ∑ j, (sectorOff direction M i j)^2 = ∑ w, B w := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := B)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_congr rfl fun c _ ↦ Fintype.sum_prod_type
      (fun j : Link4D N × Fin m ↦ (sectorOff direction M (e,c) j)^2)]
    exact Finset.sum_comm
  rw [hsum]
  have hj : Set.InjOn (pair (N := N)) (↑(Finset.univ : Finset (Plaquette4D N × Fin 6))) :=
    (pair_injective hN).injOn
  calc
    _ ≤ ∑ u : Plaquette4D N × Fin 6, B (pair u) := by
      rw [Fintype.sum_prod_type (fun u : Plaquette4D N × Fin 6 ↦ B (pair u)), Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have he (k : Fin 6) : c_R/4 * energy F U p ≤ B (pair (p,k)) :=
        six_with_cos hN F U hU hUi K hK p k
      refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ he k))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact le_of_eq (by ring)
    _ = ∑ w ∈ Finset.univ.image pair, B w := (Finset.sum_image hj).symm
    _ ≤ ∑ w, B w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ ↦ by unfold B; positivity)

end
end Aperanton.WilsonCrossDirection
