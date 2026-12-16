import Aperanton.CurlChannelOfTheBoxAndBlockForm4D
import Aperanton.ParamagneticWholeFieldOfALieSubalgebraFrame4D
import Aperanton.SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

/-!
# Six ordered pairs of links of a plaquette on which the direction-preserving part and the Weitzenböck part vanish and the paramagnetic part remains

Namespace `Aperanton.WilsonCrossDirection`. The module imports roots 1363
`CurlChannelOfTheBoxAndBlockForm4D`, 1374 `ParamagneticWholeFieldOfALieSubalgebraFrame4D` and
1371 `SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D`. The box `N` is periodic. The index
set is `Ix N m = Link4D N × Fin m` (a link and a generator), and `direction i` is the direction
of the link of `i`.

* `left`, `right : Fin 6 → Fin 4`: six ordered pairs of positions among the four links of a
  plaquette, `(0, 1)`, `(1, 0)`, `(1, 2)`, `(2, 1)`, `(2, 3)`, `(3, 2)`; `distinct`,
  `unique_pair`, `position_separation`.
* `separate_sites`: on a box with every period at least 2, the two links of each of the six
  pairs have different directions and different base sites.
* `pair`, `pair_injective`: on a box with every period at least 3, the map from a plaquette and
  one of the six pairs to the two links is injective.
* `weitz_same_site`: the entry of `wilsonHessMatWeitz` between two links with different base
  sites is zero.
* `para_on_two_links`: on a box with every period at least 3, the entry of `wilsonHessMatPara`
  between two different links of a plaquette is the paramagnetic form of that plaquette alone.
* `energy F U p`: the squared norm of the part of the sine part of the holonomy of `p` along the
  generators of the frame `F`.
* `six_blocks`: for a `LieSubalgebraFrame` `F` whose span every `U e` and every `(U e)⁻¹` keep, a
  matrix `K` with `K i j = 0` whenever the directions of `i` and `j` differ, and
  `M = K + wilsonHessMatWeitz U F.T + wilsonHessMatPara U F.T`: on each of the six pairs of a
  plaquette `p` the sum of the squares of the entries of `sectorOff direction M` is
  `(c_R / 4) * energy F U p`.
* `off_floor`: under the same hypotheses,
  `(3 c_R / 2) ∑_p energy F U p ≤ ∑_{i, j} (sectorOff direction M i j)²`.
* `determinant_gain`: for a symmetric such `K`, with `D = sectorDiag direction M`: FROM
  `a ≤ D ≤ b` as quadratic forms (`a, b > 0`) and `α D ≤ M ≤ κ D` (`0 < α ≤ 1 ≤ κ`):
  `0 < det D`, `0 < det M`, `det M ≤ det D`, `Tr (D⁻¹ wilsonHessMatWeitz) = 0`,
  `Tr (D⁻¹ sectorOff direction M) = 0` and
  `(3 c_R / (8 κ b²)) ∑_p energy F U p ≤ (1 / 2) (log det D - log det M)`.
* `su2_twist`: at the field of SU(2) with one link turned by `su2CartanRot θ`, the entry of
  `sectorOff direction M` between the link `(0, 0)` with the generator 0 and the link
  `(shiftSite4D 0 0, 1)` with the generator 1 is `-sin θ`.
* `u1_vanish`: for the circle group,
  `sectorOff direction (K + wilsonHessMatWeitz U u1OrthoBasis + wilsonHessMatPara U u1OrthoBasis) = 0`.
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

def left : Fin 6 → Fin 4 := ![0,1,1,2,2,3]
def right : Fin 6 → Fin 4 := ![1,0,2,1,3,2]

lemma distinct : ∀ k, left k ≠ right k := by decide
lemma unique_pair : ∀ i j, left i = left j → right i = right j → i = j := by decide

lemma position_separation : ∀ μ ν : Fin 4, μ < ν → ∀ k,
    linkDir μ ν (left k) ≠ linkDir μ ν (right k) ∧
    ∃ z, offCoef μ ν (left k) z ≠ offCoef μ ν (right k) z := by decide

lemma separate_sites (hN : ∀ μ, 2 ≤ N μ) (p : Plaquette4D N) (k : Fin 6) :
    (plaqLink p (left k)).2 ≠ (plaqLink p (right k)).2 ∧
    (plaqLink p (left k)).1 ≠ (plaqLink p (right k)).1 := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩ := p
  obtain ⟨hd, z, hz⟩ := position_separation μ ν hlt k
  refine ⟨hd, fun he ↦ hz ?_⟩
  have e : x z + ((offCoef μ ν (left k) z : ℤ) : ZMod (N z)) =
      x z + ((offCoef μ ν (right k) z : ℤ) : ZMod (N z)) := congrFun he z
  refine int_eq_of_zmod_eq (m := 1) (hN z) ?_ (add_left_cancel e)
  rcases offCoef_zero_or_one μ ν (left k) z with h | h <;>
    rcases offCoef_zero_or_one μ ν (right k) z with g | g <;> rw [h, g] <;> norm_num

def pair (u : Plaquette4D N × Fin 6) : Link4D N × Link4D N :=
  (plaqLink u.1 (left u.2), plaqLink u.1 (right u.2))

lemma pair_injective (hN : ∀ μ, 3 ≤ N μ) : Function.Injective (pair (N := N)) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ he
  have h₁ : plaqLink p (left i) = plaqLink q (left j) := congrArg Prod.fst he
  have h₂ : plaqLink p (right i) = plaqLink q (right j) := congrArg Prod.snd he
  have hp := plaq_eq_of_two_links hN (distinct i) h₁ h₂
  subst q
  have hinj := plaqLink_injective (fun μ ↦ le_trans (by norm_num : 2 ≤ 3) (hN μ)) p
  exact Prod.ext rfl (unique_pair i j (hinj h₁) (hinj h₂))

variable [∀ μ, NeZero (N μ)]

lemma weitz_same_site (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i j : Link4D N × Fin m) (h : i.1.1 ≠ j.1.1) : wilsonHessMatWeitz U T i j = 0 := by
  rcases i with ⟨⟨x, μ⟩, a⟩
  rcases j with ⟨⟨y, ν⟩, b⟩
  change x ≠ y at h
  unfold wilsonHessMatWeitz weitzenbockBilin
  simp only [Matrix.of_apply]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  by_cases hx : z = x
  · have hy : z ≠ y := hx ▸ h
    simp [plaqA1, plaqA4, Xtilde, hy, adPlaq, frobInnerC]
  · simp [plaqA1, plaqA4, Xtilde, hx, adPlaq, frobInnerC]

lemma para_on_two_links (hN : ∀ μ, 3 ≤ N μ) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) {a b : Fin 4} (hab : a ≠ b)
    (i j : Fin m) :
    wilsonHessMatPara U T (plaqLink p a, i) (plaqLink p b, j) =
      wilsonPlaqBilinPara U p (basisLinkSkewField T (plaqLink p a, i))
        (basisLinkSkewField T (plaqLink p b, j)) := by
  rw [wilsonHessMatPara_apply]
  refine (Finset.sum_eq_single p ?_ (fun h ↦ absurd (Finset.mem_univ p) h)).trans rfl
  intro q _ hq
  by_contra hne
  obtain ⟨a', b', _, h₁, h₂⟩ := exists_positions_of_ne_zero
    (fun μ ↦ le_trans (by norm_num : 2 ≤ 3) (hN μ)) U T q hne
  exact hq (plaq_eq_of_two_links hN hab h₁.symm h₂.symm).symm

abbrev Ix (N : Fin 4 → ℕ) (m : ℕ) := Link4D N × Fin m
def direction (i : Ix N m) : Fin 4 := i.1.2
def energy (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (p : Plaquette4D N) := frobNormSqC (projLie F (unitarySinPart (plaquetteHolonomy4D U p).1))

theorem six_blocks (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (K : Matrix (Ix N m) (Ix N m) ℝ)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0)
    (p : Plaquette4D N) (k : Fin 6) :
    let M := K + wilsonHessMatWeitz U F.T + wilsonHessMatPara U F.T
    ∑ i, ∑ j, (sectorOff direction M (plaqLink p (left k), i) (plaqLink p (right k), j))^2 =
      c_R / 4 * energy F U p := by
  intro M
  have hN2 : ∀ μ, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (hN μ)
  obtain ⟨hd, hs⟩ := separate_sites hN2 p k
  have hframe := plaqFrame_isOrthBasisOf F U hU hUi p
  unfold energy
  rw [← mixed_block_general F (hframe (left k)) (hframe (right k))
    (unitarySinPart (plaquetteHolonomy4D U p).1)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hdir : direction (plaqLink p (left k), i) ≠ direction (plaqLink p (right k), j) := hd
  unfold M
  rw [sectorOff_apply, ite_eq_right hdir, Matrix.add_apply, Matrix.add_apply,
    hK _ _ hdir, weitz_same_site U F.T _ _ hs, zero_add, zero_add,
    para_on_two_links hN U F.T p (distinct k), para_entry hN2, mul_pow]
  unfold frobInner frobInnerC
  rcases lt_or_gt_of_ne (distinct k) with h | h
  · rw [ite_eq_left h, one_pow, one_mul]
  · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, neg_one_sq, one_mul]

theorem off_floor (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (K : Matrix (Ix N m) (Ix N m) ℝ)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0) :
    let M := K + wilsonHessMatWeitz U F.T + wilsonHessMatPara U F.T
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
    _ = ∑ u : Plaquette4D N × Fin 6, B (pair u) := by
      rw [Fintype.sum_prod_type (fun u : Plaquette4D N × Fin 6 ↦ B (pair u)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have he (k : Fin 6) : B (pair (p,k)) = c_R/4 * energy F U p :=
        six_blocks hN F U hU hUi K hK p k
      simp_rw [he]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    _ = ∑ w ∈ Finset.univ.image pair, B w := (Finset.sum_image hj).symm
    _ ≤ ∑ w, B w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun w _ _ ↦ by unfold B; positivity)

/-- The two log determinants sandwich the contribution from the six pairs.
No sign or independent estimate on the mixed Weitzenböck product is assumed. -/
theorem determinant_gain (hN : ∀ μ, 3 ≤ N μ)
    (F : LieSubalgebraFrame d m c_R) (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (hU : ∀ e, KeepsSpan F (U e)) (hUi : ∀ e, KeepsSpan F (U e)⁻¹)
    (K : Matrix (Ix N m) (Ix N m) ℝ) (hKs : K.IsSymm)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0)
    {a b α κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hα1 : α ≤ 1) (hκ : 1 ≤ κ) :
    let M := K + wilsonHessMatWeitz U F.T + wilsonHessMatPara U F.T
    let D := sectorDiag direction M
    (∀ v, a * dotProduct v v ≤ dotProduct v (D.mulVec v)) →
    (∀ v, dotProduct v (D.mulVec v) ≤ b * dotProduct v v) →
    (∀ v, α * dotProduct v (D.mulVec v) ≤ dotProduct v (M.mulVec v)) →
    (∀ v, dotProduct v (M.mulVec v) ≤ κ * dotProduct v (D.mulVec v)) →
    0 < D.det ∧ 0 < M.det ∧ M.det ≤ D.det ∧
    Matrix.trace (D⁻¹ * wilsonHessMatWeitz U F.T) = 0 ∧
    Matrix.trace (D⁻¹ * sectorOff direction M) = 0 ∧
    3*c_R/(8*κ*b^2) * ∑ p, energy F U p ≤
      (1/2:ℝ) * (Real.log D.det - Real.log M.det) := by
  intro M D hDlo hDhi hlo hhi
  have hM : M.IsSymm := (hKs.add (wilsonHessMatWeitz_isSymm U F.T)).add
    (wilsonHessMat_symm_and_threeTerm_split U F.T).2.2.1
  have hpos : ∀ v, v ≠ 0 → 0 < dotProduct v (D.mulVec v) := by
    intro v hv
    have hp : 0 < dotProduct v v := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      change v i ≠ 0 at hi
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    exact (mul_pos ha hp).trans_le (hDlo v)
  obtain ⟨hd, hm, hz, _⟩ := half_log_det_sectorSplit_sandwich direction hM hpos hα hα1 hκ hlo hhi
  obtain ⟨hg, hdet⟩ := half_log_det_sectorSplit_gain direction hM hpos ha hb hDlo hDhi hα hα1 hκ hlo hhi
  have hw := trace_inv_mul_wilsonHessMatWeitz_eq_zero U F.T hd.ne'
    (fun i j h ↦ sectorDiag_apply_of_ne direction M h)
  refine ⟨hd,hm,hdet,hw,hz,le_trans ?_ hg⟩
  rw [show 3*c_R/(8*κ*b^2) * ∑ p, energy F U p =
    1/(4*κ) * ((3*c_R/2 * ∑ p, energy F U p) / b^2) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (off_floor hN F U hU hUi K hK) (sq_nonneg _)) (by positivity)

/-- A specific SU(2) background and a specific coefficient where the direction
split retains the commutator term even after the Weitzenböck correction. -/
theorem su2_twist (hN : ∀ μ, 2 ≤ N μ) (θ : ℝ)
    (K : Matrix (Ix N 3) (Ix N 3) ℝ)
    (hK : ∀ i j, direction i ≠ direction j → K i j = 0) :
    let U : Link4D N → Matrix.unitaryGroup (Fin 2) ℂ := singleLinkTwistConfig (su2CartanRot θ)
    let M := K + wilsonHessMatWeitz U su2OrthoBasis + wilsonHessMatPara U su2OrthoBasis
    sectorOff direction M ((0,0),0) ((shiftSite4D 0 0,1),1) = -Real.sin θ := by
  intro U M
  let p : Plaquette4D N := ⟨0, ⟨⟨0,1⟩, by decide⟩⟩
  have h := (separate_sites hN p 0).2
  change (plaqLink (⟨0,⟨⟨0,1⟩,by decide⟩⟩ : Plaquette4D N) 0).1 ≠
    (plaqLink (⟨0,⟨⟨0,1⟩,by decide⟩⟩ : Plaquette4D N) 1).1 at h
  rw [plaqLink_zero, plaqLink_one] at h
  have hd : direction (((0,0),0) : Ix N 3) ≠ direction (((shiftSite4D 0 0,1),1) : Ix N 3) := by
    change (0 : Fin 4) ≠ 1
    decide
  unfold M
  rw [sectorOff_apply, ite_eq_right hd, Matrix.add_apply, Matrix.add_apply, hK _ _ hd,
    weitz_same_site _ _ _ _ h, zero_add, zero_add]
  exact (su2_su3_lattice_wilsonHessMatPara_strict_pos_vs_u1 hN θ (fun _ ↦ 1)).1

theorem u1_vanish (U : Link4D N → Matrix.unitaryGroup (Fin 1) ℂ)
    (K : Matrix (Ix N 1) (Ix N 1) ℝ) (hK : ∀ i j, direction i ≠ direction j → K i j = 0) :
    sectorOff direction (K + wilsonHessMatWeitz U u1OrthoBasis + wilsonHessMatPara U u1OrthoBasis) = 0 := by
  have hw : wilsonHessMatWeitz U u1OrthoBasis = 0 := by
    apply wilsonHessMatWeitz_abelian_eq_zero
    intro x μ ν e a
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  rw [hw, (wilsonHessMat_u1_exact_collapse U).1, add_zero, add_zero]
  ext i j
  rw [sectorOff_apply, Matrix.zero_apply]
  split_ifs with h
  · rfl
  · exact hK i j h

end
end Aperanton.WilsonCrossDirection
