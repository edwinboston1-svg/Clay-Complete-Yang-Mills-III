/-
  Aperanton.StapledLinkKernelPathDeficitTwoSided4D
  The kernel of one coarse link of the block step is the exponential of minus the sharpness
  times the mean deficit of the coarse value from the link's 192 stapled paths, up to a factor
  that is polynomial in the sharpness; and the bound, at every fine field, of the kernel at a
  coarse value that is misaligned with a reference value.
-/
import Aperanton.StapledLinkKernelUniformSupBound4D

/-!
# The link kernel and the mean path deficit

For a continuous unitary representation `R` of dimension `d` and `s = charPlaq G R`:
`stapledPathDeficit R U ℓ v = d - (1/192) Σ s(p⁻¹ v)`, the sum over the 192 stapled paths `p`
of the coarse link `ℓ` in the fine field `U`: the mean deficit of the coarse value `v` from the
paths.

WHAT THE MODULE PROVES.

* `KPD0` (`stapledPathDeficit`, `stapledLinkAct_eq_mul_sub_deficit`,
  `stapledPathDeficit_nonneg`, `stapledPathDeficit_le`). The link action is
  `a (d - stapledPathDeficit)`, and the mean path deficit lies in `[0, 2 d]`.
* `KPD1` (`exp_neg_mul_deficit_le_stapledLinkKer`). THE LOWER SIDE: for `a ≥ 0`, at every fine
  field: `exp (-a * stapledPathDeficit R U ℓ v) ≤ stapledLinkKer G s a U ℓ v`.
* `KPD2` (`stapledLinkKer_le_poly_mul_exp_deficit`). THE UPPER SIDE: for `d ≥ 1`, at every
  fine field, for every `v₀`:
  `stapledLinkKer G s a U ℓ v ≤ e (4 d³ (1 + |a|))^(2 d²) *
     exp (-a * (stapledPathDeficit R U ℓ v - stapledPathDeficit R U ℓ v₀))`.
* `KPD3` (`half_deficit_sub_le_stapledPathDeficit`). The mean path deficit of `v` is at least
  half the deficit of `v₀⁻¹ v` minus the mean path deficit of `v₀`.
* `KPD4` (`stapledLinkKer_le_of_misaligned`). THE KERNEL AT A MISALIGNED COARSE VALUE, AT
  EVERY FINE FIELD: for `d ≥ 1`, `a ≥ 0`, every `v`, `v₀`:

      stapledLinkKer G s a U ℓ v
        ≤ e (4 d³ (1 + a))^(2 d²) *
            exp (-a * ((d - s (v₀⁻¹ * v)) / 2 - 2 * stapledPathDeficit R U ℓ v₀)).

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure and every continuous
unitary representation of dimension `d` (`d ≥ 1` in `KPD2` and `KPD4`); every pair of
lattices, fine field, coarse link and group elements `v`, `v₀`; `a` real in `KPD0` and `KPD2`,
`a ≥ 0` in `KPD1` and `KPD4`.
-/

set_option autoImplicit false

namespace Aperanton.StapledLinkKernelPathDeficitTwoSided4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ClayYangMillsDefs
open Aperanton.StapledLinkKernelUniformSupBound4D

noncomputable section

/-! ## Section 0 (`KPD0`). The mean path deficit -/

/-- The mean, over the 192 stapled paths of the coarse link `ℓ` in the fine field `U`, of the
    deficit `d - s(p⁻¹ v)` of the coarse value `v` from the path `p`. -/
def stapledPathDeficit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) : ℝ :=
  (d : ℝ) - (1 / 192) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)

/-- The link action is the sharpness times `d` minus the mean path deficit. -/
theorem stapledLinkAct_eq_mul_sub_deficit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ} (a : ℝ)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct (charPlaq G R) a U ℓ v = a * ((d : ℝ) - stapledPathDeficit R U ℓ v) := by
  rw [stapledLinkAct_def]
  unfold stapledPathDeficit
  ring

/-- The sum of the character over the 192 paths is at most `192 d` in size. -/
theorem abs_pathSum_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)| ≤ 192 * (d : ℝ) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)|
      ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          |charPlaq G R ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun η _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (d : ℝ) :=
        Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ abs_charPlaq_le_dim G R _
    _ = 192 * (d : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
          nsmul_eq_mul]
        push_cast
        ring

/-- The mean path deficit is nonnegative. -/
theorem stapledPathDeficit_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    0 ≤ stapledPathDeficit R U ℓ v := by
  have h := (abs_le.mp (abs_pathSum_le G R U ℓ v)).2
  unfold stapledPathDeficit
  linarith

/-- The mean path deficit is at most `2 d`. -/
theorem stapledPathDeficit_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ}
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledPathDeficit R U ℓ v ≤ 2 * (d : ℝ) := by
  have h := (abs_le.mp (abs_pathSum_le G R U ℓ v)).1
  unfold stapledPathDeficit
  linarith

/-! ## Section 1 (`KPD1`). The lower side -/

/-- **`KPD1` (`exp_neg_mul_deficit_le_stapledLinkKer`).** THE LOWER SIDE: the link kernel is at
    least `exp (-a Δ)`, `Δ` the mean path deficit of the coarse value, at every fine field. -/
theorem exp_neg_mul_deficit_le_stapledLinkKer (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    Real.exp (-a * stapledPathDeficit R U ℓ v) ≤ stapledLinkKer G (charPlaq G R) a U ℓ v := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hact_cont : Continuous fun w : G ↦ stapledLinkAct (charPlaq G R) a U ℓ w := by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun η' _ ↦
      continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
  have hint : Integrable (fun w : G ↦ Real.exp (stapledLinkAct (charPlaq G R) a U ℓ w))
      (probHaar G) :=
    (Real.continuous_exp.comp hact_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_pos : 0 < stapledLinkNorm G (charPlaq G R) a U ℓ :=
    stapledLinkNorm_pos G hs a U ℓ
  have hnorm_le : stapledLinkNorm G (charPlaq G R) a U ℓ ≤ Real.exp (a * (d : ℝ)) := by
    unfold stapledLinkNorm
    calc ∫ w : G, Real.exp (stapledLinkAct (charPlaq G R) a U ℓ w) ∂(probHaar G)
        ≤ ∫ _w : G, Real.exp (a * (d : ℝ)) ∂(probHaar G) :=
          integral_mono hint (integrable_const _) fun w ↦ by
            refine Real.exp_le_exp.mpr ?_
            rw [stapledLinkAct_eq_mul_sub_deficit R a U ℓ w]
            exact mul_le_mul_of_nonneg_left
              (by linarith [stapledPathDeficit_nonneg G R U ℓ w]) ha
      _ = Real.exp (a * (d : ℝ)) := by simp
  unfold stapledLinkKer
  rw [le_div_iff₀ hnorm_pos, stapledLinkAct_eq_mul_sub_deficit R a U ℓ v]
  calc Real.exp (-a * stapledPathDeficit R U ℓ v) * stapledLinkNorm G (charPlaq G R) a U ℓ
      ≤ Real.exp (-a * stapledPathDeficit R U ℓ v) * Real.exp (a * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
    _ = Real.exp (a * ((d : ℝ) - stapledPathDeficit R U ℓ v)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-! ## Section 2 (`KPD2`). The upper side -/

/-- **`KPD2` (`stapledLinkKer_le_poly_mul_exp_deficit`).** THE UPPER SIDE: the link kernel is
    at most the polynomial constant times `exp (-a (Δ v - Δ v₀))` for any `v₀`. -/
theorem stapledLinkKer_le_poly_mul_exp_deficit (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2)) *
        Real.exp (-a * (stapledPathDeficit R U ℓ v - stapledPathDeficit R U ℓ v₀)) := by
  have h := stapledLinkKer_le_poly G R hd a U ℓ v v₀
  rw [stapledLinkAct_eq_mul_sub_deficit R a U ℓ v₀,
    stapledLinkAct_eq_mul_sub_deficit R a U ℓ v] at h
  have he : -(a * ((d : ℝ) - stapledPathDeficit R U ℓ v₀) -
      a * ((d : ℝ) - stapledPathDeficit R U ℓ v)) =
      -a * (stapledPathDeficit R U ℓ v - stapledPathDeficit R U ℓ v₀) := by ring
  rw [he] at h
  exact h

/-! ## Section 3 (`KPD3`, `KPD4`). A misaligned coarse value -/

/-- **`KPD3` (`half_deficit_sub_le_stapledPathDeficit`).** The mean path deficit of `v` is at
    least half the deficit of `v₀⁻¹ v` minus the mean path deficit of `v₀`. -/
theorem half_deficit_sub_le_stapledPathDeficit (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) :
    ((d : ℝ) - charPlaq G R (v₀⁻¹ * v)) / 2 - stapledPathDeficit R U ℓ v₀ ≤
      stapledPathDeficit R U ℓ v := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  -- the triangle inequality of the deficit through each path
  have hterm : ∀ (η' : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      2 * charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀) +
          2 * charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v) ≤
        4 * (d : ℝ) - ((d : ℝ) - charPlaq G R (v₀⁻¹ * v)) := fun η' σ ↦ by
    have htri := deficit_triangle R v₀ (stapledPathHolonomy U ℓ η' σ) v
    have hinv : charPlaq G R (v₀⁻¹ * stapledPathHolonomy U ℓ η' σ) =
        charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀) := by
      rw [← charPlaq_inv G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀), mul_inv_rev, inv_inv]
    rw [hinv] at htri
    linarith
  have hsum := Finset.sum_le_sum (s := faceOffsets4D ℓ.2) fun η' _ ↦
    Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) fun σ _ ↦ hterm η' σ
  have hR : ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4),
      (4 * (d : ℝ) - ((d : ℝ) - charPlaq G R (v₀⁻¹ * v))) =
      192 * (4 * (d : ℝ) - ((d : ℝ) - charPlaq G R (v₀⁻¹ * v))) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hR] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold stapledPathDeficit
  linarith

/-- **`KPD4` (`stapledLinkKer_le_of_misaligned`).** THE KERNEL AT A MISALIGNED COARSE VALUE, AT
    EVERY FINE FIELD: at most the polynomial constant times
    `exp (-a ((d - s(v₀⁻¹ v)) / 2 - 2 Δ v₀))` for any reference `v₀`. -/
theorem stapledLinkKer_le_of_misaligned (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} {a : ℝ} (ha : 0 ≤ a)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) *
        Real.exp (-a * (((d : ℝ) - charPlaq G R (v₀⁻¹ * v)) / 2 -
          2 * stapledPathDeficit R U ℓ v₀)) := by
  have h := stapledLinkKer_le_poly_mul_exp_deficit G R hd a U ℓ v v₀
  rw [abs_of_nonneg ha] at h
  have htri := half_deficit_sub_le_stapledPathDeficit G R U ℓ v v₀
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h1 : ((d : ℝ) - charPlaq G R (v₀⁻¹ * v)) / 2 - 2 * stapledPathDeficit R U ℓ v₀ ≤
      stapledPathDeficit R U ℓ v - stapledPathDeficit R U ℓ v₀ := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  linarith

end

end Aperanton.StapledLinkKernelPathDeficitTwoSided4D
