/-
  Aperanton.StapledLinkKernelUniformSupBound4D
  The kernel of one coarse link of the block step is at most a power of `1 + |a|` at EVERY fine
  field: a lower bound of its normalisation by the left invariance of the Haar measure and the
  mass of a small ball of the carrier.
-/
import Aperanton.CarrierSmallBallRate4D
import Aperanton.CovariantStapledBlockGauge4D

/-!
# The supremum of the link kernel, uniform in the fine field

`stapledLinkKer G s a U ℓ v = exp (stapledLinkAct s a U ℓ v) / stapledLinkNorm G s a U ℓ` is the
density, in the coarse link `v`, of one link of the block step given the fine field `U`
(`CovariantStapledBlockGauge4D`). Here `s = charPlaq G R`, the real part of the character of a
continuous unitary representation `R` of dimension `d` of a compact group.

WHAT THE MODULE PROVES.

* `KSB0` (`abs_charPlaq_mul_sub_le`). For `η > 0`, every `q`, and `w` of deficit
  `d - charPlaq G R w < η² / 2`: `|charPlaq G R (q * w) - charPlaq G R q| ≤ d² η`.
* `KSB1` (`stapledLinkAct_mul_ge_of_ball`, `stapledLinkNorm_ge_of_ball`). For such `w` and
  every fine field, link and `v₀`:
  `stapledLinkAct s a U ℓ v₀ - |a| d² η ≤ stapledLinkAct s a U ℓ (v₀ * w)`; hence
  `exp (stapledLinkAct s a U ℓ v₀ - |a| d² η) * Haar {w | d - s w < η² / 2}
     ≤ stapledLinkNorm G s a U ℓ`.
* `KSB2` (`stapledLinkKer_le_of_ball`). If that ball has positive mass `m`, then for every
  fine field, link, `v` and `v₀`:
  `stapledLinkKer G s a U ℓ v ≤ exp (|a| d² η) / m * exp (-(act v₀ - act v))`.
* `KSB3` (`stapledLinkKer_le_poly`, `stapledLinkKer_le_poly_const`,
  `simple_stapledLinkKer_le_poly`). THE SUPREMUM OF THE KERNEL: for `d ≥ 1`, every `a`, fine
  field, link, `v`, `v₀`:

      stapledLinkKer G s a U ℓ v
        ≤ e * (4 d³ (1 + |a|)) ^ (2 d²) * exp (-(act v₀ - act v)),

  in particular `≤ e * (4 d³ (1 + |a|)) ^ (2 d²)`; and the same for the plaquette function
  `L.carrier.wilsonPlaq` of every `L : IsCompactConnectedSimpleLieGroup G`.

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure and every continuous
unitary representation of dimension `d` (`d ≥ 1` in `KSB3`); every real sharpness `a`, every
pair of lattices, every fine field, coarse link and group elements `v`, `v₀`.
-/

set_option autoImplicit false

namespace Aperanton.StapledLinkKernelUniformSupBound4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.ClayYangMillsDefs

noncomputable section

/-! ## Section 0 (`KSB0`). The character under a right factor of small deficit -/

/-- **`KSB0` (`abs_charPlaq_mul_sub_le`).** A right factor of deficit below `η² / 2` moves the
    character by at most `d² η`, at every left factor. -/
theorem abs_charPlaq_mul_sub_le {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {η : ℝ} (hη : 0 < η) (q : G) {w : G}
    (hw : (d : ℝ) - charPlaq G R w < η ^ 2 / 2) :
    |charPlaq G R (q * w) - charPlaq G R q| ≤ (d : ℝ) ^ 2 * η := by
  -- the entries of `ρ w - ρ 1` are below `η`
  have hsum := two_deficit_eq R 1 w
  rw [inv_one, one_mul] at hsum
  have hentry : ∀ i j : Fin d, ‖R.ρ w i j - R.ρ 1 i j‖ ≤ η := fun i j ↦ by
    have h1 : Complex.normSq (R.ρ w i j - R.ρ 1 i j) ≤
        ∑ i' : Fin d, ∑ j' : Fin d, Complex.normSq (R.ρ w i' j' - R.ρ 1 i' j') :=
      calc Complex.normSq (R.ρ w i j - R.ρ 1 i j)
          ≤ ∑ j' : Fin d, Complex.normSq (R.ρ w i j' - R.ρ 1 i j') :=
            Finset.single_le_sum (f := fun j' ↦ Complex.normSq (R.ρ w i j' - R.ρ 1 i j'))
              (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ i' : Fin d, ∑ j' : Fin d, Complex.normSq (R.ρ w i' j' - R.ρ 1 i' j') :=
            Finset.single_le_sum
              (f := fun i' ↦ ∑ j' : Fin d, Complex.normSq (R.ρ w i' j' - R.ρ 1 i' j'))
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
              (Finset.mem_univ i)
    have h2 : ‖R.ρ w i j - R.ρ 1 i j‖ ^ 2 < η ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith
    by_contra hcon
    have hgt : η < ‖R.ρ w i j - R.ρ 1 i j‖ := lt_of_not_ge hcon
    nlinarith [mul_pos (sub_pos.mpr hgt) (add_pos (lt_trans hη hgt) hη)]
  -- the entries of `ρ q` are at most 1
  have hq : ∀ i j : Fin d, ‖R.ρ q i j‖ ≤ 1 := fun i j ↦ by
    have h := entry_normSq_le_one R q i j
    rw [Complex.normSq_eq_norm_sq] at h
    by_contra hcon
    have hgt : 1 < ‖R.ρ q i j‖ := lt_of_not_ge hcon
    nlinarith
  -- the character of a product as a double sum
  have hprod : ∀ w' : G, charPlaq G R (q * w') =
      ∑ i : Fin d, ∑ j : Fin d, (R.ρ q i j * R.ρ w' j i).re := fun w' ↦ by
    unfold charPlaq ContUnitaryRep.char
    rw [R.ρ_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hone : charPlaq G R q = ∑ i : Fin d, ∑ j : Fin d, (R.ρ q i j * R.ρ 1 j i).re := by
    have h := hprod 1
    rwa [mul_one] at h
  have hdiff : charPlaq G R (q * w) - charPlaq G R q =
      ∑ i : Fin d, ∑ j : Fin d, (R.ρ q i j * (R.ρ w j i - R.ρ 1 j i)).re := by
    rw [hprod w, hone, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, Complex.sub_re]
  rw [hdiff]
  calc |∑ i : Fin d, ∑ j : Fin d, (R.ρ q i j * (R.ρ w j i - R.ρ 1 j i)).re|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |(R.ρ q i j * (R.ρ w j i - R.ρ 1 j i)).re| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, η :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          calc |(R.ρ q i j * (R.ρ w j i - R.ρ 1 j i)).re|
              ≤ ‖R.ρ q i j * (R.ρ w j i - R.ρ 1 j i)‖ := Complex.abs_re_le_norm _
            _ = ‖R.ρ q i j‖ * ‖R.ρ w j i - R.ρ 1 j i‖ := norm_mul _ _
            _ ≤ 1 * η := mul_le_mul (hq i j) (hentry j i) (norm_nonneg _) zero_le_one
            _ = η := one_mul η
    _ = (d : ℝ) ^ 2 * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ## Section 1 (`KSB1`). The normalisation is at least its value near any point -/

/-- **`KSB1` (`stapledLinkAct_mul_ge_of_ball`).** A right factor of deficit below `η² / 2`
    lowers the link action by at most `|a| d² η`. -/
theorem stapledLinkAct_mul_ge_of_ball {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf Nc : Fin 4 → ℕ} (a : ℝ) {η : ℝ} (hη : 0 < η)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) {w : G}
    (hw : (d : ℝ) - charPlaq G R w < η ^ 2 / 2) :
    stapledLinkAct (charPlaq G R) a U ℓ v₀ - |a| * ((d : ℝ) ^ 2 * η) ≤
      stapledLinkAct (charPlaq G R) a U ℓ (v₀ * w) := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hterm : ∀ (η' : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      |charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * (v₀ * w)) -
        charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀)| ≤ (d : ℝ) ^ 2 * η :=
    fun η' σ ↦ by
      rw [← mul_assoc]
      exact abs_charPlaq_mul_sub_le R hη _ hw
  obtain ⟨S_w, hSw⟩ : ∃ S_w : ℝ, S_w = ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * (v₀ * w)) := ⟨_, rfl⟩
  obtain ⟨S_0, hS0⟩ : ∃ S_0 : ℝ, S_0 = ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀) := ⟨_, rfl⟩
  have hsumdiff : |S_w - S_0| ≤ 192 * ((d : ℝ) ^ 2 * η) := by
    rw [hSw, hS0, ← Finset.sum_sub_distrib]
    calc |∑ η' ∈ faceOffsets4D ℓ.2,
            (∑ σ : Equiv.Perm (Fin 4),
                charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * (v₀ * w)) -
              ∑ σ : Equiv.Perm (Fin 4),
                charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀))|
        ≤ ∑ η' ∈ faceOffsets4D ℓ.2,
            |∑ σ : Equiv.Perm (Fin 4),
                charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * (v₀ * w)) -
              ∑ σ : Equiv.Perm (Fin 4),
                charPlaq G R ((stapledPathHolonomy U ℓ η' σ)⁻¹ * v₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _η' ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (d : ℝ) ^ 2 * η :=
          Finset.sum_le_sum fun η' _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun σ _ ↦ hterm η' σ)
      _ = 192 * ((d : ℝ) ^ 2 * η) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          push_cast
          ring
  have h2 : |a / 192 * (S_w - S_0)| ≤ |a| * ((d : ℝ) ^ 2 * η) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
    calc |a| / 192 * |S_w - S_0| ≤ |a| / 192 * (192 * ((d : ℝ) ^ 2 * η)) :=
          mul_le_mul_of_nonneg_left hsumdiff (by positivity)
      _ = |a| * ((d : ℝ) ^ 2 * η) := by ring
  have h3 := (abs_le.mp h2).1
  rw [stapledLinkAct_def, stapledLinkAct_def, ← hSw, ← hS0]
  linarith [mul_sub (a / 192) S_w S_0]

/-- **`KSB1` (`stapledLinkNorm_ge_of_ball`).** THE NORMALISATION OF THE LINK KERNEL IS AT LEAST
    ITS INTEGRAND AT ANY POINT, LOWERED BY `|a| d² η`, TIMES THE MASS OF A SMALL BALL. -/
theorem stapledLinkNorm_ge_of_ball (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) {η : ℝ} (hη : 0 < η)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) :
    Real.exp (stapledLinkAct (charPlaq G R) a U ℓ v₀ - |a| * ((d : ℝ) ^ 2 * η)) *
        ((probHaar G) {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).toReal ≤
      stapledLinkNorm G (charPlaq G R) a U ℓ := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hact_cont : Continuous fun v : G ↦ stapledLinkAct (charPlaq G R) a U ℓ v := by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun η' _ ↦
      continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
  -- the normalisation with the variable shifted to `v₀`
  have hmp : MeasurePreserving (fun w : G ↦ v₀ * w * 1) (probHaar G) (probHaar G) :=
    measurePreserving_bilateral_mul G v₀ 1
  have hemb : MeasurableEmbedding (fun w : G ↦ v₀ * w * 1) :=
    (Homeomorph.mulRight (1 : G)).measurableEmbedding.comp
      (Homeomorph.mulLeft v₀).measurableEmbedding
  have hshift : stapledLinkNorm G (charPlaq G R) a U ℓ =
      ∫ w : G, Real.exp (stapledLinkAct (charPlaq G R) a U ℓ (v₀ * w)) ∂(probHaar G) := by
    unfold stapledLinkNorm
    conv_lhs => rw [← hmp.map_eq, hemb.integral_map]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp)
  -- the ball
  have hB_meas : MeasurableSet {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2} :=
    measurableSet_lt (measurable_const.sub hs.measurable) measurable_const
  have hint : Integrable
      (fun w : G ↦ Real.exp (stapledLinkAct (charPlaq G R) a U ℓ (v₀ * w))) (probHaar G) :=
    (Real.continuous_exp.comp
      (hact_cont.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c =
      Real.exp (stapledLinkAct (charPlaq G R) a U ℓ v₀ - |a| * ((d : ℝ) ^ 2 * η)) := ⟨_, rfl⟩
  have hInd : ∫ w : G, ({w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).indicator
      (fun _ ↦ c) w ∂(probHaar G) =
      c * ((probHaar G) {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).toReal :=
    (integral_indicator_const c hB_meas).trans ((smul_eq_mul _ _).trans (mul_comm _ _))
  rw [hshift, ← hc, ← hInd]
  refine integral_mono ((integrable_const c).indicator hB_meas) hint fun w ↦ ?_
  by_cases hw : w ∈ {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}
  · rw [Set.indicator_of_mem hw, hc]
    exact Real.exp_le_exp.mpr (stapledLinkAct_mul_ge_of_ball R a hη U ℓ v₀ hw)
  · rw [Set.indicator_of_notMem hw]
    exact (Real.exp_pos _).le

/-! ## Section 2 (`KSB2`). The kernel at every fine field -/

/-- **`KSB2` (`stapledLinkKer_le_of_ball`).** The link kernel at any `v` is at most
    `exp (|a| d² η)` over the mass of the small ball, times `exp (-(act v₀ - act v))` for any
    `v₀`, at every fine field. -/
theorem stapledLinkKer_le_of_ball (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) {η : ℝ} (hη : 0 < η)
    (hpos : 0 < ((probHaar G) {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).toReal)
    (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp (|a| * ((d : ℝ) ^ 2 * η)) /
          ((probHaar G) {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).toReal *
        Real.exp (-(stapledLinkAct (charPlaq G R) a U ℓ v₀ -
          stapledLinkAct (charPlaq G R) a U ℓ v)) := by
  have hnorm := stapledLinkNorm_ge_of_ball G R a hη U ℓ v₀
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m =
      ((probHaar G) {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).toReal := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |a| * ((d : ℝ) ^ 2 * η) := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = stapledLinkAct (charPlaq G R) a U ℓ v₀ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = stapledLinkAct (charPlaq G R) a U ℓ v := ⟨_, rfl⟩
  rw [← hm, ← ht, ← hA₀] at hnorm
  rw [← hm] at hpos
  rw [← hm, ← ht, ← hA₀, ← hA]
  have hLb : 0 < Real.exp (A₀ - t) * m := mul_pos (Real.exp_pos _) hpos
  unfold stapledLinkKer
  rw [← hA]
  calc Real.exp A / stapledLinkNorm G (charPlaq G R) a U ℓ
      ≤ Real.exp A / (Real.exp (A₀ - t) * m) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hLb hnorm
    _ = Real.exp t / m * Real.exp (-(A₀ - A)) := by
        have hE : Real.exp A = Real.exp t * Real.exp (-(A₀ - A)) * Real.exp (A₀ - t) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have hne : Real.exp (A₀ - t) ≠ 0 := (Real.exp_pos _).ne'
        have hm0 : m ≠ 0 := hpos.ne'
        rw [hE]
        field_simp

/-! ## Section 3 (`KSB3`). The explicit constant -/

/-- **`KSB3` (`stapledLinkKer_le_poly`).** THE SUPREMUM OF THE LINK KERNEL, UNIFORM IN THE FINE
    FIELD: at most `e (4 d³ (1 + |a|))^(2 d²)` times `exp (-(act v₀ - act v))` for any `v₀`. -/
theorem stapledLinkKer_le_poly (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2)) *
        Real.exp (-(stapledLinkAct (charPlaq G R) a U ℓ v₀ -
          stapledLinkAct (charPlaq G R) a U ℓ v)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le one_pos hd1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + |a| := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hx]; linarith [abs_nonneg a]
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd0 2
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = 1 / ((d : ℝ) ^ 2 * x) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  -- `|a| d² η ≤ 1`
  have ht : |a| * ((d : ℝ) ^ 2 * η) ≤ 1 := by
    have h1 : (d : ℝ) ^ 2 * η = 1 / x := by
      rw [hη_def]
      field_simp
    rw [h1, mul_one_div, div_le_one hx0, hx]
    linarith
  -- the grid
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈3 * (d : ℝ) ^ 3 * x⌉₊ := ⟨_, rfl⟩
  have hy1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 * x :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hx1
  have hy0 : (0 : ℝ) < 3 * (d : ℝ) ^ 3 * x := by positivity
  have hM_ge : 3 * (d : ℝ) ^ 3 * x ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  have hM_pos : 0 < M := by rw [hM]; exact Nat.ceil_pos.mpr hy0
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_le : (M : ℝ) ≤ 4 * (d : ℝ) ^ 3 * x := by
    have h := Nat.ceil_lt_add_one hy0.le
    rw [← hM] at h
    linarith
  have hMε : 4 * (d : ℝ) ^ 2 < η ^ 2 / 2 * (M : ℝ) ^ 2 := by
    have hη2 : η ^ 2 * ((d : ℝ) ^ 4 * x ^ 2) = 1 := by
      rw [hη_def]
      field_simp
    have hM2 : (3 * (d : ℝ) ^ 3 * x) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ hy0.le hM_ge 2
    have h1 : η ^ 2 / 2 * (3 * (d : ℝ) ^ 3 * x) ^ 2 = 9 / 2 * (d : ℝ) ^ 2 :=
      calc η ^ 2 / 2 * (3 * (d : ℝ) ^ 3 * x) ^ 2
          = 9 / 2 * (d : ℝ) ^ 2 * (η ^ 2 * ((d : ℝ) ^ 4 * x ^ 2)) := by ring
        _ = 9 / 2 * (d : ℝ) ^ 2 := by rw [hη2, mul_one]
    calc 4 * (d : ℝ) ^ 2 < 9 / 2 * (d : ℝ) ^ 2 := by linarith
      _ = η ^ 2 / 2 * (3 * (d : ℝ) ^ 3 * x) ^ 2 := h1.symm
      _ ≤ η ^ 2 / 2 * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hM2 (by positivity)
  have hball := carrier_ball_mass_ge R hM_pos hMε
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m =
      ((probHaar G) {w : G | (d : ℝ) - charPlaq G R w < η ^ 2 / 2}).toReal := ⟨_, rfl⟩
  rw [← hm] at hball
  have hMD_pos : (0 : ℝ) < (M : ℝ) ^ (d * (d * 2)) := pow_pos hMr_pos _
  have hm_pos : 0 < m := lt_of_lt_of_le (inv_pos.mpr hMD_pos) hball
  have hK_pos : (0 : ℝ) < 4 * (d : ℝ) ^ 3 * x := by positivity
  have hKD_pos : (0 : ℝ) < (4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)) := pow_pos hK_pos _
  have hKD : ((4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)))⁻¹ ≤ m :=
    (inv_anti₀ hMD_pos (pow_le_pow_left₀ hMr_pos.le hM_le _)).trans hball
  have hfrac : Real.exp (|a| * ((d : ℝ) ^ 2 * η)) / m ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)) := by
    rw [div_le_iff₀ hm_pos]
    calc Real.exp (|a| * ((d : ℝ) ^ 2 * η)) ≤ Real.exp 1 := Real.exp_le_exp.mpr ht
      _ = Real.exp 1 * ((4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)) *
            ((4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)))⁻¹) := by
          rw [mul_inv_cancel₀ hKD_pos.ne', mul_one]
      _ ≤ Real.exp 1 * ((4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)) * m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKD hKD_pos.le)
            (Real.exp_pos _).le
      _ = Real.exp 1 * (4 * (d : ℝ) ^ 3 * x) ^ (d * (d * 2)) * m := by ring
  have hker := stapledLinkKer_le_of_ball G R a hη (by rw [← hm]; exact hm_pos) U ℓ v v₀
  rw [← hm] at hker
  rw [← hx]
  exact hker.trans (mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le)

/-- **`KSB3` (`stapledLinkKer_le_poly_const`).** The link kernel is at most
    `e (4 d³ (1 + |a|))^(2 d²)` at every fine field and every coarse link value. -/
theorem stapledLinkKer_le_poly_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2)) := by
  have h := stapledLinkKer_le_poly G R hd a U ℓ v v
  rw [sub_self, neg_zero, Real.exp_zero, mul_one] at h
  exact h

/-- **`KSB3` (`simple_stapledLinkKer_le_poly`).** The same for the plaquette function of every
    compact connected simple Lie group on its carrier. -/
theorem simple_stapledLinkKer_le_poly {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G) :
    stapledLinkKer G L.carrier.wilsonPlaq a U ℓ v ≤
      Real.exp 1 * (4 * (L.repDim : ℝ) ^ 3 * (1 + |a|)) ^ (L.repDim * (L.repDim * 2)) *
        Real.exp (-(stapledLinkAct L.carrier.wilsonPlaq a U ℓ v₀ -
          stapledLinkAct L.carrier.wilsonPlaq a U ℓ v)) :=
  stapledLinkKer_le_poly G L.carrier.rep (le_trans (by norm_num) L.hrepDim) a U ℓ v v₀

end

end Aperanton.StapledLinkKernelUniformSupBound4D
