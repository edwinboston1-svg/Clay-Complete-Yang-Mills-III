import Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
import Aperanton.OptimalFourDimSymBoxContraction4D

/-!
# A cold box gives a record of the window, and (UNB) is the existence of records of the window
  (`Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D`)

Staked before any library text of this file in section 13.25 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`WRC1` to `WRC6`. 2026-12-04.

## What this file proves

The row `GDX9b` of `Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D` says that a
record of the window is a cold box of Wilson's weight at the bare coupling of the record. Here
is the converse, with one block kernel of small sharpness, and the equivalence.

- `WRC1` (`abs_stapledLinkAct_le`): the stapled link action of sharpness `a` is at most
  `|a| b` in size, for `|s| ≤ b`.
- `WRC2` (`stapledLinkKer_two_sided`, `stapledBlockKer_two_sided`): the link kernel lies between
  `exp (-(2 |a| b))` and `exp (2 |a| b)`; the block kernel between the powers of these by the
  number of coarse links.
- `WRC3` (`blockWeight_two_sided`): the blocked weight of a continuous non-negative weight lies
  between the same two multiples of its integral.
- `WRC4` (`exists_windowRecord_of_small_defect`): for a bare coupling `β ≥ 0` at which the box of
  the side `2 M₀` has a defect of at most `1 / 2560` in size, and a sharpness `a > 0` with
  `2 a d` times the number of links of each box of the side `M₀` at most `1 / 2560`: a record at
  the side `M₀` with the bare coupling `β`, the one sharpness `a`, the effective coupling `0`, no
  rectangle term and no patch potential, in the tube of the window `[0, β_target]`, for every
  `B_Φ ≥ 0`, `C_rect ≥ 0`, `β_target ≥ 0` and range `r₀ ≥ 2`.
- `WRC5` (`swapDefect4D_two_pow_mul_le_of_cold`): a cold box of the side `N` gives a defect
  between `0` and `1 / 10240` at every side `2 ^ j * N` with `j ≥ 3` (the library's doubling law
  at the bar `1 / 60`, three times and then kept).
- `WRC6` (`unboundedCold_iff_windowRecords`): where the graded Dobrushin constant of the tube is
  at most `1 - γ₀`, there is a side `M_min` such that `(UNB)` holds if and only if there are
  records of the window `[0, β_target]` at sides from `M_min` on and at bare couplings as large
  as asked.

## The hypotheses its rows take

`WRC4` takes the two inequalities on the sharpness and the bound `hD` of the defect at the side
`2 M₀`. `WRC6` takes the inequality `hsmall` on the constants of the tube; it takes no hypothesis
on the measure.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

noncomputable section

/-! ## Section 1 (`WRC1` to `WRC3`). Two-sided bounds of the block kernel -/

/-- **`WRC1`.** The stapled link action of sharpness `a` is at most `|a| b` in size. -/
theorem abs_stapledLinkAct_le {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    |stapledLinkAct s a U ℓ v| ≤ |a| * b := by
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have h1 : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
      s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)| ≤ 192 * b := by
    calc |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)|
        ≤ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
            |s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun η _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), b :=
          Finset.sum_le_sum fun η _ ↦ Finset.sum_le_sum fun σ _ ↦ hb _
      _ = 192 * b := by
          simp only [Finset.sum_const, Finset.card_univ, hcard_perm, card_faceOffsets4D ℓ.2,
            nsmul_eq_mul]
          push_cast
          ring
  rw [stapledLinkAct_def, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  calc |a| / 192 * |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
          s ((stapledPathHolonomy U ℓ η σ)⁻¹ * v)|
      ≤ |a| / 192 * (192 * b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |a| * b := by ring

/-- **`WRC2`.** The stapled link kernel lies between `exp (-(2 |a| b))` and `exp (2 |a| b)`. -/
theorem stapledLinkKer_two_sided
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    Real.exp (-(2 * (|a| * b))) ≤ stapledLinkKer G s a U ℓ v ∧
      stapledLinkKer G s a U ℓ v ≤ Real.exp (2 * (|a| * b)) := by
  have hact : ∀ w : G, |stapledLinkAct s a U ℓ w| ≤ |a| * b :=
    fun w ↦ abs_stapledLinkAct_le hb a U ℓ w
  have hact_cont : Continuous fun w : G ↦ stapledLinkAct s a U ℓ w := by
    simp_rw [stapledLinkAct_def]
    exact continuous_const.mul (continuous_finsetSum _ fun η _ ↦
      continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id))
  have hint : Integrable (fun w : G ↦ Real.exp (stapledLinkAct s a U ℓ w)) (probHaar G) :=
    (Real.continuous_exp.comp hact_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_pos : 0 < stapledLinkNorm G s a U ℓ := stapledLinkNorm_pos G hs a U ℓ
  have hnorm_lo : Real.exp (-(|a| * b)) ≤ stapledLinkNorm G s a U ℓ := by
    unfold stapledLinkNorm
    calc Real.exp (-(|a| * b)) = ∫ _ : G, Real.exp (-(|a| * b)) ∂(probHaar G) := by simp
      _ ≤ ∫ w : G, Real.exp (stapledLinkAct s a U ℓ w) ∂(probHaar G) :=
          integral_mono (integrable_const _) hint
            fun w ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (hact w))
  have hnorm_hi : stapledLinkNorm G s a U ℓ ≤ Real.exp (|a| * b) := by
    unfold stapledLinkNorm
    calc ∫ w : G, Real.exp (stapledLinkAct s a U ℓ w) ∂(probHaar G)
        ≤ ∫ _ : G, Real.exp (|a| * b) ∂(probHaar G) :=
          integral_mono hint (integrable_const _)
            fun w ↦ Real.exp_le_exp.mpr (le_of_abs_le (hact w))
      _ = Real.exp (|a| * b) := by simp
  unfold stapledLinkKer
  constructor
  · rw [le_div_iff₀ hnorm_pos]
    calc Real.exp (-(2 * (|a| * b))) * stapledLinkNorm G s a U ℓ
        ≤ Real.exp (-(2 * (|a| * b))) * Real.exp (|a| * b) :=
          mul_le_mul_of_nonneg_left hnorm_hi (Real.exp_pos _).le
      _ = Real.exp (-(|a| * b)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (stapledLinkAct s a U ℓ v) :=
          Real.exp_le_exp.mpr (neg_le_of_abs_le (hact v))
  · rw [div_le_iff₀ hnorm_pos]
    calc Real.exp (stapledLinkAct s a U ℓ v) ≤ Real.exp (|a| * b) :=
          Real.exp_le_exp.mpr (le_of_abs_le (hact v))
      _ = Real.exp (2 * (|a| * b)) * Real.exp (-(|a| * b)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (2 * (|a| * b)) * stapledLinkNorm G s a U ℓ :=
          mul_le_mul_of_nonneg_left hnorm_lo (Real.exp_pos _).le

/-- **`WRC2`.** The stapled block kernel lies between the powers of the bounds of the link kernel
    by the number of coarse links. -/
theorem stapledBlockKer_two_sided
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (a : ℝ) (U : Link4D Nf → G) (V : Link4D Nc → G) :
    Real.exp (-(2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ))) ≤
        stapledBlockKer G s a U V ∧
      stapledBlockKer G s a U V ≤
        Real.exp (2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ)) := by
  unfold stapledBlockKer
  constructor
  · calc Real.exp (-(2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ)))
        = ∏ _ℓ : Link4D Nc, Real.exp (-(2 * (|a| * b))) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          congr 1
          ring
      _ ≤ ∏ ℓ : Link4D Nc, stapledLinkKer G s a U ℓ (V ℓ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
            fun ℓ _ ↦ (stapledLinkKer_two_sided G hs hb a U ℓ (V ℓ)).1
  · calc ∏ ℓ : Link4D Nc, stapledLinkKer G s a U ℓ (V ℓ)
        ≤ ∏ _ℓ : Link4D Nc, Real.exp (2 * (|a| * b)) :=
          Finset.prod_le_prod₀ (fun ℓ _ ↦ (stapledLinkKer_pos G hs a U ℓ (V ℓ)).le)
            fun ℓ _ ↦ (stapledLinkKer_two_sided G hs hb a U ℓ (V ℓ)).2
      _ = Real.exp (2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          congr 1
          ring

/-- **`WRC3`.** The blocked weight of a continuous non-negative weight lies between the two
    multiples of its integral given by the bounds of the block kernel. -/
theorem blockWeight_two_sided
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (a : ℝ)
    {w : (Link4D Nf → G) → ℝ} (hw : Continuous w) (hw0 : ∀ U, 0 ≤ w U)
    (V : Link4D Nc → G) :
    Real.exp (-(2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ))) *
        ∫ U, w U ∂(linkHaar4D G Nf) ≤
      ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U ∂(linkHaar4D G Nf) ∧
    ∫ U, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U ∂(linkHaar4D G Nf) ≤
      Real.exp (2 * (|a| * b) * (Fintype.card (Link4D Nc) : ℝ)) *
        ∫ U, w U ∂(linkHaar4D G Nf) := by
  have hKw : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U :=
    (continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V).mul hw
  have hint_Kw : Integrable (fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * w U) (linkHaar4D G Nf) :=
    hKw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_w : Integrable w (linkHaar4D G Nf) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hint_w.const_mul _) hint_Kw
      fun U ↦ mul_le_mul_of_nonneg_right (stapledBlockKer_two_sided G hs hb a U V).1 (hw0 U)
  · rw [← integral_const_mul]
    exact integral_mono hint_Kw (hint_w.const_mul _)
      fun U ↦ mul_le_mul_of_nonneg_right (stapledBlockKer_two_sided G hs hb a U V).2 (hw0 U)

/-! ## Section 2 (`WRC4`). A record of the window from a box with a small defect -/

/-- The dressed weight is positive. -/
private lemma dressedBoltzmann4D_pos_wrc {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β c : ℝ) (K : (Link4D N → G) → ℝ) (V : Link4D N → G) :
    0 < dressedBoltzmann4D s β c K V := by
  unfold dressedBoltzmann4D wilsonBoltzmann4D
  positivity

/-- The dressed partition function is non-negative. -/
private lemma dressedPartition4D_nonneg_wrc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β c : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (K : (Link4D N → G) → ℝ) :
    0 ≤ dressedPartition4D G s β c N K := by
  unfold dressedPartition4D
  exact integral_nonneg fun V ↦ (dressedBoltzmann4D_pos_wrc s β c K V).le

/-- The dressed weight with no Wilson term and no rectangle term is the exponential of its
    polymer term. -/
private lemma dressedBoltzmann4D_zero_zero {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (K : (Link4D N → G) → ℝ) (V : Link4D N → G) :
    dressedBoltzmann4D s 0 0 K V = Real.exp (K V) := by
  unfold dressedBoltzmann4D symanzikPolymerTilt wilsonBoltzmann4D wilsonAction4D
  simp only [zero_mul, Real.exp_zero, one_mul, zero_add]

/-- **`WRC4`.** For a bare coupling at which the box of the side `2 M₀` has a defect of at most
    `1 / 2560` in size, and a small sharpness: a record at the side `M₀` with one blocking of
    that sharpness, the effective coupling `0`, no rectangle term and no patch potential, in the
    tube of the window `[0, β_target]`. -/
theorem exists_windowRecord_of_small_defect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀) (M₀ : ℕ) [NeZero M₀]
    {B_Φ C_rect β_target β a : ℝ} (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (htarget : 0 ≤ β_target) (hβ : 0 ≤ β) (ha : 0 < a)
    (hεh : 2 * (a * (d : ℝ)) * (Fintype.card (Link4D (boxHalf4D M₀)) : ℝ) ≤ 1 / 2560)
    (hεf : 2 * (a * (d : ℝ)) * (Fintype.card (Link4D (boxFull4D M₀)) : ℝ) ≤ 1 / 2560)
    (hD : |swapDefect4D G F.wilsonPlaq β (2 * M₀)| ≤ 1 / 2560) :
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.β_bare = β ∧ T.sharpnesses = [a] ∧ T.β_eff = 0 ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ 0 β_target C_rect T := by
  have hs : Continuous F.wilsonPlaq := F.continuous_wilsonPlaq
  have hb : ∀ g, |F.wilsonPlaq g| ≤ (d : ℝ) := fun g ↦ abs_charPlaq_le_dim G F.rep g
  have habs : |a| = a := abs_of_pos ha
  -- the two partition functions of Wilson's weight at the side `2 M₀`
  let Zh : ℝ :=
    ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U ∂(linkHaar4D G (boxHalf4D (2 * M₀)))
  let Zf : ℝ :=
    ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U ∂(linkHaar4D G (boxFull4D (2 * M₀)))
  have hZh : 0 < Zh := wilsonPartition4D_pos G hs β (boxHalf4D (2 * M₀))
  have hZf : 0 < Zf := wilsonPartition4D_pos G hs β (boxFull4D (2 * M₀))
  have hDeq : swapDefect4D G F.wilsonPlaq β (2 * M₀) = 2 * Real.log Zh - Real.log Zf :=
    (GradedBridgeReduction4D.theoryDefect_wilsonTheory G hs hβ (2 * M₀)).symm
  -- the theory after one blocking of sharpness `a`
  let S : GradedBridgeReduction4D.SideTheory G :=
    GradedBridgeReduction4D.blockAlong G hs [a]
      (GradedBridgeReduction4D.wilsonTheory G hs β)
  have hhalf : ∀ V : Link4D (boxHalf4D M₀) → G, (S M₀).half V =
      ∫ U, stapledBlockKer G (Nf := boxHalf4D (2 * M₀)) (Nc := boxHalf4D M₀)
        F.wilsonPlaq a U V * wilsonBoltzmann4D F.wilsonPlaq β U
        ∂(linkHaar4D G (boxHalf4D (2 * M₀))) := fun _ ↦ rfl
  have hfull : ∀ V : Link4D (boxFull4D M₀) → G, (S M₀).full V =
      ∫ U, stapledBlockKer G (Nf := boxFull4D (2 * M₀)) (Nc := boxFull4D M₀)
        F.wilsonPlaq a U V * wilsonBoltzmann4D F.wilsonPlaq β U
        ∂(linkHaar4D G (boxFull4D (2 * M₀))) := fun _ ↦ rfl
  have hbd_h : ∀ V : Link4D (boxHalf4D M₀) → G,
      Real.exp (-(1 / 2560)) * Zh ≤ (S M₀).half V ∧
        (S M₀).half V ≤ Real.exp (1 / 2560) * Zh := by
    intro V
    obtain ⟨hlo, hhi⟩ := blockWeight_two_sided G (Nf := boxHalf4D (2 * M₀))
      (Nc := boxHalf4D M₀) hs hb a
      (continuous_wilsonBoltzmann4D G (N := boxHalf4D (2 * M₀)) hs β)
      (fun U ↦ (Real.exp_pos _).le) V
    rw [habs] at hlo hhi
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg hεh)) hZh.le) hlo,
      le_trans hhi (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hεh) hZh.le)⟩
  have hbd_f : ∀ V : Link4D (boxFull4D M₀) → G,
      Real.exp (-(1 / 2560)) * Zf ≤ (S M₀).full V ∧
        (S M₀).full V ≤ Real.exp (1 / 2560) * Zf := by
    intro V
    obtain ⟨hlo, hhi⟩ := blockWeight_two_sided G (Nf := boxFull4D (2 * M₀))
      (Nc := boxFull4D M₀) hs hb a
      (continuous_wilsonBoltzmann4D G (N := boxFull4D (2 * M₀)) hs β)
      (fun U ↦ (Real.exp_pos _).le) V
    rw [habs] at hlo hhi
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg hεf)) hZf.le) hlo,
      le_trans hhi (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hεf) hZf.le)⟩
  have hpos_h : ∀ V : Link4D (boxHalf4D M₀) → G, 0 < (S M₀).half V := fun V ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZh) (hbd_h V).1
  have hpos_f : ∀ V : Link4D (boxFull4D M₀) → G, 0 < (S M₀).full V := fun V ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZf) (hbd_f V).1
  have hRh : ∀ V : Link4D (boxHalf4D M₀) → G,
      |Real.log ((S M₀).half V / Zh)| ≤ 1 / 2560 := by
    intro V
    obtain ⟨hlo, hhi⟩ := hbd_h V
    have hq_pos : 0 < (S M₀).half V / Zh := div_pos (hpos_h V) hZh
    rw [abs_le]
    constructor
    · rw [Real.le_log_iff_exp_le hq_pos, le_div_iff₀ hZh]
      exact hlo
    · rw [Real.log_le_iff_le_exp hq_pos, div_le_iff₀ hZh]
      exact hhi
  have hRf : ∀ V : Link4D (boxFull4D M₀) → G,
      |Real.log ((S M₀).full V / Zh ^ 2)| ≤ 1 / 1280 := by
    intro V
    obtain ⟨hlo, hhi⟩ := hbd_f V
    have hfV := hpos_f V
    have hq_pos : 0 < (S M₀).full V / Zf := div_pos hfV hZf
    have h1 : |Real.log ((S M₀).full V / Zf)| ≤ 1 / 2560 := by
      rw [abs_le]
      constructor
      · rw [Real.le_log_iff_exp_le hq_pos, le_div_iff₀ hZf]
        exact hlo
      · rw [Real.log_le_iff_le_exp hq_pos, div_le_iff₀ hZf]
        exact hhi
    have hsplit : Real.log ((S M₀).full V / Zh ^ 2) =
        Real.log ((S M₀).full V / Zf) - swapDefect4D G F.wilsonPlaq β (2 * M₀) := by
      rw [hDeq, Real.log_div hfV.ne' (pow_pos hZh 2).ne', Real.log_div hfV.ne' hZf.ne',
        Real.log_pow]
      push_cast
      ring
    rw [hsplit]
    calc |Real.log ((S M₀).full V / Zf) - swapDefect4D G F.wilsonPlaq β (2 * M₀)|
        ≤ |Real.log ((S M₀).full V / Zf)| + |swapDefect4D G F.wilsonPlaq β (2 * M₀)| :=
          abs_sub _ _
      _ ≤ 1 / 2560 + 1 / 2560 := add_le_add h1 hD
      _ = 1 / 1280 := by norm_num
  have hZh_ne : Zh ≠ 0 := hZh.ne'
  let T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀ :=
    { sideTheory := S
      β_eff := 0
      c_rect := 0
      Φ_loc := fun _ ↦ 0
      hΦ_cont := continuous_const
      hΦ_gi := fun _ _ ↦ rfl
      β_bare := β
      hβ_bare := hβ
      sharpnesses := [a]
      hsharp_pos := fun x hx ↦ by
        rw [List.mem_singleton] at hx
        rw [hx]
        exact ha
      hpush := rfl
      z_half := Zh
      hz_half_pos := hZh
      R_wrap_h := fun V ↦ Real.log ((S M₀).half V / Zh)
      R_wrap_f := fun V ↦ Real.log ((S M₀).full V / Zh ^ 2)
      E_lf_h := fun _ ↦ 0
      E_lf_f := fun _ ↦ 0
      hR_h_cont := ((S M₀).half_cont.div_const _).log
        fun V ↦ (div_pos (hpos_h V) hZh).ne'
      hR_f_cont := ((S M₀).full_cont.div_const _).log
        fun V ↦ (div_pos (hpos_f V) (pow_pos hZh 2)).ne'
      hE_h_cont := continuous_const
      hE_f_cont := continuous_const
      hdensity_half := fun U ↦ by
        simp only [dressedBoltzmann4D_zero_zero, add_zero]
        unfold localPatchAction4D
        simp only [Finset.sum_const_zero, zero_add]
        rw [Real.exp_log (div_pos (hpos_h U) hZh), mul_comm, div_mul_cancel₀ _ hZh_ne]
      hdensity_full := fun V ↦ by
        simp only [dressedBoltzmann4D_zero_zero, add_zero]
        unfold localPatchAction4D
        simp only [Finset.sum_const_zero, zero_add]
        rw [Real.exp_log (div_pos (hpos_f V) (pow_pos hZh 2)), mul_comm,
          div_mul_cancel₀ _ (pow_pos hZh 2).ne'] }
  refine ⟨T, rfl, rfl, rfl, ?_⟩
  exact
    { hr₀ := hr₀
      hBΦ_nn := hBΦ
      hβ_lo := le_refl (0 : ℝ)
      hβ_hi := htarget
      hrect_bd := by
        change |(0 : ℝ)| ≤ C_rect
        rw [abs_zero]
        exact hC_rect
      hΦ_bd := fun _ ↦ by
        change |(0 : ℝ)| ≤ B_Φ
        rw [abs_zero]
        exact hBΦ
      hRw_h_bd := hRh
      hRw_f_bd := hRf
      hElf_h_l1 := by
        change ∫ _U : Link4D (boxHalf4D M₀) → G, |(0 : ℝ)| ∂(linkHaar4D G (boxHalf4D M₀)) ≤ _
        simp only [abs_zero, integral_zero]
        exact mul_nonneg (by norm_num)
          (mul_nonneg hZh.le (dressedPartition4D_nonneg_wrc G _ _ _ _ _))
      hElf_f_l1 := by
        change ∫ _V : Link4D (boxFull4D M₀) → G, |(0 : ℝ)| ∂(linkHaar4D G (boxFull4D M₀)) ≤ _
        simp only [abs_zero, integral_zero]
        exact mul_nonneg (by norm_num)
          (mul_nonneg (pow_pos hZh 2).le (dressedPartition4D_nonneg_wrc G _ _ _ _ _)) }

/-! ## Section 3 (`WRC5`, `WRC6`). The defect at the doubled sides, and the equivalence -/

/-- A positive sharpness that meets two inequalities of the form of `WRC4`. -/
private lemma exists_small_sharpness {d ch cf : ℝ} (hd : 0 ≤ d) (hch : 0 ≤ ch)
    (hcf : 0 ≤ cf) :
    ∃ a : ℝ, 0 < a ∧ 2 * (a * d) * ch ≤ 1 / 2560 ∧ 2 * (a * d) * cf ≤ 1 / 2560 := by
  have hden : (0 : ℝ) < 5120 * (d + 1) * (ch + cf + 1) := by positivity
  refine ⟨1 / (5120 * (d + 1) * (ch + cf + 1)), one_div_pos.mpr hden, ?_, ?_⟩
  · have hkey : 2 * (1 / (5120 * (d + 1) * (ch + cf + 1)) * d) * ch =
        2 * d * ch / (5120 * (d + 1) * (ch + cf + 1)) := by ring
    rw [hkey, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2560)]
    nlinarith [mul_nonneg hd hch, mul_nonneg hd hcf]
  · have hkey : 2 * (1 / (5120 * (d + 1) * (ch + cf + 1)) * d) * cf =
        2 * d * cf / (5120 * (d + 1) * (ch + cf + 1)) := by ring
    rw [hkey, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2560)]
    nlinarith [mul_nonneg hd hch, mul_nonneg hd hcf]

/-- **`WRC5`.** A cold box of the side `N` gives a defect between `0` and `1 / 10240` at every
    side `2 ^ j * N` with `j ≥ 3`. -/
theorem swapDefect4D_two_pow_mul_le_of_cold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ)
    (h : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    ∀ j : ℕ, 3 ≤ j →
      0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ j * N) ∧
        swapDefect4D G (charPlaq G R) β (2 ^ j * N) ≤ 1 / 10240 := by
  have hnn : ∀ M : ℕ, 0 ≤ swapDefect4D G (charPlaq G R) β M := fun M ↦
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β M
  have hstep : ∀ (M : ℕ) {c : ℝ}, c ≤ 1 / 60 →
      swapDefect4D G (charPlaq G R) β M ≤ c →
      swapDefect4D G (charPlaq G R) β (2 * M) ≤ 40 * c ^ 2 := by
    intro M c hc hM
    refine (swapDefect4D_double_le_sq_of_le_one_sixtieth G R β M (hM.trans hc)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hnn M) hM 2) (by norm_num)
  have h1 : swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 160 :=
    (hstep N (by norm_num) h).trans (by norm_num)
  have h2 : swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤ 1 / 640 :=
    (hstep (2 * N) (by norm_num) h1).trans (by norm_num)
  have h3 : swapDefect4D G (charPlaq G R) β (2 * (2 * (2 * N))) ≤ 1 / 10240 :=
    (hstep (2 * (2 * N)) (by norm_num) h2).trans (by norm_num)
  intro j hj
  refine ⟨hnn _, ?_⟩
  induction j, hj using Nat.le_induction with
  | base =>
    have he : 2 ^ 3 * N = 2 * (2 * (2 * N)) := by ring
    rw [he]
    exact h3
  | succ k _ ih =>
    have he : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
    rw [he]
    exact (hstep (2 ^ k * N) (by norm_num) ih).trans (by norm_num)

/-- **`WRC6`.** Where the graded Dobrushin constant of the tube is at most `1 - γ₀`: `(UNB)`
    holds if and only if there are records of the window `[0, β_target]`, at sides from some
    side on, at bare couplings as large as asked. -/
theorem unboundedCold_iff_windowRecords
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect) (htarget : 0 ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      (UnboundedCold (swapDefect4D G F.wilsonPlaq) ↔
        ∀ B : ℝ, ∃ M₀ : ℕ, ∃ _ : NeZero M₀, M_min ≤ M₀ ∧
          ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
            B ≤ T.β_bare ∧
            InGeneralRangeCoupledExitTube G F r₀ B_Φ 0 β_target C_rect T) := by
  obtain ⟨M_min, h8, h3, hunb⟩ :=
    unboundedCold_of_windowRecords G F r₀ hr₀ hBΦ hC_rect le_rfl htarget hρ0 hρ1 hγ₀ hγ₀_1
      hsmall
  refine ⟨M_min, h8, h3, ⟨fun hU B ↦ ?_, hunb⟩⟩
  obtain ⟨β, hβB, N, hN, hcold⟩ := hU (max B 0)
  have hβ0 : 0 ≤ β := (le_max_right B 0).trans hβB
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  rw [hplaq] at hcold
  -- the side of the record, and the defect at twice that side
  have hM₀_pos : 0 < 2 ^ (M_min + 2) * N := Nat.mul_pos (Nat.two_pow_pos _) hN
  have hne : NeZero (2 ^ (M_min + 2) * N) := ⟨hM₀_pos.ne'⟩
  have hM_ge : M_min ≤ 2 ^ (M_min + 2) * N := by
    have h1 : M_min < 2 ^ M_min := Nat.lt_two_pow_self
    have h2 : 2 ^ M_min ≤ 2 ^ (M_min + 2) := Nat.pow_le_pow_right two_pos (by omega)
    calc M_min ≤ 2 ^ (M_min + 2) := (h1.le.trans h2)
      _ = 2 ^ (M_min + 2) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (M_min + 2) * N := Nat.mul_le_mul_left _ hN
  have hdbl := swapDefect4D_two_pow_mul_le_of_cold G F.rep β N hcold (M_min + 3) (by omega)
  have he : 2 ^ (M_min + 3) * N = 2 * (2 ^ (M_min + 2) * N) := by ring
  rw [he, ← hplaq] at hdbl
  have hD : |swapDefect4D G F.wilsonPlaq β (2 * (2 ^ (M_min + 2) * N))| ≤ 1 / 2560 := by
    rw [abs_of_nonneg hdbl.1]
    exact hdbl.2.trans (by norm_num)
  -- a sharpness that meets the two inequalities of `WRC4`
  obtain ⟨a, ha, hah, haf⟩ := exists_small_sharpness (Nat.cast_nonneg d)
    (Nat.cast_nonneg (Fintype.card (Link4D (boxHalf4D (2 ^ (M_min + 2) * N)))))
    (Nat.cast_nonneg (Fintype.card (Link4D (boxFull4D (2 ^ (M_min + 2) * N)))))
  obtain ⟨T, hTb, _, _, hT⟩ :=
    exists_windowRecord_of_small_defect G F r₀ hr₀ (2 ^ (M_min + 2) * N) hBΦ hC_rect htarget
      hβ0 ha hah haf hD
  refine ⟨2 ^ (M_min + 2) * N, hne, hM_ge, T, ?_, hT⟩
  rw [hTb]
  exact (le_max_left B 0).trans hβB

end

end Aperanton.WindowRecordOfColdBoxAndUnboundedColdIff4D
