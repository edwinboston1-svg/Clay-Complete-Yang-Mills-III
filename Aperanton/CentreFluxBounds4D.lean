/-
  Aperanton/CentreFluxBounds4D.lean -- THE FREE ENERGY OF A CENTRE TWIST IS NOT NEGATIVE, AND THE
  BRACKET OF THE RATIOS OF THE SECTORS IS BOUNDED AT EVERY COUPLING.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  sections 30 and 30.1 (staked before this module, commits bd01eb8f1b and 77b1e858f1).

  For every compact group `G`, every continuous class function `s` with `s u⁻¹ = s u`, every
  coupling and every periodic lattice:

  CB0.  ONE OBJECT.  `Zt_mulSingle_eq_sheet`: the twist of `CentreFluxSwapSplit4D` put on one plane
        `(0, ν)` is the sheet twist `AntiphonaMasseySatake.ymTwistedSheetZ4D` of the kernel.
  CB1.  `twBoltzmann_eq_mul_twRatio`.
  CB2.  `twPartition_timeTwist_step`: a central twist may sit on the step `0 → 1` or on the step
        `-1 → 0`.
  CB3.  `Zt_inv`: a central twist and its inverse have the same partition function.
  CB4.  `Zt_le`: ON A TORUS WITH AN EVEN TIME SIDE A CENTRAL TWIST DOES NOT RAISE THE PARTITION
        FUNCTION.
  CB5.  `abs_sector_le_sector_zero`, `wilsonPartition4D_le_card_mul_sector_zero`,
        `one_add_fluxSum_le_card`, on every lattice.
  CB6.  On a torus with an even time side: `sector_zero_le`, `fluxSum_nonneg`, `ratio_mem_Icc`.
  CB7.  `flux_bracket_le_two_log_card` (at every coupling and every side),
        `swapDefect4D_le_neutral_add_two_log_card`, and for an even side
        `neg_log_card_le_flux_bracket`, `neutral_le_swapDefect4D_add_log_card`.

  What is NOT in this module.  Any bound `wilsonPartition4D - Zt z ≤ ε`; CB4 on a torus with an odd
  time side; any ratio under one; `(UNB)`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxSwapSplit4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.CentreFluxBounds4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.CentreFluxSwapSplit4D

noncomputable section

/-! ## CB1. The twisted weight is the weight times the ratio -/

lemma twBoltzmann_eq_mul_twRatio {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (β : ℝ) (ζ : Plaquette4D N → G) (U : Link4D N → G) :
    twBoltzmann s β ζ U = wilsonBoltzmann4D s β U * twRatio s β ζ U := by
  unfold twBoltzmann wilsonBoltzmann4D wilsonAction4D twRatio
  rw [← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
  ring

section Partition

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## CB0. One object -/

/-- **CB0, ONE OBJECT**: the twist of the time step, put on the one plane `(0, ν)`, is the sheet
twist of `AntiphonaMasseySatake`. -/
theorem Zt_mulSingle_eq_sheet (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ν : Fin 4) (hν : ν ≠ 0) (z : G) :
    Zt G s β N (Pi.mulSingle ν z) =
      AntiphonaMasseySatake.ymTwistedSheetZ4D G N s β 0 ν 0 0 z := by
  unfold Zt twPartition AntiphonaMasseySatake.ymTwistedSheetZ4D
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  show twBoltzmann s β (timeTwist 0 (Pi.mulSingle ν z)) U =
    Real.exp (β * ∑ p : Plaquette4D N,
      s (AntiphonaMasseySatake.twistedPlaqHolonomy4D 0 ν 0 0 z U p))
  unfold twBoltzmann
  refine congrArg Real.exp (congrArg (fun t ↦ β * t) (Finset.sum_congr rfl fun p _ ↦ ?_))
  refine congrArg s ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  rw [timeTwist_apply]
  have hsheet : AntiphonaMasseySatake.twistedPlaqHolonomy4D 0 ν 0 0 z U
        ((x, ⟨(a, b), hab⟩) : Plaquette4D N) =
      if a = 0 ∧ b = ν ∧ x 0 = 0 ∧ x ν = 0 then
        z * plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩)
      else plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩) := rfl
  rw [hsheet]
  by_cases hc : a = 0 ∧ b = ν ∧ x 0 = 0 ∧ x ν = 0
  · obtain ⟨ha, hb, h0, hxν⟩ := hc
    have hc' : a = 0 ∧ x 0 = 0 ∧ x b = 0 := ⟨ha, h0, by rw [hb]; exact hxν⟩
    have e : (Pi.mulSingle ν z : Fin 4 → G) b = z := by
      rw [hb]
      exact Pi.mulSingle_eq_same (M := fun _ : Fin 4 ↦ G) ν z
    rw [ite_eq_left hc', ite_eq_left ⟨ha, hb, h0, hxν⟩, e]
  · rw [ite_eq_right hc]
    by_cases hc' : a = 0 ∧ x 0 = 0 ∧ x b = 0
    · have hbν : b ≠ ν := fun h ↦ hc ⟨hc'.1, h, hc'.2.1, by rw [← h]; exact hc'.2.2⟩
      rw [ite_eq_left hc', Pi.mulSingle_eq_of_ne hbν, one_mul]
    · rw [ite_eq_right hc', one_mul]

/-! ## CB2. The twist may sit on either of two neighbouring steps -/

/-- **CB2**: a central twist of the step `0 → 1` and the same twist of the step `-1 → 0` have the
same partition function. -/
theorem twPartition_timeTwist_step {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (w : Fin 4 → G) (hw : ∀ ν, w ν ∈ Subgroup.center G) :
    twPartition G s β N (timeTwist 0 w) = twPartition G s β N (timeTwist (-1) w) := by
  have hm : ∀ e : Link4D N, sliceField w e ∈ Subgroup.center G :=
    fun e ↦ sliceField_mem_center hw e
  rw [twPartition_coboundary G hs β N (timeTwist 0 w) (sliceField w) hm]
  refine congrArg (twPartition G s β N) ?_
  funext p
  show timeTwist 0 w p * plaquetteHolonomy4D (sliceField w) p = timeTwist (-1) w p
  rw [plaquetteHolonomy4D_sliceField w hw p]
  have hc := central_comm (timeTwist_mem_center (N := N) 0 hw p) (timeTwist (-1) w p)
  calc timeTwist 0 w p * (timeTwist (-1) w p * (timeTwist 0 w p)⁻¹)
      = (timeTwist 0 w p * timeTwist (-1) w p) * (timeTwist 0 w p)⁻¹ := by group
    _ = (timeTwist (-1) w p * timeTwist 0 w p) * (timeTwist 0 w p)⁻¹ := by rw [hc]
    _ = timeTwist (-1) w p := by group

/-! ## CB3. The twist and its inverse -/

/-- The expectation of the ratio of a twist is the ratio of the partition functions. -/
lemma ymExpect4D_twRatio {s : G → ℝ} (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) :
    ymExpect4D G s β N (twRatio s β ζ) =
      twPartition G s β N ζ / wilsonPartition4D G s β N := by
  unfold ymExpect4D twPartition
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact (twBoltzmann_eq_mul_twRatio s β ζ U).symm

/-- **CB3**: a central twist and its inverse have the same partition function, on every lattice. -/
theorem Zt_inv {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (z : Fin 4 → G) (hz : ∀ ν, z ν ∈ Subgroup.center G) :
    Zt G s β N z⁻¹ = Zt G s β N z := by
  have hZ := wilsonPartition4D_pos G hs β N
  have h1 := ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (twRatio s β (timeTwist 0 z))
  have e2 : (fun U : Link4D N → G ↦ twRatio s β (timeTwist 0 z) (reflLinkConfig0 U)) =
      twRatio s β (timeTwist (-1) z⁻¹) := by
    funext U
    exact twRatio_refl hs_conj hs_inv β hz U
  rw [e2, ymExpect4D_twRatio, ymExpect4D_twRatio] at h1
  have h2 : twPartition G s β N (timeTwist (-1) z⁻¹) = twPartition G s β N (timeTwist 0 z) :=
    (div_left_inj' hZ.ne').mp h1
  have hzi : ∀ ν, z⁻¹ ν ∈ Subgroup.center G := fun ν ↦ inv_mem (hz ν)
  unfold Zt
  rw [twPartition_timeTwist_step G hs β N z⁻¹ hzi, h2]

/-! ## CB4. The free energy of a centre twist is not negative -/

/-- **CB4, THE FREE ENERGY OF A CENTRE TWIST IS NOT NEGATIVE.**  On a torus with an even time
side a central twist does not raise the partition function. -/
theorem Zt_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (z : Fin 4 → G)
    (hz : ∀ ν, z ν ∈ Subgroup.center G) :
    Zt G s β N z ≤ wilsonPartition4D G s β N := by
  have hzz : ∀ (i : Fin 2) (ν : Fin 4), (![z, 1] : Fin 2 → Fin 4 → G) i ν ∈ Subgroup.center G := by
    intro i ν
    fin_cases i
    · exact hz ν
    · exact one_mem _
  have h := Zt_posDef G hN0 hn hs hs_conj hs_inv β (![z, 1] : Fin 2 → Fin 4 → G) hzz
    (![1, -1] : Fin 2 → ℝ)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, one_mul, mul_inv_cancel, inv_one, neg_mul, mul_neg, neg_neg] at h
  rw [Zt_one, Zt_inv G hs hs_conj hs_inv β N z hz] at h
  linarith

end Partition

/-! ## CB5 to CB7. The sectors and the bracket -/

section Sectors

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **CB5**: on every lattice every sector is under the sector of the trivial character, in
absolute value. -/
theorem abs_sector_le_sector_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (ψ : AddChar A ℂ) :
    |sector G s β N τ ψ| ≤ sector G s β N τ 0 := by
  have hc : (0 : ℝ) ≤ (Fintype.card A : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold sector
  rw [abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc |∑ a : A, (ψ a).re * Zt G s β N (τ a)|
      ≤ ∑ a : A, |(ψ a).re * Zt G s β N (τ a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, ((0 : AddChar A ℂ) a).re * Zt G s β N (τ a) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hZ := Zt_pos G hs β N (τ a)
        have h1 : |(ψ a).re| ≤ 1 :=
          (Complex.abs_re_le_norm (ψ a)).trans (le_of_eq (AddChar.norm_apply ψ a))
        rw [abs_mul, abs_of_pos hZ, AddChar.zero_apply, Complex.one_re, one_mul]
        exact mul_le_of_le_one_left hZ.le h1

/-- **CB5**: the partition function is at most `card A` times the sector of the trivial
character. -/
theorem wilsonPartition4D_le_card_mul_sector_zero {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    wilsonPartition4D G s β N ≤ (Fintype.card A : ℝ) * sector G s β N τ 0 := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hf : ∀ a ∈ (Finset.univ : Finset A),
      0 ≤ ((0 : AddChar A ℂ) a).re * Zt G s β N (τ a) := by
    intro a _
    rw [AddChar.zero_apply, Complex.one_re, one_mul]
    exact (Zt_pos G hs β N (τ a)).le
  have h1 := Finset.single_le_sum hf (Finset.mem_univ (0 : A))
  rw [AddChar.zero_apply, Complex.one_re, one_mul, hτ0, Zt_one] at h1
  unfold sector
  rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
  exact h1

/-- **CB5**: one plus the sum of the ratios is at most `card A`, on every lattice. -/
theorem one_add_fluxSum_le_card {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) :
    1 + fluxSum G s β N τ ≤ (Fintype.card A : ℝ) := by
  have h0 := sector_zero_pos G hs β N τ
  have h1 := wilsonPartition4D_le_card_mul_sector_zero G hs β N τ hτ0
  rw [wilsonPartition4D_eq_sector_mul G hs β N τ hτ0, mul_comm (Fintype.card A : ℝ)] at h1
  exact le_of_mul_le_mul_left h1 h0

/-- **CB6**: on a torus with an even time side the sector of the trivial character is at most the
partition function. -/
theorem sector_zero_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 0 < n) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (τ : A → Fin 4 → G)
    (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) :
    sector G s β N τ 0 ≤ wilsonPartition4D G s β N := by
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ a : A, ((0 : AddChar A ℂ) a).re * Zt G s β N (τ a) ≤
      ∑ _a : A, wilsonPartition4D G s β N := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [AddChar.zero_apply, Complex.one_re, one_mul]
    exact Zt_le G hN0 hn hs hs_conj hs_inv β (τ a) (hτc a)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold sector
  calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ((0 : AddChar A ℂ) a).re * Zt G s β N (τ a)
      ≤ (Fintype.card A : ℝ)⁻¹ * ((Fintype.card A : ℝ) * wilsonPartition4D G s β N) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
    _ = wilsonPartition4D G s β N := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

open Classical in
/-- **CB6**: on a torus with an even time side the sum of the ratios is non-negative. -/
theorem fluxSum_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 0 < n) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (τ : A → Fin 4 → G)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) :
    0 ≤ fluxSum G s β N τ := by
  unfold fluxSum
  refine Finset.sum_nonneg fun ψ _ ↦ div_nonneg ?_ (sector_zero_pos G hs β N τ).le
  exact sector_nonneg G hN0 hn hs hs_conj hs_inv β τ hτadd hτc ψ

/-- **CB6**: on a torus with an even time side every ratio lies in `[0, 1]`. -/
theorem ratio_mem_Icc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 0 < n) {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (τ : A → Fin 4 → G)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G)
    (ψ : AddChar A ℂ) :
    sector G s β N τ ψ / sector G s β N τ 0 ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := sector_zero_pos G hs β N τ
  have hnn := sector_nonneg G hN0 hn hs hs_conj hs_inv β τ hτadd hτc ψ
  have hle := (abs_le.mp (abs_sector_le_sector_zero G hs β N τ ψ)).2
  exact ⟨div_nonneg hnn h0.le, (div_le_one h0).mpr hle⟩

/-- **CB7, THE BRACKET OF THE RATIOS IS BOUNDED AT EVERY COUPLING AND EVERY SIDE**: it is at most
`2 log (card A)`. -/
theorem flux_bracket_le_two_log_card {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) :
    2 * Real.log (1 + fluxSum G s β (boxHalf4D L) τ) -
        Real.log (1 + fluxSum G s β (boxFull4D L) τ) ≤
      2 * Real.log (Fintype.card A : ℝ) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hN0 : boxFull4D L 0 = 2 * L := by simp [boxFull4D]
  have hfull := fluxSum_nonneg G hN0 hL hs hs_conj hs_inv β τ hτadd hτc
  have hpos := one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0
  have hle := one_add_fluxSum_le_card G hs β (boxHalf4D L) τ hτ0
  have h1 : Real.log (1 + fluxSum G s β (boxHalf4D L) τ) ≤ Real.log (Fintype.card A : ℝ) :=
    Real.log_le_log hpos hle
  have h2 : 0 ≤ Real.log (1 + fluxSum G s β (boxFull4D L) τ) := Real.log_nonneg (by linarith)
  linarith

/-- **CB7**: at `β ≥ 0` the swap defect is at most the defect of the sector of the trivial
character plus `2 log (card A)`. -/
theorem swapDefect4D_le_neutral_add_two_log_card {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1)
    (hτadd : ∀ a b, τ (a + b) = τ a * τ b) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) :
    swapDefect4D G s β L ≤
      (2 * Real.log (sector G s β (boxHalf4D L) τ 0) -
          Real.log (sector G s β (boxFull4D L) τ 0)) +
        2 * Real.log (Fintype.card A : ℝ) := by
  rw [swapDefect4D_eq_neutral_add_flux G hs hβ L τ hτ0]
  have h := flux_bracket_le_two_log_card G hs hs_conj hs_inv β L τ hτ0 hτadd hτc
  linarith

/-- **CB7**: for an even side the bracket of the ratios is at least `- log (card A)`. -/
theorem neg_log_card_le_flux_bracket {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (L : ℕ) [NeZero L] {m : ℕ} (hLm : L = 2 * m) (hm : 0 < m) (τ : A → Fin 4 → G)
    (hτ0 : τ 0 = 1) (hτadd : ∀ a b, τ (a + b) = τ a * τ b)
    (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) :
    -Real.log (Fintype.card A : ℝ) ≤
      2 * Real.log (1 + fluxSum G s β (boxHalf4D L) τ) -
        Real.log (1 + fluxSum G s β (boxFull4D L) τ) := by
  have hN0 : boxHalf4D L 0 = 2 * m := by simp [boxHalf4D, hLm]
  have hhalf := fluxSum_nonneg G hN0 hm hs hs_conj hs_inv β τ hτadd hτc
  have hpos := one_add_fluxSum_pos G hs β (boxFull4D L) τ hτ0
  have hle := one_add_fluxSum_le_card G hs β (boxFull4D L) τ hτ0
  have h1 : Real.log (1 + fluxSum G s β (boxFull4D L) τ) ≤ Real.log (Fintype.card A : ℝ) :=
    Real.log_le_log hpos hle
  have h2 : 0 ≤ Real.log (1 + fluxSum G s β (boxHalf4D L) τ) := Real.log_nonneg (by linarith)
  linarith

/-- **CB7**: for an even side and `β ≥ 0` the defect of the sector of the trivial character is at
most the swap defect plus `log (card A)`. -/
theorem neutral_le_swapDefect4D_add_log_card {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {m : ℕ} (hLm : L = 2 * m) (hm : 0 < m)
    (τ : A → Fin 4 → G) (hτ0 : τ 0 = 1) (hτadd : ∀ a b, τ (a + b) = τ a * τ b)
    (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G) :
    2 * Real.log (sector G s β (boxHalf4D L) τ 0) - Real.log (sector G s β (boxFull4D L) τ 0) ≤
      swapDefect4D G s β L + Real.log (Fintype.card A : ℝ) := by
  rw [swapDefect4D_eq_neutral_add_flux G hs hβ L τ hτ0]
  have h := neg_log_card_le_flux_bracket G hs hs_conj hs_inv β L hLm hm τ hτ0 hτadd hτc
  linarith

end Sectors

end

end Aperanton.CentreFluxBounds4D

#print axioms Aperanton.CentreFluxBounds4D.Zt_mulSingle_eq_sheet
#print axioms Aperanton.CentreFluxBounds4D.twPartition_timeTwist_step
#print axioms Aperanton.CentreFluxBounds4D.Zt_inv
#print axioms Aperanton.CentreFluxBounds4D.Zt_le
#print axioms Aperanton.CentreFluxBounds4D.abs_sector_le_sector_zero
#print axioms Aperanton.CentreFluxBounds4D.one_add_fluxSum_le_card
#print axioms Aperanton.CentreFluxBounds4D.ratio_mem_Icc
#print axioms Aperanton.CentreFluxBounds4D.flux_bracket_le_two_log_card
#print axioms Aperanton.CentreFluxBounds4D.swapDefect4D_le_neutral_add_two_log_card
#print axioms Aperanton.CentreFluxBounds4D.neutral_le_swapDefect4D_add_log_card
