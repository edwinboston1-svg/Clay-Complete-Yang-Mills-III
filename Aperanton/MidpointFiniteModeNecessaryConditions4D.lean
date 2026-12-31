/-
  Aperanton.MidpointFiniteModeNecessaryConditions4D
  What every filling of the fifth statement must exhibit: asymptotic equality of the conditioned
  midpoint correlators at orthogonally related grid tuples, and a polylogarithmic bound on shells.
-/
import Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D

set_option linter.style.header false

/-
# Necessary conditions of the finite-mode O(4) midpoint statement (the fifth named statement)

WHAT IT PROVES, FROM WHICH HYPOTHESES, ON WHICH DOMAIN.

(1) `finiteMode_asymptotic_o4_equivariance`. FROM `SpanningCutSetFiniteModeO4MidpointHyp`
    alone: for every arity `k >= 2`, separation and radius there are a small-field level and
    a sequence tending to 0 such that, eventually along the schedule, the conditioned
    `k`-point correlators of Wilson's weight at two tuples of grid midpoints of the shell that
    are carried one to the other by one orthogonal matrix differ by at most that sequence.
    Every filling of the statement has this consequence.
(2) `finiteMode_polylog_bound_on_shells`. FROM the same hypothesis: the conditioned midpoint
    correlators on the shell are bounded by a constant times a power of `1 + |log a_m|`.
(3) `finiteMode_of_vanishing_on_shells`. The statement itself FROM the vanishing of the
    conditioned midpoint correlators on every shell (the empty family of kernels): where
    the correlators tend to 0 the statement has no content.

DOMAIN: every compact second countable Hausdorff group with a faithful carrier, every base
side, every exponent sequence, every schedule. The objects are the library's own
(`ymExpect4D` through `condSiteCorrSitesMid4D`, `spanningCutSetGoodEvent4D`,
`faithfulRescaledCubeField`). Nothing here proves the statement on a cold schedule.
-/

namespace Aperanton.MidpointFiniteModeNecessaryConditions4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D

noncomputable section

/-- Two numbers within `e` of one number are within `2 e` of each other. -/
theorem abs_sub_le_two_mul {A B S S' e : ℝ} (h1 : |A - S| ≤ e) (h2 : |B - S'| ≤ e)
    (hS : S' = S) : |A - B| ≤ 2 * e := by
  subst hS
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- **(1)** Every filling of the finite-mode midpoint statement makes the conditioned midpoint
    correlators asymptotically equal at tuples of grid midpoints related by an orthogonal
    matrix. -/
theorem finiteMode_asymptotic_o4_equivariance
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hmode : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc) :
    ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
      ∃ (ε₀ : ℝ) (ε_eq : ℕ → ℝ), 0 < ε₀ ∧ (∀ m : ℕ, 0 ≤ ε_eq m) ∧
        Tendsto ε_eq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          ∀ (n n' : Fin k → Fin 4 → ℤ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n' =
              o4EquivN k Q (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n) →
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k,
              euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n' ∈ offDiagShell4D k δ →
            (∀ i : Fin k,
              euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n' i) ≤ R_s ^ 2) →
            |condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (dyadicConfBase M₁ m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (dyadicConfBase M₁ m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n' i))| ≤ ε_eq m := by
  intro k hk δ R_s hδ hRs
  obtain ⟨ε₀, L, K_base, α, ε_sym, C_α, p_k, hε₀, hε_nn, hε_zero, _, hK_inv, _, hev⟩ :=
    hmode hk hδ hRs
  refine ⟨ε₀, fun m ↦ 2 * ε_sym m, hε₀, fun m ↦ mul_nonneg zero_le_two (hε_nn m), ?_, ?_⟩
  · have h := hε_zero.const_mul 2
    rwa [mul_zero] at h
  · filter_upwards [hev] with m ⟨_, hsym⟩ n n' Q hrot hn1 hn2 hn1' hn2'
    have h1 := hsym n hn1 hn2
    have h2 := hsym n' hn1' hn2'
    have hsum : (∑ l : Fin L, α m l *
          K_base l (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n')) =
        ∑ l : Fin L, α m l * K_base l (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hrot, hK_inv l Q]
    exact abs_sub_le_two_mul h1 h2 hsum

/-- **(2)** Every filling of the finite-mode midpoint statement bounds the conditioned
    midpoint correlators on the shell by a power of the logarithm of the spacing. -/
theorem finiteMode_polylog_bound_on_shells
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hmode : SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc) :
    ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
      ∃ (ε₀ C_bd : ℝ) (p : ℕ), 0 < ε₀ ∧ 0 ≤ C_bd ∧
        ∀ᶠ m : ℕ in atTop, ∀ n : Fin k → Fin 4 → ℤ,
          gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
          (∀ i : Fin k,
            euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
          |condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i))| ≤
            C_bd * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p := by
  intro k hk δ R_s hδ hRs
  obtain ⟨ε₀, L, K_base, α, ε_sym, C_α, p_k, hε₀, hε_nn, hε_zero, hCα_nn, hK_inv, hK_cd2,
    hev⟩ := hmode hk hδ hRs
  have hjet : ∀ l : Fin L, ∃ B_l : ℝ, 0 ≤ B_l ∧
      ∀ y ∈ offDiagShell4D k δ, (∀ i : Fin k, euclidNormSq4 (y i) ≤ R_s ^ 2) →
        |K_base l y| ≤ B_l ∧ ‖fderiv ℝ (K_base l) y‖ ≤ B_l ∧
          ‖fderiv ℝ (fderiv ℝ (K_base l)) y‖ ≤ B_l :=
    fun l ↦ compactOffDiagShell_c2_jet_bound k hδ hRs (K_base l) (hK_cd2 l)
  choose B hB_nn hB_bd using hjet
  have hBsum_nn : 0 ≤ ∑ l : Fin L, B l := Finset.sum_nonneg fun l _ ↦ hB_nn l
  refine ⟨ε₀, C_α * (∑ l : Fin L, B l) + 1, p_k, hε₀,
    add_nonneg (mul_nonneg hCα_nn hBsum_nn) zero_le_one, ?_⟩
  filter_upwards [hev, hε_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with m ⟨hα, hsym⟩ hε1 n hn1 hn2
  have h1 := hsym n hn1 hn2
  have hW1 : (1 : ℝ) ≤ (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k :=
    one_le_pow₀ (by linarith [abs_nonneg (Real.log (twoLoopSpacing ℓ_conf M₁ m))])
  have hW0 : (0 : ℝ) ≤ (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k :=
    le_trans zero_le_one hW1
  have hS : |∑ l : Fin L, α m l *
        K_base l (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
      C_α * (∑ l : Fin L, B l) * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k := by
    calc |∑ l : Fin L, α m l * K_base l (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)|
        ≤ ∑ l : Fin L,
            |α m l * K_base l (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin L,
            (C_α * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) * B l :=
          Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hα l) (hB_bd l _ hn1 hn2).1 (abs_nonneg _)
              (mul_nonneg hCα_nn hW0)
      _ = C_α * (∑ l : Fin L, B l) *
            (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k := by
          rw [← Finset.mul_sum]; ring
  have hε1' : ε_sym m ≤ 1 := hε1
  have h1' := abs_le.mp h1
  have hS' := abs_le.mp hS
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, hS'.1, hS'.2, hW1, hε1']

/-- **(3)** Where the conditioned midpoint correlators tend to 0 on every shell, the
    finite-mode midpoint statement holds with the empty family of kernels. -/
theorem finiteMode_of_vanishing_on_shells
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hvan : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ}, 0 < δ → 0 < R_s →
      ∃ (ε₀ : ℝ) (ε_van : ℕ → ℝ), 0 < ε₀ ∧ (∀ m : ℕ, 0 ≤ ε_van m) ∧
        Tendsto ε_van atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ n : Fin k → Fin 4 → ℤ,
          gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
          (∀ i : Fin k,
            euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
          |condSiteCorrSitesMid4D G_sc F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                (dyadicConfBase M₁ m))
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i))| ≤ ε_van m) :
    SpanningCutSetFiniteModeO4MidpointHyp F_sc ℓ_conf M₁ K β_sc := by
  intro k hk δ R_s hδ hRs
  obtain ⟨ε₀, ε_van, hε₀, hnn, hzero, hev⟩ := hvan hk hδ hRs
  refine ⟨ε₀, 0, fun l ↦ Fin.elim0 l, fun _ l ↦ Fin.elim0 l, ε_van, 0, 0, hε₀, hnn, hzero,
    le_refl _, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
  filter_upwards [hev] with m hm
  refine ⟨fun l ↦ Fin.elim0 l, fun n hn1 hn2 ↦ ?_⟩
  have h := hm n hn1 hn2
  simpa using h

end

end Aperanton.MidpointFiniteModeNecessaryConditions4D
