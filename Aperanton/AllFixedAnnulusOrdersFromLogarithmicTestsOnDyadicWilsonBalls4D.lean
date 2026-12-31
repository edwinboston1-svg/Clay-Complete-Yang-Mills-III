/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
import Aperanton.MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D
import Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D

/-!
# The fixed orders of the cell field from logarithmic tests

For the kth order only a polynomially capped exponential is needed.
Its exponent stops growing at 4k log r. The onset can depend on k.
The only tests left are above the thermal crossover, at one dyadic
ball per octave. No deletion error remains in the resulting moments.
-/

namespace Aperanton.WilsonLogarithmicTests
noncomputable section
open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.MomentsOfTheAnnulusMeanOfTheCellFieldBelowTheCrossoverForEveryCarrier4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D (inner_radius)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d M : ℕ} [NeZero M]

local notation "Ω" => (Link4D (cube4 M) → G)

/-- A polynomial cap for the actual, uncut ordinary exterior prediction. -/
def logTest (s : G → ℝ) (β : ℝ) (r k : ℕ) (A : ℝ) (U : Ω) : ℝ :=
  min (Real.exp (((r : ℝ) ^ 4 / A) *
    |ballCondExpect G s β M r 0 (plaqCubeCellField s 0) U -
      fieldMean s β (cube4 M) (plaqCubeCellField s)|)) ((r : ℝ) ^ (4 * k))

theorem capped_power {x r A : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2)
    (hr : 0 < r) (ha : 2 ≤ A) (k : ℕ) :
    x ^ k ≤ A ^ k * (k.factorial : ℝ) * (r⁻¹) ^ (4 * k) *
      min (Real.exp (r ^ 4 / A * x)) (r ^ (4 * k)) := by
  have hA : 0 < A := by linarith
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have h := pow_le_factorial_div_mul_exp (by positivity : 0 < r ^ 4 / A) hx k
    refine h.trans_eq ?_
    rw [div_pow, inv_pow, pow_mul]
    field_simp
  · rw [mul_assoc (A ^ k * _), ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, mul_one]
    have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (pow_le_pow_left₀ hx (hx'.trans ha) k).trans
      (le_mul_of_one_le_right (by positivity) hk)

/-- Transfer from a single smaller ball to an entire octave of annuli. -/
theorem octave (F : FaithfulGaugeCarrier G d) (β : ℝ) {r R : ℕ}
    (hr : 1 ≤ r) (hlo : r ≤ R) (hhi : R ≤ 2 * r) {A D : ℝ}
    (ha : 2 ≤ A) (hD : 1 ≤ D) {k : ℕ}
    (h : ymExpect4D G F.wilsonPlaq β (cube4 M) (logTest F.wilsonPlaq β r k A) ≤ D ^ k) :
    ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ |annulusCondCentred G F.wilsonPlaq β M R (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k)
      ≤ (16 * A * D) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  let ψ := plaqCubeCellField F.wilsonPlaq (N := cube4 M)
  have hc : Continuous (ψ 0) := continuous_plaqCubeCellField hs 0
  let c := fieldMean F.wilsonPlaq β (cube4 M) ψ
  let q := ballCondExpect G F.wilsonPlaq β M r 0 (ψ 0)
  have hraw := abs_wilsonPlaq_le_and_one_pos F
  have hψ : ∀ U, |ψ 0 U| ≤ 1 := abs_plaqCubeCellField_le _ hraw.1 hraw.2 0
  have hc1 : |c| ≤ 1 := abs_ymExpect4D_le G hs β (cube4 M) hc hψ
  have hq : ∀ U, |q U - c| ≤ 2 := fun U ↦
    (abs_sub _ _).trans ((add_le_add
      (abs_ballCondExpect_le G hs β M r 0 hc hψ U) hc1).trans_eq (by norm_num))
  have hx : Continuous (fun U ↦ |q U - c|) :=
    ((continuous_ballCondExpect G hs β M r 0 hc).2.sub continuous_const).abs
  have hf : Continuous (logTest F.wilsonPlaq β r k A (M := M)) :=
    (continuous_const.mul hx).rexp.min continuous_const
  have hr0 : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR0 : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hlo)
  have hA : 0 < A := by linarith
  have hd : 0 < D := by linarith
  let C := A ^ k * (k.factorial : ℝ) * ((r : ℝ)⁻¹) ^ (4 * k)
  have hC : 0 ≤ C := by unfold C; positivity
  have hmono := ymExpect4D_mono G hs β (cube4 M) (hx.pow k)
    ((continuous_const (y := C)).mul hf)
    (fun U ↦ capped_power (abs_nonneg _) (hq U) hr0 ha k)
  change ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ |q U - c| ^ k) ≤
    ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ C * logTest F.wilsonPlaq β r k A U) at hmono
  rw [ymExpect4D_const_mul] at hmono
  have hinv : (r : ℝ)⁻¹ ≤ 2 * (R : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hR0, inv_mul_le_iff₀ hr0, mul_comm]
    exact_mod_cast hhi
  refine (ymExpect4D_abs_pow_annulusCondCentred_le G hs β (hr.trans hlo) (ψ := ψ)
    0 hc k).trans ((ymExpect4D_abs_pow_ballCondExpect_sub_const_anti G hs β hlo 0 hc c k).trans
      (hmono.trans ((mul_le_mul_of_nonneg_left h hC).trans ?_)))
  unfold C
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hinv (4 * k)) (by positivity))
    (by positivity : 0 ≤ D ^ k)).trans_eq ?_
  rw [mul_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 4 = 16 by norm_num,
    mul_pow (16 * A), mul_pow (16 : ℝ)]
  ring

/-- Only powers of two with r^4 above the coupling are tested.
D is fixed, while the permitted moment cost is D^k. -/
def DyadicCellTest (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  ∃ A D u : ℝ, 2 ≤ A ∧ 1 ≤ D ∧ 0 < u ∧ u ≤ 1 ∧
    ∀ k : ℕ, 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      ∀ r : ℕ, (∃ j : ℕ, r = 2 ^ j) → β m < (r : ℝ) ^ 4 →
        (r : ℝ) * twoLoopSpacing ℓ M₁ m ≤ u / 16 →
        ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
          (logTest F.wilsonPlaq (β m) r k A) ≤ D ^ k

/-- All radii of the required window, with C_span = 0. The short
octaves are supplied by the existing Wilson estimate for a faithful carrier. -/
theorem cell_orders (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ)
    (hβ : ∀ m, 0 < β m) (ht : DyadicCellTest F ℓ M₁ K β) :
    ∃ C u : ℝ, 1 ≤ C ∧ 0 < u ∧ u ≤ 1 ∧ ∀ k : ℕ, 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ M₁ m ≤ u / 16 →
        ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ |annulusCondCentred G F.wilsonPlaq (β m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F.wilsonPlaq) 0 U| ^ k) ≤
          (F.c_R * C) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) := by
  obtain ⟨A, D, u, hA, hD, hu, hu', h⟩ := ht
  let L := 1 + Real.exp (25 * (d : ℝ) ^ 2)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.exp_pos _).le
  have hd : 1 ≤ d := le_trans (by decide : 1 ≤ 2) F.two_le_dim
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let X := max (16 * A * D) (16 / (d : ℝ) * L)
  let C := max 1 (X / F.c_R)
  have hC : X ≤ F.c_R * C := by
    rw [mul_comm, ← div_le_iff₀ F.hc_R_pos]
    exact le_max_right _ _
  refine ⟨C, u, le_max_left _ _, hu, hu', fun k hk ↦ ?_⟩
  filter_upwards [h k hk, eventually_ge_atTop 1] with m hm hm1 R hR hRa
  obtain ⟨r, hrdy, hr, hrR, hRr⟩ := inner_radius hR
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m
  have hRr' : (R : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hRr.le
  have hmono : ∀ x : ℝ, 0 ≤ x → x ≤ X →
      x ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) ≤
      (F.c_R * C) ^ k * (k.factorial : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) :=
    fun x hx hx' ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx (hx'.trans hC) k) (by positivity)) (by positivity)
  rcases lt_or_ge (β m) ((r : ℝ) ^ 4) with hhot | hcold
  · have hra := (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hrR : (r : ℝ) ≤ R) ha.le).trans hRa
    have h0 : 0 ≤ A := by linarith
    have h1 : 0 ≤ D := by linarith
    exact (octave F (β m) hr hrR hRr.le hA hD (hm r hrdy hhot hra)).trans
      (hmono _ (by positivity) (le_max_left _ _))
  · have hside : 2 ≤ 2 ^ K m * dyadicConfBase M₁ m := by
      have hpow : 2 ≤ (2 : ℕ) ^ m := by
        simpa using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hm1)
      exact hpow.trans ((Nat.le_mul_of_pos_right _ (NeZero.pos M₁)).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have hcross : (R : ℝ) ^ 4 ≤ 16 * β m := by
      refine (pow_le_pow_left₀ (by positivity) hRr' 4).trans ?_
      rw [mul_pow]
      linarith
    have hsmall := carrier_annulus_moment_below_crossover F.rep hd
      (M := twoLoopTorusSide M₁ K m) rfl hside hR (hβ m) hcross k
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    have hpow : L ≤ L ^ k := by
      simpa using (pow_le_pow_right₀ hL (show 1 ≤ k by omega))
    refine hsmall.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans ?_)
    refine le_trans (le_of_eq ?_) (hmono (16 / (d : ℝ) * L) (by positivity) (le_max_right _ _))
    rw [mul_pow (16 / (d : ℝ))]
    ring

open Aperanton.ClayMillenniumSpec4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.Peristrophe Aperanton.UVCurvedCollarAndLatticeAF4D
open scoped Real

/-- The unchanged midpoint clause of CoverAnnulusOrdersWithLayer2AHyp. -/
def Midpoint (F_sc : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let N_m := twoLoopTorusSide M₁ K m
          let φ_m := faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m) (cube4 N_m)
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦ schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log a_m|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN a_m k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k, euclidNormSq4 (gridMidpointN a_m k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 N_m) φ_m k
                (fun i ↦ idxSite (cube4 N_m) (n i)) -
              K_iso m (gridMidpointN a_m k n)| ≤
              ε_mid m))

/-- The cell moment part uses only the dyadic tests. The approximation
and the two other assertions are explicitly separate inputs. -/
theorem cover_of_tests (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ)
    (hβ : ∀ m, 0 < β m) (ht : DyadicCellTest F ℓ M₁ K β)
    (hm : Midpoint F ℓ M₁ K β) {P₂ P₄ : Prop} (h2 : P₂) (h4 : P₄) :
    CoverAnnulusOrdersWithLayer2AHyp F ℓ M₁ K β P₂ P₄ := by
  obtain ⟨C, u, hC, hu, hu', h⟩ := cell_orders F hℓ M₁ K β hβ ht
  refine ⟨C, u, hC, hu, hu', ?_, hm, h2, h4⟩
  intro k hk
  refine ⟨0, ?_⟩
  filter_upwards [h k hk] with m hmr R hR hRa
  rw [zero_mul, add_zero]
  exact hmr R hR hRa

end
end Aperanton.WilsonLogarithmicTests
