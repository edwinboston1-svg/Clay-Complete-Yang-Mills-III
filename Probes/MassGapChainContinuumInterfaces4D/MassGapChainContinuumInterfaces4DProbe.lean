/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MassGapChainContinuumInterfaces4D

/-!
# Positive Probe (`K1`–`K4`) for `Aperanton.MassGapChainContinuumInterfaces4D`
-/

set_option autoImplicit false

namespace Aperanton.MassGapChainContinuumInterfaces4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecTimeAxisLimit4D
open Aperanton.MassGapChainContinuumInterfaces4D

noncomputable section

/-- `K1`: `MGCI1` genuine 4D Schwartz `EuclideanDatum`, Schwinger invariance lift, and
    `SU2Group` `rungEv` limit upgrade. -/
theorem probe_k1_mgci1
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → SU2Group) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → SU2Group),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → SU2Group),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      Tendsto (fun m : ℕ ↦ latticeSchwinger su2GaugeCarrier.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (φ_lat m) n F) atTop (𝓝 (S n F)))
    (hO4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F : SchwartzMap (SpacetimeN n) ℂ),
      S n (schwartzO4N n Q F) = S n F)
    (hShift : ∀ (n : ℕ) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      S n (schwartzShiftN n w F) = S n F) :
    ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsEuclideanFieldState4D ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun m : ℕ ↦ rungEv (cube4 (N_lat m)) (a_lat m) (φ_lat m)
            su2GaugeCarrier.wilsonPlaq (β_lat m) p)
          atTop (𝓝 ((euclideanFieldDatum4D ev h).ev p))) ∧
      (∀ (n : ℕ) (x : Fin n → Sym) (r : ℝ) (hr_pos : 0 < r)
        (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ r ^ 2),
        (euclideanFieldDatum4D ev h).ev (∏ k : Fin n, MvPolynomial.X (x k)) =
          (S n (schwartzProdOfCpt n r (fun k ↦ (x k).1) hr_pos hf)).re) :=
  euclideanFieldDatum4D_from_rungEv_limit N_lat hN_even a_lat ha_pos hIR β_lat
    su2GaugeCarrier.continuous_wilsonPlaq su2GaugeCarrier.wilsonPlaq_conj
    su2GaugeCarrier.wilsonPlaq_inv φ_lat r_loc hr hloc hcont hcell S hconv hO4 hShift

/-- `K2`: `MGCI2` 8-term polarization identity and universal `I-NT` discharge from any
    nonzero 4-point connected Ursell cumulant. -/
theorem probe_k2_mgci2 (𝔇 : EuclideanDatum) {a₁ a₂ a₃ a₄ : 𝔇.Obs}
    (h1 : a₁ ∈ 𝔇.fields) (h2 : a₂ ∈ 𝔇.fields)
    (h3 : a₃ ∈ 𝔇.fields) (h4 : a₄ ∈ 𝔇.fields)
    (hne : datumUrsell4 𝔇 a₁ a₂ a₃ a₄ ≠ 0) :
    (192 * datumUrsell4 𝔇 a₁ a₂ a₃ a₄ =
      datumUrsell4 𝔇 (a₁ + a₂ + a₃ + a₄) (a₁ + a₂ + a₃ + a₄)
        (a₁ + a₂ + a₃ + a₄) (a₁ + a₂ + a₃ + a₄) -
      datumUrsell4 𝔇 (a₁ + a₂ + a₃ - a₄) (a₁ + a₂ + a₃ - a₄)
        (a₁ + a₂ + a₃ - a₄) (a₁ + a₂ + a₃ - a₄) -
      datumUrsell4 𝔇 (a₁ + a₂ - a₃ + a₄) (a₁ + a₂ - a₃ + a₄)
        (a₁ + a₂ - a₃ + a₄) (a₁ + a₂ - a₃ + a₄) +
      datumUrsell4 𝔇 (a₁ + a₂ - a₃ - a₄) (a₁ + a₂ - a₃ - a₄)
        (a₁ + a₂ - a₃ - a₄) (a₁ + a₂ - a₃ - a₄) -
      datumUrsell4 𝔇 (a₁ - a₂ + a₃ + a₄) (a₁ - a₂ + a₃ + a₄)
        (a₁ - a₂ + a₃ + a₄) (a₁ - a₂ + a₃ + a₄) +
      datumUrsell4 𝔇 (a₁ - a₂ + a₃ - a₄) (a₁ - a₂ + a₃ - a₄)
        (a₁ - a₂ + a₃ - a₄) (a₁ - a₂ + a₃ - a₄) +
      datumUrsell4 𝔇 (a₁ - a₂ - a₃ + a₄) (a₁ - a₂ - a₃ + a₄)
        (a₁ - a₂ - a₃ + a₄) (a₁ - a₂ - a₃ + a₄) -
      datumUrsell4 𝔇 (a₁ - a₂ - a₃ - a₄) (a₁ - a₂ - a₃ - a₄)
        (a₁ - a₂ - a₃ - a₄) (a₁ - a₂ - a₃ - a₄)) ∧
    𝔇.NotGeneralizedFree :=
  ⟨datumUrsell4_polarization_192 𝔇 a₁ a₂ a₃ a₄,
    notGeneralizedFree_of_datumUrsell4_ne_zero 𝔇 h1 h2 h3 h4 hne⟩

/-- `K3`: `MGCI3` thermodynamic `InterfaceIState`, equicontinuous `InterfaceIE1`, and master
    `MassGapChain` weld on `SU2Group`. -/
theorem probe_k3_mgci3
    (β_UV a_UV : ℝ) (ha_UV : 0 < a_UV)
    (I_BASE : InterfaceIBase (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) β_UV)
    (I_RUNG3 : InterfaceIRung3 (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) β_UV)
    (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsEuclideanFieldState4D ev)
    (evThermo : ℕ → MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (Ksup : MvPolynomial Sym ℝ → ℕ → ℝ)
    (η_vol : MvPolynomial Sym ℝ → ℕ → ℕ → ℝ)
    (N_vol : ℕ → ℕ → Fin 4 → ℕ) [∀ m K μ, NeZero (N_vol m K μ)]
    (a_vol β_vol : ℕ → ℕ → ℝ)
    (φ_vol : ∀ m K : ℕ, Site4D (N_vol m K) → (Link4D (N_vol m K) → SU2Group) → ℝ)
    (hcont : ∀ (m K : ℕ) (x : Site4D (N_vol m K)), Continuous (φ_vol m K x))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ (m K : ℕ) (x : Site4D (N_vol m K)) (U : Link4D (N_vol m K) → SU2Group),
      |φ_vol m K x U| ≤ B)
    (hthermo : ∀ (m : ℕ) (p : MvPolynomial Sym ℝ),
      Tendsto (fun K : ℕ ↦ rungEv (N_vol m K) (a_vol m K) (φ_vol m K)
          su2GaugeCarrier.wilsonPlaq (β_vol m K) p)
        atTop (𝓝 (evThermo m p)))
    (hη : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∀ m : ℕ, Tendsto (η_vol x m) atTop (𝓝 0))
    (hvol_cluster : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∀ m R : ℕ,
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m) ≤ 1 / 80 →
      ∀ᶠ K : ℕ in atTop,
        |rungEv (N_vol m K) (a_vol m K) (φ_vol m K) su2GaugeCarrier.wilsonPlaq (β_vol m K)
            (MvPolynomial.rename symRefl x *
              MvPolynomial.rename (symShift (a_UV / (13 : ℝ) ^ m * (R : ℝ))) x) -
          (rungEv (N_vol m K) (a_vol m K) (φ_vol m K)
            su2GaugeCarrier.wilsonPlaq (β_vol m K) x) ^ 2| ≤
          Ksup x m *
              (68 * swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
                (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m)) ^
                ((R : ℝ) / (rungN (2 * I_BASE.L_ss) m : ℝ)) +
            η_vol x m K)
    (hK : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K)
    (hlim : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun m : ℕ ↦ evThermo m p) atTop (𝓝 ((euclideanFieldDatum4D ev h).ev p)))
    (x₁ x₂ x₃ x₄ : Sym)
    (hU4_ne : datumUrsell4 (euclideanFieldDatum4D ev h)
      (MvPolynomial.X x₁) (MvPolynomial.X x₂)
      (MvPolynomial.X x₃) (MvPolynomial.X x₄) ≠ 0) :
    ∃ Δ : ℝ,
      (euclideanFieldDatum4D ev h).HasMassGap Δ ∧
      (euclideanFieldDatum4D ev h).NotGeneralizedFree :=
  continuum_yang_mills_gap_and_nontriviality_of_fieldState_and_ursell4
    (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) β_UV a_UV ha_UV
    su2GaugeCarrier.interfaceICrit_swapDefect4D I_BASE I_RUNG3 ev h evThermo Ksup η_vol
    su2GaugeCarrier.continuous_wilsonPlaq N_vol a_vol β_vol φ_vol hcont hB hbound
    hthermo hη hvol_cluster hK hlim x₁ x₂ x₃ x₄ hU4_ne

/-- `K4`: `MGCI4` zero-open-hypothesis periodicity obstruction, Gaussian vs. Rademacher foil,
    and concrete `SU2Group` `InterfaceICrit` + `ymExpect4D`/`rungEv` equicontinuity anchor. -/
theorem probe_k4_mgci4 :
    (∀ a₁ a₂ a₃ a₄ : ultralocalGaussianDatum.Obs,
      a₁ ∈ ultralocalGaussianDatum.fields → a₂ ∈ ultralocalGaussianDatum.fields →
      a₃ ∈ ultralocalGaussianDatum.fields → a₄ ∈ ultralocalGaussianDatum.fields →
      datumUrsell4 ultralocalGaussianDatum a₁ a₂ a₃ a₄ = 0) ∧
    (datumUrsell4 ultralocalTwoStateDatum (spinGen4D 0) (spinGen4D 0)
        (spinGen4D 0) (spinGen4D 0) = -2 ∧
      ultralocalTwoStateDatum.NotGeneralizedFree) ∧
    InterfaceICrit (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) := by
  have h1 := gaussian_ursell4_zero_and_rademacher_nonzero_foil
  have h2 := su2_massGapChain_anchor_and_rungEv_equicontinuity
  exact ⟨h1.1, h1.2, h2.1⟩

end

end Aperanton.MassGapChainContinuumInterfaces4DProbe
