/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MassGapChainContinuumInterfaces4D

/-!
# Forged Control 3: `B ≤ 0` Sign Flip Refused in `interfaceIE1_of_thermo_rungEv_bounded` on `SU(2)`
-/

set_option autoImplicit false

namespace Aperanton.MassGapChainContinuumInterfaces4DForged3

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.MassGapChainContinuumInterfaces4D

noncomputable section

theorem forged_su2_rungEv_bound_sign_flipped
    (a_UV : ℝ)
    (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsEuclideanFieldState4D ev)
    (evThermo : ℕ → MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (Ksup : MvPolynomial Sym ℝ → ℕ → ℝ)
    (N_vol : ℕ → ℕ → Fin 4 → ℕ) [∀ m K μ, NeZero (N_vol m K μ)]
    (a_vol β_vol : ℕ → ℕ → ℝ)
    (φ_vol : ∀ m K : ℕ, Site4D (N_vol m K) → (Link4D (N_vol m K) → SU2Group) → ℝ)
    (hcont : ∀ (m K : ℕ) (x : Site4D (N_vol m K)), Continuous (φ_vol m K x))
    {B : ℝ} (hB_bad : B ≤ 0)
    (hbound : ∀ (m K : ℕ) (x : Site4D (N_vol m K)) (U : Link4D (N_vol m K) → SU2Group),
      |φ_vol m K x U| ≤ B)
    (hthermo : ∀ (m : ℕ) (p : MvPolynomial Sym ℝ),
      Tendsto (fun K : ℕ ↦ rungEv (N_vol m K) (a_vol m K) (φ_vol m K)
          su2GaugeCarrier.wilsonPlaq (β_vol m K) p)
        atTop (𝓝 (evThermo m p)))
    (hK : ∀ x ∈ (euclideanFieldDatum4D ev h).Pos, ∃ K : ℝ, ∀ m : ℕ, Ksup x m ≤ K)
    (hlim : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun m : ℕ ↦ evThermo m p) atTop (𝓝 ((euclideanFieldDatum4D ev h).ev p))) :
    InterfaceIE1 a_UV (euclideanFieldDatum4D ev h) evThermo Ksup :=
  interfaceIE1_of_thermo_rungEv_bounded a_UV ev h evThermo Ksup
    su2GaugeCarrier.continuous_wilsonPlaq N_vol a_vol β_vol φ_vol hcont hB_bad hbound
    hthermo hK hlim

end

end Aperanton.MassGapChainContinuumInterfaces4DForged3
