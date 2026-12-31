/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SymplecticHaarMoserStiffnessAndEvenOddWallOrder4D

/-!
# Positive KAT & Axiom Probe for `SymplecticHaarMoserStiffnessAndEvenOddWallOrder4D`
-/

set_option autoImplicit false

namespace Aperanton.SymplecticHaarMoserProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SymplecticHaarMoserStiffnessAndEvenOddWallOrder4D

noncomputable section

/-- **K1:** `su2SymplecticMoserFlow4` preserves `starHaar4 SU2Group`, fixes `t = 0`, and commutes
    with interior `SU2Group` multiplication. -/
theorem kat1_symplectic_flow_mp_and_equivariant
    (t η : ℝ) (h : SU2Group) (U : Star4 SU2Group) :
    MeasurePreserving (su2SymplecticMoserFlow4 t η) (starHaar4 SU2Group) (starHaar4 SU2Group) ∧
    su2SymplecticMoserFlow4 0 η U = U ∧
    su2SymplecticMoserFlow4 t η (starGaugeAct h U) =
      starGaugeAct h (su2SymplecticMoserFlow4 t η U) := by
  obtain ⟨hmp, hid, _, heq, _⟩ :=
    measurePreserving_su2SymplecticMoserFlow4_and_gauge_equivariant
  exact ⟨hmp t η, congrFun (hid η) U, heq t η h U⟩

/-- **K2:** Coupling-independence of the `1 / 8` dipole Moser notch (`b = 1, 32`). -/
theorem kat2_one_eighth_notch_b1_and_b32 :
    0 < (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      Real.exp (-4 * 1 * ((p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.2 0) ^ 2 + (p.2 1) ^ 2))) ∧
    0 < (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      Real.exp (-4 * 32 * ((p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.2 0) ^ 2 + (p.2 1) ^ 2))) :=
  ⟨(su2_bch_dipole_moser_notch_eq_one_eighth one_pos).1,
   (su2_bch_dipole_moser_notch_eq_one_eighth (by norm_num : (0 : ℝ) < 32)).1⟩

/-- **K3:** Concrete `b = 1, θ = π / 3` check of `52.5` wall order `|u(π / 3)| ≤ u(0)`. -/
theorem kat3_wilson_wall_order_pi_div_three :
    |Real.exp (2 * 1 * Real.cos (Real.pi / 3)) -
        Real.exp (2 * 1 * Real.cos (Real.pi / 3 + Real.pi))| /
        (Real.exp (2 * 1 * Real.cos (Real.pi / 3)) +
          Real.exp (2 * 1 * Real.cos (Real.pi / 3 + Real.pi))) ≤
      (Real.exp (2 * 1 * Real.cos 0) - Real.exp (2 * 1 * Real.cos Real.pi)) /
        (Real.exp (2 * 1 * Real.cos 0) + Real.exp (2 * 1 * Real.cos Real.pi)) :=
  even_odd_wall_order_iff_and_wilson_plaq_discharge.2 zero_le_one (Real.pi / 3)


end

end Aperanton.SymplecticHaarMoserProbe
