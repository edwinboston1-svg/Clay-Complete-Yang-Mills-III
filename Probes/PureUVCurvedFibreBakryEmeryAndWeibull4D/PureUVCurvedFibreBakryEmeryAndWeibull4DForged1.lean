/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

/-!
# Forged control 1: `PUCF1b` at a coupling that is only nonnegative

`su2_antipode_plaq_neg_curvature_foil` (a statement about `wilsonAction4D` on the links of
`cube4 M`) asks `0 < β`. Here it is given `0 ≤ β`: a hypothesis on the lattice action, bent.
-/

set_option autoImplicit false

namespace Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged1

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D

theorem forged1_antipode_foil_at_nonneg_coupling {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {β : ℝ} (hβ_bad : 0 ≤ β) (θ : ℝ) :
    wilsonAction4D su2GaugeCarrier.wilsonPlaq β (su2AntipodeLinkCurve M θ) =
      β * (12 * (M : ℝ) ^ 4 - 12 - 12 * Real.cos θ) :=
  (su2_antipode_plaq_neg_curvature_foil hM hβ_bad).1 θ

end Aperanton.PureUVCurvedFibreBakryEmeryAndWeibull4D.Forged1
