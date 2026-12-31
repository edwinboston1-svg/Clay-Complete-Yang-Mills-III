/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MassGapChainContinuumInterfaces4D

/-!
# Forged Control 1: `datumUrsell4 = 0` Refused by `notGeneralizedFree_of_datumUrsell4_ne_zero`
-/

set_option autoImplicit false

namespace Aperanton.MassGapChainContinuumInterfaces4DForged1

open Aperanton Aperanton.MassGapChainContinuumInterfaces4D

noncomputable section

theorem forged_ursell4_zero_refused (𝔇 : EuclideanDatum)
    {a₁ a₂ a₃ a₄ : 𝔇.Obs}
    (h1 : a₁ ∈ 𝔇.fields) (h2 : a₂ ∈ 𝔇.fields)
    (h3 : a₃ ∈ 𝔇.fields) (h4 : a₄ ∈ 𝔇.fields)
    (hU_bad : datumUrsell4 𝔇 a₁ a₂ a₃ a₄ = 0) :
    𝔇.NotGeneralizedFree :=
  notGeneralizedFree_of_datumUrsell4_ne_zero 𝔇 h1 h2 h3 h4 hU_bad

end

end Aperanton.MassGapChainContinuumInterfaces4DForged1
