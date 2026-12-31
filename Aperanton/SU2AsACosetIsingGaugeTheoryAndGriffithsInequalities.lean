/-
  Aperanton.SU2AsACosetIsingGaugeTheoryAndGriffithsInequalities
  The sum of the SU(2) weight over the centre-valued shifts of a configuration is the partition
  function of an Ising gauge theory whose couplings are the plaquette characters, and such
  ferromagnetic sums obey the first and second Griffiths inequalities.

  Source: Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D (the Kovacs-Tomboulis coset
  representation), whose theorems are proved in the library. This module gives the principal ones
  names that state their content. It proves nothing new.

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

set_option linter.style.header false

/-!
# SU(2) as a coset Ising gauge theory, and the Griffiths inequalities

* `coset_sum_eq_ising`: for every configuration `U` and twist `ζ`, the sum of the twisted
  weight over the shifts of `U` by link fields with values in the centre `{1, -1}` is the
  partition function of the Ising gauge theory with the couplings `β · χ(U_p)`.
* `griffiths_first`: the exponential of a function with non-negative Walsh coefficients has
  non-negative Walsh coefficients.
* `griffiths_second`: for a ferromagnetic Walsh Hamiltonian the covariance of two Walsh
  characters is not negative.

The centre vortices of Section 5.5 are the defects of this Ising field: SU(2) is SO(3) with an
Ising gauge field on top, and the twisted sectors are monotone in the couplings.
-/

namespace Aperanton.SU2AsACosetIsingGaugeTheoryAndGriffithsInequalities

/-- The coset sum of the SU(2) weight is an Ising gauge partition function. -/
alias coset_sum_eq_ising :=
  Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.su2_cosetSum_eq_isingGaugePartition4D

/-- The first Griffiths inequality in Walsh form. -/
alias griffiths_first :=
  Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.gks_first_walshNonneg_exp

/-- The second Griffiths inequality, by Ginibre. -/
alias griffiths_second :=
  Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.gks_second_ginibre_cov_nonneg

end Aperanton.SU2AsACosetIsingGaugeTheoryAndGriffithsInequalities
