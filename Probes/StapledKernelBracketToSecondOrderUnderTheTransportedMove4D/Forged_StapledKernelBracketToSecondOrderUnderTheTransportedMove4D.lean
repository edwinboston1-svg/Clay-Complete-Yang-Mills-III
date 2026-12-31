import Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D

set_option autoImplicit false

open Aperanton.StapledKernelBracketToSecondOrderUnderTheTransportedMove4D

/- FORGED CONTROL. A false claim that must be rejected: the exponential claimed to be at most
   `cosh ε` on the whole of `[−ε, ε]`, the slope term of the chord left out. At `x = ε = 1` the
   exponential is `e` and `cosh 1` is below it. By the module's law the bound is
   `cosh ε + (sinh ε / ε) x`. The statement that holds is taken from the module's law first; the
   false claim is then compared with it. -/
example {ε x : ℝ} (hε : 0 ≤ ε) (hx : |x| ≤ ε) : Real.exp x ≤ Real.cosh ε := by
  have htrue := exp_le_cosh_add_sinh_div_mul hε hx
  exact htrue
