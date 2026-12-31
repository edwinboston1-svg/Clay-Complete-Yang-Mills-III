import Aperanton.HopfLiouvilleBianchi4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.HopfLiouvilleBianchi4D

-- Forged 3 (written 2026-12-01): a HYPOTHESIS is bent and handed to the module's own statement.
-- The third part of LH1 asks `2 < r`; here only `1 < r` is assumed. The unbent copy is K-ST3 of
-- `StrophalosProbe2`, which also holds a kernel proof that this statement is false.
theorem forged_antipode_negative_from_one {r : ℝ} (hr : 1 < r) : ricciBESU2 r (-1) < 0 :=
  ricci_be_antipode_sign_flip_and_peak_pos.2.2.1 (r := r) hr
