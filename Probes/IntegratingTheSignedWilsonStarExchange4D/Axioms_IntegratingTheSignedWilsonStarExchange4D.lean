import Aperanton.IntegratingTheSignedWilsonStarExchange4D

#print axioms Aperanton.IntegratedWilsonStar4D.partialRate
#print axioms Aperanton.IntegratedWilsonStar4D.portion
#print axioms Aperanton.IntegratedWilsonStar4D.portion_eq
#print axioms Aperanton.IntegratedWilsonStar4D.original
#print axioms Aperanton.IntegratedWilsonStar4D.price
#print axioms Aperanton.IntegratedWilsonStar4D.short_exchange
#print axioms Aperanton.IntegratedWilsonStar4D.width_floor
#print axioms Aperanton.IntegratedWilsonStar4D.inner_full_width
#print axioms Aperanton.IntegratedWilsonStar4D.late_coupling
#print axioms Aperanton.IntegratedWilsonStar4D.first_segment
#print axioms Aperanton.IntegratedWilsonStar4D.blockRate
#print axioms Aperanton.IntegratedWilsonStar4D.integrable_block
#print axioms Aperanton.IntegratedWilsonStar4D.integrable_partial
#print axioms Aperanton.IntegratedWilsonStar4D.low_pairs
#print axioms Aperanton.IntegratedWilsonStar4D.low_pairs_on_schedule
#print axioms Aperanton.IntegratedWilsonStar4D.high_pairs
#print axioms Aperanton.IntegratedWilsonStar4D.occupation_window
#print axioms Aperanton.IntegratedWilsonStar4D.central_pairs

open Aperanton.IntegratedWilsonStar4D Aperanton.JointWilsonTilt4D
open Aperanton.OccupiedStrip4D Aperanton.WardExchange4D
open Aperanton.SignedWilsonSchedule4D Aperanton.LatticeGaugeModel4D

variable {n : ℕ} [NeZero n] {l u : ℝ}

example (h : Strip n l u) (he : Even n) (hw : (n : ℝ)^4 * (u-l) ≤ 0.0002166 * l) :
    |balance n l u| < 0.0099975 := by
  fail_if_success
    have wrong (hw' : (n : ℝ)^4 * (u-l) ≤ 0.02166 * l) : |balance n l u| < 0.0099975 :=
      short_exchange h he hw'
  exact short_exchange h he hw

example {j i : ℕ} (hi : 200 * (22+j) ≤ i) (h : First j i l u) :
    |portion (side j i) (1/16) l u| < 2 / 10 ^ 18 := by
  fail_if_success
    have wrong : |portion (side j i) 1 l u| < 2 / 10 ^ 18 := first_segment hi h
  fail_if_success
    have wrong : portion (side j i) (1/16) l u = balance (side j i) l u :=
      original (side j i) l u
  exact first_segment hi h

example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t y : ℝ} (h : Sides N) (ht : 0 ≤ t)
    (hy : 0 < y) (hu : y ≤ 1) (μ : Fin 4) :
    ratio t ((0 : Site4D N), μ) y ≤ (y ^ 12)⁻¹ * Real.exp (-(12 * (1-y) * t)) := by
  fail_if_success
    have wrong : 6 * y * t * ratio t ((0 : Site4D N), μ) y - bias t ((0 : Site4D N), μ) y ≤ 6 :=
      bias_floor h ht hy.le μ
  fail_if_success
    have wrong : ratio t ((0 : Site4D N), μ) y ≤ (y ^ 2)⁻¹ * Real.exp (-(12 * (1-y) * t)) :=
      ratio_bound h ht hy hu μ
  exact ratio_bound h ht hy hu μ

example {j i d D : ℕ} (hi : 200 * (22 + j) ≤ i) (h : First j i l u)
    (hd : 100 * (d : ℝ) ≤ Real.log (side j i))
    (hD : 4 * Real.log (side j i) ≤ (D : ℝ)) (hk : D ≤ cutoff (side j i)) :
    |balance (side j i) l u - ∫ t in l..u,
      blockRate (side j i) D 1 t - blockRate (side j i) d 1 t| < 2/10^20 := by
  fail_if_success
    have wrong (hd' : 10 * (d : ℝ) ≤ Real.log (side j i)) :=
      occupation_window hi h hd' hD hk
  exact occupation_window hi h hd hD hk
