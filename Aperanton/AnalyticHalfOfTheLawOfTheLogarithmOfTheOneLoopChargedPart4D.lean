/-
  Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D
  The analytic half of the law of the logarithm of the charged part of the one-loop reading on the
  antiperiodic box: the term without the background as an integral over a Schwinger time of a
  polynomial in three one-dimensional heat sums, the second term with the factor p̂², of the order
  log⁴ N / N², the bounds of the heat sums uniform in the side, their scaling under a doubling of
  the side, their continuum means with the Gaussian forms, the doubling law of the term without
  the background, the doubling bounds of the Ward term and of the three other terms with the
  factor p̂², and the law of the logarithm along the sides 2^J M at every base M, with its rate:
  the doubling differences of the charged part are −(11/(3π²)) log 2 up to an error summable
  along the sides 2^J M, and oneLoopChargedPart N + (11/(3π²)) log N converges geometrically
  along them; the step of the law is twice the one-loop step of the cold line, its coefficient
  eight times the first coefficient of the beta function, and the line of constant one-loop
  reading of the box rises by that step per doubling and diverges along the sides 2^J M.
-/
import Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
import Aperanton.ConditionalMeanLocalSlopeOnBox4D
import Aperanton.TraceAmplitudeWeld4D

set_option linter.style.header false

/-!
# The analytic half of the law of the logarithm of the one-loop charged part

## What it binds
The six terms of root 1247, `oneLoopChargedPart (2M) = wardT + freeT + redT1 + redT2 + redT3 +
redT4` (`oneLoopChargedPart_eq_six_terms`), with the tables `cs` and `sn` of the cosines and
sines of the antiperiodic momenta, the propagator's denominator `lamR`, the sums over the momentum
box `boxSum` and the square `p2R` of the lattice momentum of the background. The doubling bounds
bind the terms `wardT`, `redT1`, `redT2`, `redT3` and `redT4` themselves, the factor `chXiR` and
the root `wardRho` of the closed form of the Ward sum (`wardSum_closed`).

## What it proves
* `AH1` (`lamR_eq_xR`, `xR_pos`, `xR_le_four`, `cs_two_mul`, `sum_eq_mul_heatSum`,
  `integrableOn_pow_mul_exp_neg`, `integral_pow_mul_exp_neg`, `integrableOn_freeG`,
  `freeSummand_eq_integral`, `sum4_prod`, `sum_freeG`, `freeT_eq_integral`, with the integrand
  `freeG` of one momentum). THE TERM WITHOUT THE BACKGROUND IS AN INTEGRAL OF HEAT SUMS. With
  `x = 2 − 2 cos k` the squared lattice momentum (`xR`) and `h_j(t)` the mean over the
  antiperiodic momenta of `x^j e^{−t x}` (`heatSum`): by `1/λⁿ⁺¹ = (1/n!) ∫₀^∞ tⁿ e^{−tλ} dt` the
  sum over the momentum box factorises over the four directions, and at every side `N ≥ 1`
  `freeT N = ∫₀^∞ [(2/3) t³ (4h₁ − h₂)² h₀² − 4h₀⁴ − t (32h₀⁴ − 16h₁h₀³ + 2h₁²h₀²)] dt`
  (`freeQ`). On Gaussian forms of the three heat sums the integrand is `−(88/3)/(16π² t)`, whose
  integral over a factor four of the time is `−(11/(3π²)) log 2`.
* `AH2` (`xR_eq_sh`, `sh_pos`, `sh_ge`, `sh_reflect`, `inv_sh_le`, `sum_inv_odd_le`,
  `sum_inv_sh_le`, with the half-angle sine `sh`). THE INVERSE HALF-ANGLE SINES.
  `x = 4 sin² (k/2)`; by Jordan's inequality
  on the lower half of the indices and the reflection of the indices,
  `1/sin(k_n/2) ≤ N/(2n+1) + N/(2(N−1−n)+1)`; the odd harmonic sum is at most `1 + log N`; so
  the sum over the antiperiodic momenta of `1/sin(k/2)` is at most `2N (1 + log N)`.
* `AH3` (`sixteen_mul_le_sq_sum_sq`, `inv_lamR_sq_le`, `boxSum_inv_lamR_sq_le`, `p2R_le`,
  `p2R_nonneg`, `abs_redT2_le`). THE SECOND TERM WITH THE FACTOR `p̂²`. By the inequality of
  the means in four variables `1/λ² ≤ (1/256) ∏ 1/sin(k_i/2)`, so the sum over the box of
  `1/λ²` is at most `N⁴ (1 + log N)⁴/16`; with `p̂² ≤ (2π/N)²`, at every side `N ≥ 1`
  `|redT2 N| ≤ (5π²/4) (1 + log N)⁴ / N²`: this term falls to zero and its values along the
  doublings of a side are summable.
* `AH4` (`xR_nonneg`, `heatSum_nonneg`, `inv_sq_add_sq_le`, `sum_inv_sq_add_odd_sq_le`,
  `sum_exp_neg_odd_sq_le`, `exp_neg_xR_le`, `heatSum_zero_le`, `pow_mul_exp_neg_le_factorial`,
  `heatSum_le_pow`). THE HEAT SUMS ARE BOUNDED BY GAUSSIAN FORMS, UNIFORMLY IN THE SIDE. The sum
  over the odd integers of `e^{−a m²}` is at most `1/√a` at every `a > 0` (each term is at most
  `1/(1 + a m²)`, and `1/(c² + m²) ≤ 1/(m + c − 1) − 1/(m + c + 1)` telescopes); so at every
  side `N ≥ 1` and time `s > 0`, `h₀ ≤ 1/√s` and `h_k ≤ k! (2/s)^k √2/√s`.
* `AH5` (`xR_reflect`, `xR_double`, `xR_two_mul_reflect`, `sum_range_two_mul_reflect`,
  `heatSum_two_mul`, `sum_two_mul_symm`, `scaling_zero_low`, `scaling_zero`,
  `abs_heatSum_zero_sub_le`, `abs_heatSum_zero_sub_le_explicit`). THE SCALING OF THE HEAT SUM
  OF ORDER ZERO UNDER A DOUBLING OF THE SIDE. The squared momenta of the sides `N` and `2N`
  satisfy `x_N = x_{2N} (4 − x_{2N})`, and on the lower half of the indices of the side `2N`
  the reflection sends `x` to `4 − x`; so at every side `N ≥ 1` and time `t ≥ 0`,
  `|h₀(N, t) − 2 h₀(2N, 4t)| ≤ 2t h₂(2N, 2t) + e^{−8t}`, and with `AH4` the right side is at
  most `4/(t √t) + e^{−8t}` for `t > 0`: one order in `1/t` below `h₀` itself. The inequality
  `e^u − 1 ≤ u e^u` is taken from root 875's module.
* `AH6` (`scaling_one_low`, `scaling_one`, `abs_heatSum_one_sub_le`,
  `abs_heatSum_one_sub_le_explicit`). THE SCALING OF THE HEAT SUM OF ORDER ONE:
  `|h₁(N, t) − 8 h₁(2N, 4t)| ≤ 8t h₃(2N, 2t) + 2 h₂(2N, 2t) + 16 e^{−8t}`, at most
  `52/(t² √t) + 16 e^{−8t}` for `t > 0`.
* `AH7` (`abs_midpoint_sum_sub_integral_le`, `gridMean_congr`, `contMean_congr`,
  `gridMean_sub_const_mul`, `contMean_sub_const_mul`, `four_sin_sq_mono`,
  `abs_gridMean_sub_contMean_le`, with the continuum mean `contMean` and the mean `gridMean`
  over the lower half of the momenta of the side `2N`). THE MIDPOINT RULE FOR THE MEANS. The
  midpoint sum of an antitone function on `[0, N]` differs from its integral by at most its
  total fall; so for `f` antitone on `[0, 4]` the mean of `f(x)` over the momenta of the side
  `2N` differs from `(2/π) ∫₀^{π/2} f(4 sin² u) du` by at most `(f 0 − f 4)/N`.
* `AH8` (`antitoneOn_exp_neg_mul`, `antitoneOn_add_inv_mul_exp`, `antitoneOn_quad_mul_exp`,
  `abs_gridMean_sub_contMean_exp`, `abs_gridMean_sub_contMean_add_inv`,
  `abs_gridMean_sub_contMean_quad`, `heatMean_nonneg`, `abs_heatSum_zero_sub_heatMean_le`,
  `abs_heatSum_one_sub_heatMean_raw`, `abs_heatSum_two_sub_heatMean_raw`, `one_sub_exp_bounds`,
  `abs_heatSum_one_sub_heatMean_le`, `abs_heatSum_two_sub_heatMean_le`,
  `le_of_forall_le_add_div`, `exists_abs_heatSum_sub_heatMean_le`, `heatMean_le_of_heatSum_le`,
  `heatSum_le_four_pow`, `heatMean_le_four_pow`, `heatMean_zero_le`, `heatMean_le_pow`, with the
  continuum heat mean `heatMean`). THE HEAT SUMS AGAINST THEIR CONTINUUM MEANS. `x e^{−tx}` and
  `x² e^{−tx}` are differences of the antitone functions `e^{−tx}`, `(x + 1/t) e^{−tx}` and
  `(x² + 2x/t + 2/t²) e^{−tx}`; so at every side `2N` and time `t > 0` the heat sums of the
  orders 0, 1, 2 are within `1/N`, `min(2/t, 8)/N`, `min(4/t², 64)/N` of their continuum means
  `J₀, J₁, J₂`, and the continuum means inherit every bound of the heat sums that is uniform in
  the side.
* `AH9` (`freeQ_eq_freeP`, `freeP_eq_lead_add_rest`, `four_mul_freeLead`, `abs_mul4_le`,
  `abs_mul4_sub_mul4_le`, `abs_freeP_sub_le`, `abs_freeLead_sub_le`, `abs_freeRest_le`,
  `gaussR_pos`, `gaussR_sq`, `mul_gaussR_sq`, `gaussR_le_one`, `gaussR_four_mul`, `gaussR_cube`,
  `gaussR_pow_five`, `sqrt_two_le`, `gauss_one_le`, `gauss_two_le`, `heatSum_le_gaussR`,
  `heatMean_le_gaussR`, `abs_le_of_nonneg_of_le`,
  `scale_mono`, `scale_mono3`, `abs_freeQ_sub_freeQinf_le`, with the integrand as a polynomial
  `freeP`, its leading part `freeLead`, its rest `freeRest`, the integrand at the continuum
  means `freeQinf` and the Gaussian scale `gaussR`). THE INTEGRAND AGAINST ITS CONTINUUM FORM. The
  integrand of `AH1` is a polynomial in three heat sums, Lipschitz on the boxes the bounds of
  `AH4` give; so at every side `2N` and time `t > 0`, `|Q_{2N}(t) − Q_∞(t)| ≤ 6200/N`.
* `AH10` (`exp_neg_eight_mul_le`, `abs_freeQ_sub_four_mul_freeQ_le`). THE SCALING OF THE
  INTEGRAND. By `AH5` and `AH6` the leading part `(32/3) t³ h₁² h₀² − 32 t h₀⁴` at `(N, t)` is
  four times its value at `(2N, 4t)` up to `5952/t²`, and the rest is at most `358/t²` at each
  of the two points; so at every side `N ≥ 1` and time `t ≥ 1`,
  `|Q_N(t) − 4 Q_{2N}(4t)| ≤ 6400/t²`.
* `AH11` (`gaussA_pos`, `gaussA_le_half`, `intervalIntegral_le_integral_Ioi`,
  `sqrt_div_le_mul_gaussR`, `exp_neg_le_inv`, `two_div_pi_mul_gauss`, `sin_facts`,
  `exp_neg_four_sin_sq_bounds`, `gauss_tail_le`, `integral_exp_four_sin_le`,
  `integral_exp_four_sin_ge`, `heatMean_zero_eq`, `abs_heatMean_zero_sub_le`,
  `integral_sq_mul_exp_neg_mul_sq`, `integrableOn_sq_mul_exp_neg_mul_sq`,
  `add_inv_mul_exp_sub_le`, `add_inv_four_sin_sq_bounds`, `contMean_add_inv_eq`,
  `two_div_pi_mul_gauss_one`, `integral_add_inv_four_sin_le`, `integral_add_inv_four_sin_ge`,
  `abs_contMean_add_inv_sub_le`, `heatMean_one_eq`, `abs_heatMean_one_sub_le`, with the Gaussian
  amplitude `gaussA`). THE GAUSSIAN FORMS OF THE CONTINUUM MEANS. On `[0, π/2]`,
  `u/2 ≤ sin u ≤ u` and `u² − sin² u ≤ u⁴/3`; comparing `e^{−4t sin² u}` with `e^{−4t u²}`
  under the integral, with the Gaussian integral and its second moment on the half line, at
  every `t > 0`: `|J₀(t) − (1/(2√π)) t^{−1/2}| ≤ 11 t^{−3/2}` and
  `|J₁(t) − (1/(4√π)) t^{−3/2}| ≤ 267 t^{−5/2}`. This is where `π` enters the law.
* `AH12` (`gaussC_eq`, `abs_freeQinf_add_le`, with the coefficient `gaussC`). THE INTEGRAND AT
  THE CONTINUUM MEANS. At the Gaussian forms the leading part is
  `(8/3 − 32) (1/(2√π))⁴ / t = −(11/(6π²))/t`; so at every `t ≥ 1`,
  `|Q_∞(t) + (11/(6π²))/t| ≤ 21000/t²`.
* `AH13` (`integrableOn_freeQ`, `integral_Ioi_split`, `abs_freeT_doubling_le`,
  `abs_freeT_doubling_sqrt_le`, `summable_freeT_doubling`, `exists_tendsto_freeT_add_log`). THE
  DOUBLING LAW OF THE TERM WITHOUT THE BACKGROUND. Splitting the two integrals of `AH1` at a
  time `a ≥ 1` and at `4a`, and changing the time by the factor four above it:
  `|freeT (4M) − freeT (2M) + (11/(6π²)) log 4| ≤ 18600 a/M + 69400/a` at every `M ≥ 1`; at
  `a = √M`, `|freeT (4M) − freeT (2M) + (11/(3π²)) log 2| ≤ 88000/√M`. So along the dyadic sides
  the doubling differences of `freeT`, corrected by `(11/(3π²)) log 2`, are absolutely summable,
  and `freeT (2^k) + (11/(3π²)) log 2^k` converges.
* `AH14` (`iotaIdx_of_lt`, `iotaIdx_add`, `iotaIdx_lt`, `sum_range_two_mul_iota`,
  `sum_range_four_mul_split`, `sum_iota_le`, `sum_mid_le`, `abs_sum_four_mul_sub_iota_le`,
  `abs_sum_le_of_abs_le`, `abs_boxSum_four_mul_sub_le`, `boxSum_iota_le`,
  `boxSum_inv_lamR_succ_sq`, `boxSum_const_mul`, `boxSum_add`, `abs_boxSum_sub_boxSum_le`,
  `abs_boxSum_doubling_le`, `boxSum_inv_lamR_sq_four_mul_le`, `cs_half`, `sn_half`,
  `cs_add_four_mul`, `sn_add_four_mul`, `cs_matched`, `sn_matched`, `cs_matched_four`,
  `p2R_half`, `xR_matched`, `xR_matched_succ`, `lamR_matched_eq`, `lamR_matched_succ_eq`,
  `cs_lower_nonneg`, `cs_iota_nonneg`, `cs_mid_nonpos`, `cs_iota_succ_ge`, `xR_iota_le_two`,
  `two_le_xR_mid`, `xR_iota_succ_le`, `one_div_le_sh`, `p2R_le_ten_mul_xR`, `xR_add_side`,
  `p2R_le_ten_mul_xR_succ`, `lam_matched_alg`, `lam_matched`, `inv_sq_matched_le`,
  `two_div_mul_le`, `add_sq_mul_inv_le`, `cs_sq_le_one`, `abs_cs_le_one`, `redT1_term_sub_le`,
  `redT1_eq`, `abs_redT1Summand_le`, `redT1_matched_sub_le`, `abs_redT1_doubling_le`, with the
  index map `iotaIdx` and the summand `redT1Summand`). THE BOX OF THE SIDE `2M` INSIDE THE BOX
  OF THE SIDE `4M`, AND THE FIRST TERM WITH THE FACTOR `p̂²`. The index `n` of the side `2M` is
  matched with the index `n` (lower half) or `n + 2M` (upper half) of the side `4M`, whose angle
  is half its angle up to a turn: at matched indices `cos` is the double-angle form
  `2 cos² − 1`, the squared momentum is `x (4 − x)`, and the propagator's denominators of the
  two sides satisfy `2λ ≤ λ_N ≤ 4λ`, `4λ − λ_N ≤ λ²`. A summand bounded by `C₁/λ′²` where
  `λ ≥ 2` (the indices of the middle block) and whose two sides differ at matched indices by
  `C₂ (1/λ² + 1/λ′²)` has doubling difference at most `(4k₄C₁ + 2C₂) Σ 1/λ²`
  (`abs_boxSum_doubling_le`). For the first term: at every `M ≥ 2`,
  `|redT1 (4M) − redT1 (2M)| ≤ 1051 p̂²(4M) (1 + log 4M)⁴`.
* `AH15` (`one_sub_cos_add_le`, `one_sub_cs_sum_le`, `abs_chXiR_le`, `abs_double_sub_le`,
  `abs_double_le_one`, `chXi_matched_sub_le`, `redT3_term_sub_le`, `redT3_eq`,
  `abs_redT3Summand_le`, `redT3_matched_sub_le`, `abs_redT3_doubling_le`, with the summand
  `redT3Summand`). THE THIRD TERM WITH THE FACTOR `p̂²`. Each cosine changes under the
  double-angle map by `(c − 1)(2c + 1)`, so the factor `Ξ` of the two sides differs at matched
  indices by at most `144 x₂ + 24 (1 − cos(k₁ + k₁⁺)) + 48 (x₁ + x₁⁺)`, and
  `1 − cos(k₁ + k₁⁺) ≤ x₁ + x₁⁺`; at every `M ≥ 2`,
  `|redT3 (4M) − redT3 (2M)| ≤ 8330 p̂²(4M) (1 + log 4M)⁴`.
* `AH16` (`cs_mul_add_sn_mul`, `sn_diff_sq`, `xR_succ_eq`, `lamR_succ_sub`,
  `one_sub_cs_sq_le_xR`, `sn_succ_sq_le_xR`, `two_point_sq_le_gen`, `far_two_point_le`,
  `redT4_eq`, `abs_redT4Summand_le`, `comparable_of_sq_le`, `two_point_sq_le`, `tau_facts`,
  `phi_facts`, `cross_matched_le`, `sq_diff_assembly`, `redT4_term_sub_le`,
  `redT4_matched_sub_le`, `abs_redT4_doubling_le`, with the summand `redT4Summand`). THE TERM OF
  THE SQUARED DIFFERENCE. Its factor `p̂²` is in the two-point structure:
  `(sin k₁ − sin k₁⁺)² = (1 + cos(k₁ + k₁⁺)) p̂²/2` and
  `(cos k₁ − cos k₁⁺)² = (1 − cos(k₁ + k₁⁺)) p̂²/2`, so the two neighbouring denominators are
  within a factor eight of one another and `(sin k₁/λ² − sin k₁⁺/λ′²)² ≤ 2918 p̂²/λ⁴`. The
  summand of the side `2M` is `(φ D + (φ − φ′) F′)²` with `D` the two-point difference of the
  side `4M`, `φ = c₂ c₁ (4λ/λ_N)²` within `(3/2) λ` of one and `|φ − φ′| ≤ 124 |cos k₁ − cos k₁⁺|`
  (the cross term `λ λ′_N − λ′ λ_N` is `2 (cos k₁ − cos k₁⁺)` times a quantity of absolute value
  at most `λ λ′`); at every `M ≥ 2`,
  `|redT4 (4M) − redT4 (2M)| ≤ 557888 p̂²(4M) (1 + log 4M)⁴`.
* `AH17` (`triSum_const_mul`, `triSum_le`, `abs_triSum_sub_le`, `triSum_const`,
  `abs_triSum_four_mul_sub_le`, `triSum_iota_le`, `sum3_prod`, `amgm3`, `sum_inv_odd_sq_le`,
  `inv_xR_le`, `sum_inv_xR_le`, `gW_nonneg`, `gW_le`, `abs_gW_sub_le`, `pow_sub_pow_le_mul`,
  `rho_sq_eq`, `rho_ge`, `rho_pow_le`, `rho_doubling`, `wardT_eq`, `wardRho_facts`,
  `wardG_far_le`, `wardG_matched_sub_le`, `triSum_wardG_le`, `p2R_four_mul`,
  `one_le_sq_mul_p2R`, `p2R_four_mul_le_one`, `abs_triSum_wardG_doubling_le`,
  `abs_wardT_doubling_le`, with the sum `triSum` over the box of three indices, the function
  `gW` and the summand `wardG`). THE WARD TERM. By root 1247's closed form
  `wardT N = −16 Σ g(ρ^N)/(N² p̂²)`, `g(y) = y/(1 + y)²`, `ρ` the root in `(0, 1)` of
  `ρ + 1/ρ = 2 + S`, `S` the sum of the three squared momenta. `(1 − ρ)² = ρ S`, `ρ ≥ 1/14` and
  `ρ ≤ e^{−(1−ρ)}` give `ρ^K ≤ 1548933120/(K⁸ S⁴)`; at matched indices the root `ρ₂` of the side
  `2M` and the root `ρ₄` of the side `4M` satisfy `ρ₄² ≤ ρ₂ ≤ (1 + S) ρ₄²`, since `ρ₄²` solves
  the equation with `2 + 4S + S²` and `ρ₂` the equation with `2 + 4S − Σx²`; `g` is
  1-Lipschitz on `[0, 1]`, `27 abc ≤ (a + b + c)³`, and the sum over the antiperiodic indices
  of the inverse squared momentum is at most `K²`. So the Ward sums of the two sides differ by
  at most `187342027/M`, are at most `14341974`, `M² p̂²(4M) ≥ 1`, and at every `M ≥ 2`,
  `|wardT (4M) − wardT (2M)| ≤ 200000000/M`.
* `AH18` (`one_add_log_pow_four_le`, `p2R_mul_log_pow_le`, `abs_redT2_doubling_le`,
  `abs_oneLoopChargedPart_doubling_le`, `abs_oneLoopChargedPart_dyadic_le`,
  `summable_oneLoopChargedPart_doubling`, `exists_tendsto_oneLoopChargedPart_add_log`,
  `exists_abs_oneLoopChargedPart_add_log_sub_le`). THE LAW OF THE LOGARITHM ALONG THE DYADIC
  SIDES, WITH ITS RATE. `(1 + log x)⁴ ≤ 72 x` and `p̂²(4M) ≤ π²/(4M²)` turn the bounds of
  `AH14` to `AH16` into `720 C/M`; `AH3` gives `|redT2 (4M) − redT2 (2M)| ≤ 675/M`. Summing the
  six terms of root 1247: at every `M ≥ 2`,
  `|oneLoopChargedPart (4M) − oneLoopChargedPart (2M) + (11/(3π²)) log 2| ≤ 608522355/√M`. Along
  the dyadic sides the corrected doubling difference between the sides `2^(k+2)` and `2^(k+3)`
  is at most `608522355 (3/4)^k`, so these differences are absolutely summable, the sequence
  `oneLoopChargedPart (2^(k+2)) + (11/(3π²)) log 2^(k+2)` converges to a constant `B`, and
  `|oneLoopChargedPart (2^(k+2)) + (11/(3π²)) log 2^(k+2) − B| ≤ 2434089420 (3/4)^k` at every
  `k`.
* `AH19` (`log_side_succ_sub`, `abs_oneLoopChargedPart_dyadic_base_le`,
  `summable_oneLoopChargedPart_doubling_base`,
  `exists_abs_oneLoopChargedPart_base_add_log_sub_le`). THE LAW ALONG THE SIDES `2^J M`, AT
  EVERY BASE `M ≥ 1`. The doubling bound of `AH18` holds between the sides `2M′` and `4M′` at
  every `M′ ≥ 2`; at `M′ = 2^(J+1) M` it is at most `608522355 (3/4)^J`. So at every base
  `M ≥ 1` the corrected doubling differences along the sides `2^J M` are absolutely summable,
  and there is a constant `B` of the base with
  `|oneLoopChargedPart N + (11/(3π²)) log N − B| ≤ 2434089420 (3/4)^J` at every side
  `N = 2^(J+2) M`.
* `AH20` (`eleven_div_three_pi_sq_mul_log_two_eq`,
  `eleven_div_three_pi_sq_eq_eight_mul_beta0Coeff`,
  `abs_oneLoopChargedPart_doubling_add_two_oneLoopStep_le`,
  `tendsto_oneLoopChargedPart_doubling_base`). THE STEP OF THE LAW IN THE UNITS OF THE COLD
  LINE. `(11/(3π²)) log 2 = 2 · su2OneLoopStep`, the one-loop step `(log 2)/κ`, `κ = 6π²/11`, of
  root 121 (the law is in Wilson's coupling `4/g²`, the cold line in the coupling `2/g²` of the
  kernel), and `11/(3π²) = 8 b₀` with `b₀ = 11/(24π²)` the first coefficient of the beta
  function of `SU(2)` (`beta0Coeff 2`). So the doubling bound of `AH18` reads
  `|oneLoopChargedPart (4M) − oneLoopChargedPart (2M) + 2 · su2OneLoopStep| ≤ 608522355/√M`,
  and along the sides `2^J M` of every base `M ≥ 1` the doubling differences of the charged
  part tend to `−2 · su2OneLoopStep`.
* `AH21` (`oneLoopLine_add_shift`, `oneLoopLine_even`, `oneLoopLine_dyadic`,
  `abs_oneLoopLine_gain_sub_le`, `tendsto_oneLoopLine_gain`, `tendsto_oneLoopLine_atTop`, with
  the line `oneLoopLine`). THE LINE OF CONSTANT ONE-LOOP READING. `oneLoopLine b N` is the
  coupling at which the one-loop reading `β + oneLoopBackgroundShift N` of the box of side `N`
  takes the value `b`. At the even sides it is `b + 1/4 − oneLoopChargedPart N` (the neutral
  part of the reading is `−1/4` there, root 1247). Between the sides `2M` and `4M`, `M ≥ 2`,
  the line of every level rises by `2 · su2OneLoopStep` up to `608522355/√M`; along the sides
  `2^J M` of every base `M ≥ 1` its gain per doubling tends to `2 · su2OneLoopStep` and the
  line tends to infinity.

## From which hypotheses
None beyond the sides named (`N ≥ 1`; `M ≥ 1` for the even sides `2M`; `M ≥ 2` for the doubling
bounds of `AH14` to `AH18`): identities and bounds of finite sums of sines and cosines and of
integrals of powers against exponentials. `AH17` uses the closed form of the Ward sum and `AH18`
the six terms, both of root 1247.

## How it meets the other roots
Root 1247 holds the exact half: the charged part as six terms and the Ward sum in closed form.
The law of the logarithm of the charged part, `oneLoopChargedPart N = −(11/(3π²)) log N + B +
R(N)`, is in this module in three forms: the doubling bound between the sides `2M` and `4M` at
every `M ≥ 2` (`AH18`); the absolute summability of the corrected doubling differences along
the sides `2^J M` at every base `M ≥ 1` (`AH19`), the form a tower of block steps of the
factor two reads; and the limit along the sides `2^J M` with the rate `2434089420 (3/4)^J`
(`AH19`, and `AH18` at the base one). Of the six terms `freeT` carries the logarithm (`AH13`),
the doubling differences of `wardT`, `redT1`, `redT3` and `redT4` are of the order `1/M`
(`AH14` to `AH17`), and `redT2` falls (`AH3`). What the two sharper forms of the law ask beyond
the statements of this module, by name: the comparison of two sides that no doubling relates
(the midpoint rule in four dimensions for the summand of the charged part), which gives one
constant `B` at every base and the remainder `C (1 + log N)/N²`.
`AH20` and `AH21` meet root 121 (`su2OneLoopStep`, the step of the cold line per doubling) and
the first coefficient of the beta function (`beta0Coeff`, `BalabanUVMultiscale`). The line of
`AH21` is a statement about the one-loop reading; the last cold couplings of Wilson's measure
(root 1260) are read on the measure itself, and no statement of this module compares the two.

## The domain of the theorems
Every side `N ≥ 1`; `AH1` at every momentum of the box; `AH8`, `AH9` and `AH13` at the even
sides; `AH14` to `AH17` and the doubling bound of `AH18` between the sides `2M` and `4M` with
`M ≥ 2`; the dyadic statements of `AH18` at the sides `2^k` with `k ≥ 2`; `AH19` at the sides
`2^J M` with `J ≥ 2` and every base `M ≥ 1`; `AH20` at every `M ≥ 2` (the doubling bound) and
every base `M ≥ 1` (the limit); `AH21` at every level `b`, at the even sides `2M` with `M ≥ 2`
and at the sides `2^k M` with `k ≥ 2`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

namespace Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D

/-! ### The squared lattice momenta and the heat sums -/

/-- The squared lattice momentum of the antiperiodic index `n`: `2 − 2 cos k`. -/
noncomputable def xR (N n : ℕ) : ℝ := 2 - 2 * cs N (2 * n + 1)

theorem lamR_eq_xR (N q a b c : ℕ) :
    lamR N q a b c = xR N q + xR N a + xR N b + xR N c := rfl

theorem xR_pos (N : ℕ) (hN : 0 < N) (n : ℕ) : 0 < xR N n := by
  have h := cs_odd_lt_one N hN n
  unfold xR
  linarith

theorem xR_le_four (N n : ℕ) : xR N n ≤ 4 := by
  have h := Real.neg_one_le_cos (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / N)
  unfold xR cs
  linarith

/-- The cosine of a doubled angle in the table. -/
theorem cs_two_mul (N m : ℕ) : cs N (2 * m) = 2 * cs N m ^ 2 - 1 := by
  have h : Real.pi * ((2 * m : ℕ) : ℝ) / N = 2 * (Real.pi * (m : ℝ) / N) := by
    push_cast
    ring
  unfold cs
  rw [h, Real.cos_two_mul]

/-- The heat sum of order `j`: the mean over the antiperiodic momenta of `x^j e^{−t x}`,
`x = 2 − 2 cos k`. -/
noncomputable def heatSum (N j : ℕ) (t : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, xR N n ^ j * Real.exp (-(t * xR N n))

theorem sum_eq_mul_heatSum (N : ℕ) (hN : 0 < N) (j : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.range N, xR N n ^ j * Real.exp (-(t * xR N n)) = N * heatSum N j t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold heatSum
  rw [← mul_assoc, mul_one_div_cancel hN', one_mul]

/-- The integrand of the free term in the heat sums:
`(2/3) t³ (4 h₁ − h₂)² h₀² − 4 h₀⁴ − t (32 h₀⁴ − 16 h₁ h₀³ + 2 h₁² h₀²)`. -/
noncomputable def freeQ (N : ℕ) (t : ℝ) : ℝ :=
  (2 / 3) * t ^ 3 * (4 * heatSum N 1 t - heatSum N 2 t) ^ 2 * heatSum N 0 t ^ 2
    - 4 * heatSum N 0 t ^ 4
    - t * (32 * heatSum N 0 t ^ 4 - 16 * heatSum N 1 t * heatSum N 0 t ^ 3
      + 2 * heatSum N 1 t ^ 2 * heatSum N 0 t ^ 2)

/-! ### The Schwinger integrals -/

theorem integrableOn_pow_mul_exp_neg (n : ℕ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(t * l))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := l)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) one_pos hl
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul, mul_comm l t]

/-- `∫₀^∞ tⁿ e^{−t λ} dt = n!/λ^{n+1}` for `λ > 0`. -/
theorem integral_pow_mul_exp_neg (n : ℕ) {l : ℝ} (hl : 0 < l) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(t * l)) = (n.factorial : ℝ) / l ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := l)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) hl
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(t * l))
      = ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(l * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast, mul_comm l t]
  have hpow : (1 / l) ^ ((n : ℝ) + 1) = 1 / l ^ (n + 1) := by
    have h1 : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_natCast, one_div_pow]
  rw [hcongr, h, hpow, Real.Gamma_nat_eq_factorial]
  ring

/-! ### The free term as an integral of heat sums -/

/-- The integrand of the free term at one momentum. -/
noncomputable def freeG (N q a b c : ℕ) (t : ℝ) : ℝ :=
  ((8 / 3) * t ^ 3 * ((4 * xR N q - xR N q ^ 2) * (4 * xR N a - xR N a ^ 2)) - 16
      - t * (128 - 48 * xR N a - 16 * xR N q + 4 * xR N a ^ 2 - 4 * xR N q ^ 2
        + 8 * xR N q * xR N a))
    * Real.exp (-(t * lamR N q a b c))

theorem integrableOn_freeG (N : ℕ) (hN : 0 < N) (q a b c : ℕ) :
    IntegrableOn (fun t ↦ freeG N q a b c t) (Set.Ioi 0) := by
  have hl := lamR_pos N hN q a b c
  have i3 := integrableOn_pow_mul_exp_neg 3 hl
  have i1 := integrableOn_pow_mul_exp_neg 1 hl
  have i0 := integrableOn_pow_mul_exp_neg 0 hl
  have hfun : (fun t ↦ freeG N q a b c t) = fun t ↦
      (8 / 3) * ((4 * xR N q - xR N q ^ 2) * (4 * xR N a - xR N a ^ 2))
          * (t ^ 3 * Real.exp (-(t * lamR N q a b c)))
        - 16 * (t ^ 0 * Real.exp (-(t * lamR N q a b c)))
        - (128 - 48 * xR N a - 16 * xR N q + 4 * xR N a ^ 2 - 4 * xR N q ^ 2
          + 8 * xR N q * xR N a) * (t ^ 1 * Real.exp (-(t * lamR N q a b c))) := by
    funext t
    unfold freeG
    ring
  rw [hfun]
  exact ((i3.const_mul _).sub (i0.const_mul _)).sub (i1.const_mul _)

/-- The summand of the free term at one momentum is the Schwinger integral of its integrand. -/
theorem freeSummand_eq_integral (N : ℕ) (hN : 0 < N) (q a b c : ℕ) :
    256 * sn N (2 * q + 1) ^ 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 4
        - 16 / lamR N q a b c - xi0 N q a / lamR N q a b c ^ 2
      = ∫ t in Set.Ioi (0 : ℝ), freeG N q a b c t := by
  have hl := lamR_pos N hN q a b c
  have i3 := integrableOn_pow_mul_exp_neg 3 hl
  have i1 := integrableOn_pow_mul_exp_neg 1 hl
  have i0 := integrableOn_pow_mul_exp_neg 0 hl
  have h3 := integral_pow_mul_exp_neg 3 hl
  have h1 := integral_pow_mul_exp_neg 1 hl
  have h0 := integral_pow_mul_exp_neg 0 hl
  have hfun : (fun t ↦ freeG N q a b c t) = fun t ↦
      (8 / 3) * ((4 * xR N q - xR N q ^ 2) * (4 * xR N a - xR N a ^ 2))
          * (t ^ 3 * Real.exp (-(t * lamR N q a b c)))
        - 16 * (t ^ 0 * Real.exp (-(t * lamR N q a b c)))
        - (128 - 48 * xR N a - 16 * xR N q + 4 * xR N a ^ 2 - 4 * xR N q ^ 2
          + 8 * xR N q * xR N a) * (t ^ 1 * Real.exp (-(t * lamR N q a b c))) := by
    funext t
    unfold freeG
    ring
  have hs1 : sn N (2 * q + 1) ^ 2 = (4 * xR N q - xR N q ^ 2) / 4 := by
    rw [sn_sq]
    unfold xR
    ring
  have hs2 : 1 - cs N (2 * a + 1) ^ 2 = (4 * xR N a - xR N a ^ 2) / 4 := by
    unfold xR
    ring
  have hxi : xi0 N q a = 128 - 48 * xR N a - 16 * xR N q + 4 * xR N a ^ 2 - 4 * xR N q ^ 2
      + 8 * xR N q * xR N a := by
    have h2 : cs N (4 * q + 2) = 2 * cs N (2 * q + 1) ^ 2 - 1 := by
      have h4 : 4 * q + 2 = 2 * (2 * q + 1) := by ring
      rw [h4, cs_two_mul]
    unfold xi0 xR
    rw [h2]
    ring
  have j3 : IntegrableOn (fun t : ℝ ↦
      (8 / 3) * ((4 * xR N q - xR N q ^ 2) * (4 * xR N a - xR N a ^ 2))
        * (t ^ 3 * Real.exp (-(t * lamR N q a b c)))) (Set.Ioi 0) := i3.const_mul _
  have j0 : IntegrableOn (fun t : ℝ ↦
      16 * (t ^ 0 * Real.exp (-(t * lamR N q a b c)))) (Set.Ioi 0) := i0.const_mul _
  have j1 : IntegrableOn (fun t : ℝ ↦
      (128 - 48 * xR N a - 16 * xR N q + 4 * xR N a ^ 2 - 4 * xR N q ^ 2
        + 8 * xR N q * xR N a) * (t ^ 1 * Real.exp (-(t * lamR N q a b c)))) (Set.Ioi 0) :=
    i1.const_mul _
  have j30 : IntegrableOn (fun t : ℝ ↦
      (8 / 3) * ((4 * xR N q - xR N q ^ 2) * (4 * xR N a - xR N a ^ 2))
          * (t ^ 3 * Real.exp (-(t * lamR N q a b c)))
        - 16 * (t ^ 0 * Real.exp (-(t * lamR N q a b c)))) (Set.Ioi 0) := j3.sub j0
  rw [hfun, integral_sub j30 j1, integral_sub j3 j0, integral_const_mul, integral_const_mul,
    integral_const_mul, h3, h1, h0, hs1, hs2, hxi]
  have hl' := hl.ne'
  simp only [Nat.factorial]
  field_simp
  ring

/-- A sum over the box of a product of four functions of one index each. -/
theorem sum4_prod (s : Finset ℕ) (f g h k : ℕ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, f q * g a * h b * k c
      = (∑ n ∈ s, f n) * (∑ n ∈ s, g n) * (∑ n ∈ s, h n) * (∑ n ∈ s, k n) := by
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- The sum over the box of the integrands at the momenta is `4 N⁴` times the integrand in the
heat sums: the exponential of the propagator's denominator is a product over the four
directions. -/
theorem sum_freeG (N : ℕ) (hN : 0 < N) (t : ℝ) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
        freeG N q a b c t
      = 4 * (N : ℝ) ^ 4 * freeQ N t := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ q a b c, Real.exp (-(t * lamR N q a b c))
      = Real.exp (-(t * xR N q)) * Real.exp (-(t * xR N a)) * Real.exp (-(t * xR N b))
        * Real.exp (-(t * xR N c)) := by
    intro q a b c
    rw [lamR_eq_xR, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hg : ∀ q a b c, freeG N q a b c t
      = (8 / 3) * t ^ 3
          * (((4 * xR N q - xR N q ^ 2) * Real.exp (-(t * xR N q)))
            * ((4 * xR N a - xR N a ^ 2) * Real.exp (-(t * xR N a)))
            * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
        - 16 * (Real.exp (-(t * xR N q)) * Real.exp (-(t * xR N a))
            * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
        - t * (128 * (Real.exp (-(t * xR N q)) * Real.exp (-(t * xR N a))
              * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
            - 48 * (Real.exp (-(t * xR N q)) * (xR N a * Real.exp (-(t * xR N a)))
              * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
            - 16 * ((xR N q * Real.exp (-(t * xR N q))) * Real.exp (-(t * xR N a))
              * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
            + 4 * (Real.exp (-(t * xR N q)) * (xR N a ^ 2 * Real.exp (-(t * xR N a)))
              * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
            - 4 * ((xR N q ^ 2 * Real.exp (-(t * xR N q))) * Real.exp (-(t * xR N a))
              * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))
            + 8 * ((xR N q * Real.exp (-(t * xR N q))) * (xR N a * Real.exp (-(t * xR N a)))
              * Real.exp (-(t * xR N b)) * Real.exp (-(t * xR N c)))) := by
    intro q a b c
    unfold freeG
    rw [hexp]
    ring
  have h0 : ∑ n ∈ Finset.range N, Real.exp (-(t * xR N n)) = N * heatSum N 0 t := by
    simpa using sum_eq_mul_heatSum N hN 0 t
  have h1 : ∑ n ∈ Finset.range N, xR N n * Real.exp (-(t * xR N n)) = N * heatSum N 1 t := by
    simpa using sum_eq_mul_heatSum N hN 1 t
  have h2 : ∑ n ∈ Finset.range N, xR N n ^ 2 * Real.exp (-(t * xR N n)) = N * heatSum N 2 t :=
    sum_eq_mul_heatSum N hN 2 t
  have hu : ∑ n ∈ Finset.range N, (4 * xR N n - xR N n ^ 2) * Real.exp (-(t * xR N n))
      = N * (4 * heatSum N 1 t - heatSum N 2 t) := by
    have h : ∀ n ∈ Finset.range N, (4 * xR N n - xR N n ^ 2) * Real.exp (-(t * xR N n))
        = 4 * (xR N n * Real.exp (-(t * xR N n))) - xR N n ^ 2 * Real.exp (-(t * xR N n)) :=
      fun n _ ↦ by ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    ring
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum4_prod,
    h0, h1, h2, hu]
  unfold freeQ
  ring

/-- `LL3` (`freeT_eq_integral`). THE TERM WITHOUT THE BACKGROUND IS AN INTEGRAL OF HEAT SUMS: by
`1/λⁿ⁺¹ = (1/n!) ∫₀^∞ tⁿ e^{−tλ} dt` the sum over the momentum box factorises over the four
directions, and `freeT N = ∫₀^∞ [(2/3) t³ (4 h₁ − h₂)² h₀² − 4 h₀⁴ − t (32 h₀⁴ − 16 h₁ h₀³ +
2 h₁² h₀²)] dt`, `h_j(t)` the mean over the antiperiodic momenta of `x^j e^{−t x}`. -/
theorem freeT_eq_integral (N : ℕ) (hN : 0 < N) :
    freeT N = ∫ t in Set.Ioi (0 : ℝ), freeQ N t := by
  have hN4 : (N : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (by omega))
  have I4 : ∀ a b c q, Integrable (fun t ↦ freeG N q a b c t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun a b c q ↦ integrableOn_freeG N hN q a b c
  have I3 : ∀ a b c, Integrable (fun t ↦ ∑ q ∈ Finset.range N, freeG N q a b c t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun a b c ↦ integrable_finsetSum _ fun q _ ↦ I4 a b c q
  have I2 : ∀ a b, Integrable (fun t ↦ ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
      freeG N q a b c t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun a b ↦ integrable_finsetSum _ fun c _ ↦ I3 a b c
  have I1 : ∀ a, Integrable (fun t ↦ ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
      ∑ q ∈ Finset.range N, freeG N q a b c t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun a ↦ integrable_finsetSum _ fun b _ ↦ I2 a b
  have hex : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, ∫ t in Set.Ioi (0 : ℝ), freeG N q a b c t
      = ∫ t in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N, freeG N q a b c t := by
    rw [integral_finsetSum _ fun a _ ↦ I1 a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ I2 a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ I3 a b c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ I4 a b c q]
  unfold freeT boxSum
  simp only [freeSummand_eq_integral N hN]
  rw [hex]
  simp only [sum_freeG N hN]
  rw [integral_const_mul]
  field_simp

/-! ### The half-angle sines and the odd harmonic sum -/

/-- The half-angle sine of the antiperiodic index `n`: `sin (π (2n+1) / (2N))`. -/
noncomputable def sh (N n : ℕ) : ℝ := Real.sin (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N))

/-- The squared lattice momentum is four times the square of the half-angle sine. -/
theorem xR_eq_sh (N n : ℕ) : xR N n = 4 * sh N n ^ 2 := by
  have h : Real.pi * ((2 * n + 1 : ℕ) : ℝ) / N =
      2 * (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N)) := by ring
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N))
  unfold xR cs sh
  rw [h, Real.cos_two_mul]
  linarith

theorem sh_pos (N n : ℕ) (hn : n < N) : 0 < sh N n := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hlt : ((2 * n + 1 : ℕ) : ℝ) < 2 * N := by exact_mod_cast (by omega : 2 * n + 1 < 2 * N)
  unfold sh
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

/-- Jordan's inequality on the lower half of the indices: `(2n+1)/N ≤ sin (π (2n+1) / (2N))`
when `2n+1 ≤ N`. -/
theorem sh_ge (N n : ℕ) (hN : 0 < N) (h : 2 * n + 1 ≤ N) :
    ((2 * n + 1 : ℕ) : ℝ) / N ≤ sh N n := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h
  have hx0 : 0 ≤ Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N) := by positivity
  have hx1 : Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have e : 2 / Real.pi * (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N)) =
      ((2 * n + 1 : ℕ) : ℝ) / N := by
    have hπ := Real.pi_ne_zero
    field_simp
  unfold sh
  rw [← e]
  exact hj

/-- The reflection `n ↦ N − 1 − n` of the antiperiodic indices fixes the half-angle sine. -/
theorem sh_reflect (N n : ℕ) (hn : n < N) : sh N (N - 1 - n) = sh N n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) = 2 * (N : ℝ) - ((2 * n + 1 : ℕ) : ℝ) := by
    have h1 : 2 * (N - 1 - n) + 1 + (2 * n + 1) = 2 * N := by omega
    have h2 : ((2 * (N - 1 - n) + 1 + (2 * n + 1) : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
      rw [h1]
    push_cast at h2 ⊢
    linarith
  have h : Real.pi * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) / (2 * N) =
      Real.pi - Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * N) := by
    rw [hc]
    field_simp
  unfold sh
  rw [h, Real.sin_pi_sub]

/-- The inverse half-angle sine is at most `N/(2n+1) + N/(2(N−1−n)+1)`. -/
theorem inv_sh_le (N n : ℕ) (hn : n < N) :
    1 / sh N n ≤ (N : ℝ) / ((2 * n + 1 : ℕ) : ℝ) +
      (N : ℝ) / ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos := sh_pos N n hn
  have ha : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) := by positivity
  have h1 : 0 ≤ (N : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have h2 : 0 ≤ (N : ℝ) / ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) := by positivity
  by_cases h : 2 * n + 1 ≤ N
  · have hge := sh_ge N n hN h
    have hq : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) / N := by positivity
    have h3 : 1 / sh N n ≤ 1 / (((2 * n + 1 : ℕ) : ℝ) / N) := one_div_le_one_div_of_le hq hge
    have h4 : 1 / (((2 * n + 1 : ℕ) : ℝ) / N) = (N : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
      field_simp
    linarith
  · have hn' : N - 1 - n < N := by omega
    have h' : 2 * (N - 1 - n) + 1 ≤ N := by omega
    have hge := sh_ge N (N - 1 - n) hN h'
    rw [sh_reflect N n hn] at hge
    have hq : (0 : ℝ) < ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) / N := by positivity
    have h3 : 1 / sh N n ≤ 1 / (((2 * (N - 1 - n) + 1 : ℕ) : ℝ) / N) :=
      one_div_le_one_div_of_le hq hge
    have h4 : 1 / (((2 * (N - 1 - n) + 1 : ℕ) : ℝ) / N) =
        (N : ℝ) / ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) := by
      field_simp
    linarith

/-- The odd harmonic sum: `Σ_{n<N} 1/(2n+1) ≤ 1 + log N` for `N ≥ 1`. -/
theorem sum_inv_odd_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.sum_range_succ]
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hlog : 1 - ((K : ℝ) + 1)⁻¹ * K ≤ Real.log (((K : ℝ) + 1) / K) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := ((K : ℝ) + 1) / K) (by positivity)
      rw [inv_div] at h
      have e : (K : ℝ) / (K + 1) = ((K : ℝ) + 1)⁻¹ * K := by ring
      rw [e] at h
      exact h
    have hsplit : Real.log (((K : ℝ) + 1) / K) = Real.log ((K : ℝ) + 1) - Real.log K :=
      Real.log_div (by positivity) (by positivity)
    have hterm : (1 : ℝ) / ((2 * K + 1 : ℕ) : ℝ) ≤ 1 - ((K : ℝ) + 1)⁻¹ * K := by
      have e : 1 - ((K : ℝ) + 1)⁻¹ * K = 1 / ((K : ℝ) + 1) := by
        field_simp
        ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    push_cast at ih hterm ⊢
    linarith

/-- The sum of the inverse half-angle sines: `Σ_{n<N} 1/sin(π (2n+1)/(2N)) ≤ 2N (1 + log N)`. -/
theorem sum_inv_sh_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, 1 / sh N n ≤ 2 * (N : ℝ) * (1 + Real.log N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ n ∈ Finset.range N, 1 / sh N n ≤
      ∑ n ∈ Finset.range N, ((N : ℝ) / ((2 * n + 1 : ℕ) : ℝ) +
        (N : ℝ) / ((2 * (N - 1 - n) + 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun n hn ↦ inv_sh_le N n (Finset.mem_range.mp hn)
  have h2 : ∑ n ∈ Finset.range N, (N : ℝ) / ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) =
      ∑ n ∈ Finset.range N, (N : ℝ) / ((2 * n + 1 : ℕ) : ℝ) :=
    Finset.sum_range_reflect (fun n ↦ (N : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) N
  have h3 : ∑ n ∈ Finset.range N, (N : ℝ) / ((2 * n + 1 : ℕ) : ℝ) =
      (N : ℝ) * ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have h4 := sum_inv_odd_le N hN
  rw [Finset.sum_add_distrib, h2, h3] at h1
  have h5 := mul_le_mul_of_nonneg_left h4 hN'.le
  linarith

/-! ### The second term with the factor `p̂²` -/

/-- AM–GM in four non-negative reals: `16 a b c d ≤ (a² + b² + c² + d²)²`. -/
theorem sixteen_mul_le_sq_sum_sq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : 16 * (a * b * c * d) ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  have h1 : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 2 * (c * d) ≤ c ^ 2 + d ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hcd : 0 ≤ c * d := mul_nonneg hc hd
  have h3 : 2 * (a * b) + 2 * (c * d) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by linarith
  have h4 : (2 * (a * b) + 2 * (c * d)) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  nlinarith [sq_nonneg (a * b - c * d)]

/-- The inverse square of the propagator's denominator is at most the product of the inverse
half-angle sines over `256`. -/
theorem inv_lamR_sq_le (N q a b c : ℕ) (hq : q < N) (ha : a < N) (hb : b < N) (hc : c < N) :
    1 / lamR N q a b c ^ 2 ≤
      (1 / 256) * ((1 / sh N q) * (1 / sh N a) * (1 / sh N b) * (1 / sh N c)) := by
  have sq := sh_pos N q hq
  have sa := sh_pos N a ha
  have sb := sh_pos N b hb
  have sc := sh_pos N c hc
  have hl : lamR N q a b c = 4 * (sh N q ^ 2 + sh N a ^ 2 + sh N b ^ 2 + sh N c ^ 2) := by
    rw [lamR_eq_xR, xR_eq_sh, xR_eq_sh, xR_eq_sh, xR_eq_sh]
    ring
  have hamgm := sixteen_mul_le_sq_sum_sq sq.le sa.le sb.le sc.le
  have hprod : 0 < sh N q * sh N a * sh N b * sh N c := by positivity
  have hle : 256 * (sh N q * sh N a * sh N b * sh N c) ≤ lamR N q a b c ^ 2 := by
    rw [hl]
    have e4 : (4 * (sh N q ^ 2 + sh N a ^ 2 + sh N b ^ 2 + sh N c ^ 2)) ^ 2 =
        16 * (sh N q ^ 2 + sh N a ^ 2 + sh N b ^ 2 + sh N c ^ 2) ^ 2 := by ring
    rw [e4]
    linarith
  have h1 : 1 / lamR N q a b c ^ 2 ≤ 1 / (256 * (sh N q * sh N a * sh N b * sh N c)) :=
    one_div_le_one_div_of_le (by positivity) hle
  have e : 1 / (256 * (sh N q * sh N a * sh N b * sh N c)) =
      (1 / 256) * ((1 / sh N q) * (1 / sh N a) * (1 / sh N b) * (1 / sh N c)) := by
    field_simp
  rw [e] at h1
  exact h1

/-- The sum over the box of the inverse square of the propagator's denominator is at most
`N⁴ (1 + log N)⁴ / 16`. -/
theorem boxSum_inv_lamR_sq_le (N : ℕ) (hN : 1 ≤ N) :
    boxSum N (fun q a b c ↦ 1 / lamR N q a b c ^ 2) ≤
      (N : ℝ) ^ 4 * (1 + Real.log N) ^ 4 / 16 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : boxSum N (fun q a b c ↦ 1 / lamR N q a b c ^ 2) ≤
      boxSum N (fun q a b c ↦
        (1 / 256) * ((1 / sh N q) * (1 / sh N a) * (1 / sh N b) * (1 / sh N c))) := by
    unfold boxSum
    refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
      Finset.sum_le_sum fun c hc ↦ Finset.sum_le_sum fun q hq ↦ ?_
    exact inv_lamR_sq_le N q a b c (Finset.mem_range.mp hq) (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb) (Finset.mem_range.mp hc)
  have h2 : boxSum N (fun q a b c ↦
        (1 / 256) * ((1 / sh N q) * (1 / sh N a) * (1 / sh N b) * (1 / sh N c))) =
      (1 / 256) * (∑ n ∈ Finset.range N, 1 / sh N n) ^ 4 := by
    unfold boxSum
    simp only [← Finset.mul_sum]
    rw [sum4_prod]
    ring
  have h3 := sum_inv_sh_le N hN
  have h0 : 0 ≤ ∑ n ∈ Finset.range N, 1 / sh N n :=
    Finset.sum_nonneg fun n hn ↦ by
      have := sh_pos N n (Finset.mem_range.mp hn)
      positivity
  have h4 : (∑ n ∈ Finset.range N, 1 / sh N n) ^ 4 ≤ (2 * (N : ℝ) * (1 + Real.log N)) ^ 4 :=
    pow_le_pow_left₀ h0 h3 4
  rw [h2] at h1
  have e : (2 * (N : ℝ) * (1 + Real.log N)) ^ 4 = 16 * ((N : ℝ) ^ 4 * (1 + Real.log N) ^ 4) := by
    ring
  rw [e] at h4
  linarith

/-- The square of the lattice momentum of the background is at most `(2π/N)²`. -/
theorem p2R_le (N : ℕ) : p2R N ≤ (2 * Real.pi / N) ^ 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / N)
  have e : cs N 2 = Real.cos (2 * Real.pi / N) := by
    unfold cs
    congr 1
    push_cast
    ring
  unfold p2R
  rw [e]
  linarith

theorem p2R_nonneg (N : ℕ) : 0 ≤ p2R N := by
  have h := Real.cos_le_one (Real.pi * ((2 : ℕ) : ℝ) / N)
  unfold p2R cs
  linarith

/-- `LL4` (`abs_redT2_le`). THE SECOND TERM WITH THE FACTOR `p̂²` IS OF THE ORDER
`log⁴ N / N²`: at every side `N ≥ 1`, `|redT2 N| ≤ (5 π² / 4) (1 + log N)⁴ / N²`. -/
theorem abs_redT2_le (N : ℕ) (hN : 1 ≤ N) :
    |redT2 N| ≤ 5 * Real.pi ^ 2 / 4 * (1 + Real.log N) ^ 4 / (N : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 := p2R_nonneg N
  have hp := p2R_le N
  have hnum : ∀ q a b c : ℕ, q < N → a < N → b < N → c < N →
      |(4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)) /
          lamR N q a b c ^ 2| ≤ 20 * (1 / lamR N q a b c ^ 2) := by
    intro q a b c _ _ _ _
    have hl := lamR_pos N (by omega) q a b c
    have c1 : |cs N (4 * q + 2)| ≤ 1 := Real.abs_cos_le_one _
    have c2 : |cs N (2 * a + 1)| ≤ 1 := Real.abs_cos_le_one _
    have c3 : |cs N (2 * q + 1)| ≤ 1 := Real.abs_cos_le_one _
    rw [abs_le] at c1 c2 c3
    have p1 : 0 ≤ 1 + cs N (2 * a + 1) - cs N (2 * q + 1) -
        cs N (2 * a + 1) * cs N (2 * q + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cs N (2 * a + 1))
        (by linarith : (0 : ℝ) ≤ 1 - cs N (2 * q + 1))]
    have p2 : 0 ≤ 1 + cs N (2 * a + 1) + cs N (2 * q + 1) +
        cs N (2 * a + 1) * cs N (2 * q + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cs N (2 * a + 1))
        (by linarith : (0 : ℝ) ≤ 1 + cs N (2 * q + 1))]
    have hn : |4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)| ≤ 20 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < lamR N q a b c ^ 2)]
    have h1 : |4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)| /
        lamR N q a b c ^ 2 ≤ 20 / lamR N q a b c ^ 2 :=
      div_le_div_of_nonneg_right hn (by positivity)
    have e : 20 * (1 / lamR N q a b c ^ 2) = 20 / lamR N q a b c ^ 2 := by ring
    rw [e]
    exact h1
  have hbox : |boxSum N (fun q a b c ↦
      (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)) /
        lamR N q a b c ^ 2)| ≤ 20 * boxSum N (fun q a b c ↦ 1 / lamR N q a b c ^ 2) := by
    unfold boxSum
    simp only [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
    exact hnum q a b c (Finset.mem_range.mp hq) (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb) (Finset.mem_range.mp hc)
  have hsum := boxSum_inv_lamR_sq_le N hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hfac : 0 ≤ p2R N / (4 * (N : ℝ) ^ 4) := by positivity
  unfold redT2
  rw [abs_mul, abs_neg, abs_of_nonneg hfac]
  have h1 : p2R N / (4 * (N : ℝ) ^ 4) *
      |boxSum N (fun q a b c ↦
        (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)) /
          lamR N q a b c ^ 2)| ≤
      p2R N / (4 * (N : ℝ) ^ 4) * (20 * ((N : ℝ) ^ 4 * (1 + Real.log N) ^ 4 / 16)) :=
    mul_le_mul_of_nonneg_left (hbox.trans (by linarith)) hfac
  have e : p2R N / (4 * (N : ℝ) ^ 4) * (20 * ((N : ℝ) ^ 4 * (1 + Real.log N) ^ 4 / 16)) =
      p2R N * (5 / 16 * (1 + Real.log N) ^ 4) := by
    field_simp
    ring
  have h2 : p2R N * (5 / 16 * (1 + Real.log N) ^ 4) ≤
      (2 * Real.pi / N) ^ 2 * (5 / 16 * (1 + Real.log N) ^ 4) :=
    mul_le_mul_of_nonneg_right hp (by positivity)
  have e2 : (2 * Real.pi / N) ^ 2 * (5 / 16 * (1 + Real.log N) ^ 4) =
      5 * Real.pi ^ 2 / 4 * (1 + Real.log N) ^ 4 / (N : ℝ) ^ 2 := by
    field_simp
    ring
  linarith


/-! ### The heat sums: bounds uniform in the side -/

theorem xR_nonneg (N n : ℕ) : 0 ≤ xR N n := by
  rw [xR_eq_sh]
  positivity

theorem heatSum_nonneg (N j : ℕ) (t : ℝ) : 0 ≤ heatSum N j t := by
  unfold heatSum
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun n _ ↦
    mul_nonneg (pow_nonneg (xR_nonneg N n) j) (Real.exp_pos _).le

/-- `1/(c² + x²) ≤ 1/(x + c − 1) − 1/(x + c + 1)` for `x ≥ 1` and `c > 0`. -/
theorem inv_sq_add_sq_le {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    1 / (c ^ 2 + x ^ 2) ≤ 1 / (x + c - 1) - 1 / (x + c + 1) := by
  have h1 : 0 < x + c - 1 := by linarith
  have h2 : 0 < x + c + 1 := by linarith
  have h3 : 0 < c ^ 2 + x ^ 2 := by positivity
  have e : 1 / (x + c - 1) - 1 / (x + c + 1) = 2 / ((x + c - 1) * (x + c + 1)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ h3 (by positivity)]
  nlinarith [sq_nonneg (x - c)]

/-- The sum over the odd integers of `1/(c² + m²)` is at most `1/c`: the terms are bounded by
a telescoping sum. -/
theorem sum_inv_sq_add_odd_sq_le {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∑ n ∈ Finset.range K, 1 / (c ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / c := by
  have hterm : ∀ n : ℕ, 1 / (c ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (2 * (n : ℝ) + c) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + c) := by
    intro n
    have hx : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      have h : 1 ≤ 2 * n + 1 := by omega
      exact_mod_cast h
    have h := inv_sq_add_sq_le hc hx
    have e1 : ((2 * n + 1 : ℕ) : ℝ) + c - 1 = 2 * (n : ℝ) + c := by
      push_cast
      ring
    have e2 : ((2 * n + 1 : ℕ) : ℝ) + c + 1 = 2 * ((n + 1 : ℕ) : ℝ) + c := by
      push_cast
      ring
    rw [e1, e2] at h
    exact h
  have htel : ∑ n ∈ Finset.range K,
      (1 / (2 * (n : ℝ) + c) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + c)) =
        1 / (2 * ((0 : ℕ) : ℝ) + c) - 1 / (2 * (K : ℝ) + c) :=
    Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + c)) K
  have hpos : 0 ≤ 1 / (2 * (K : ℝ) + c) := by positivity
  have h0 : 1 / (2 * ((0 : ℕ) : ℝ) + c) = 1 / c := by
    simp
  calc ∑ n ∈ Finset.range K, 1 / (c ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.range K,
          (1 / (2 * (n : ℝ) + c) - 1 / (2 * ((n + 1 : ℕ) : ℝ) + c)) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = 1 / (2 * ((0 : ℕ) : ℝ) + c) - 1 / (2 * (K : ℝ) + c) := htel
    _ ≤ 1 / c := by
        rw [h0]
        linarith

/-- The Gaussian sum over the odd integers: `Σ_n e^{−a (2n+1)²} ≤ 1/√a` for every `a > 0`. -/
theorem sum_exp_neg_odd_sq_le {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ n ∈ Finset.range K, Real.exp (-(a * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hcpos : 0 < 1 / Real.sqrt a := by positivity
  have hc2 : (1 / Real.sqrt a) ^ 2 = 1 / a := by
    rw [div_pow, Real.sq_sqrt ha.le, one_pow]
  have hterm : ∀ n : ℕ, Real.exp (-(a * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) ≤
      (1 / a) * (1 / ((1 / Real.sqrt a) ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)) := by
    intro n
    have hy0 : 0 ≤ a * ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h1 : Real.exp (-(a * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) ≤
        1 / (1 + a * ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Real.add_one_le_exp (a * ((2 * n + 1 : ℕ) : ℝ) ^ 2)]
    have e : (1 / a) * (1 / ((1 / Real.sqrt a) ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)) =
        1 / (1 + a * ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [hc2]
      field_simp
    rw [e]
    exact h1
  have hfin : (1 / a) * (1 / (1 / Real.sqrt a)) = 1 / Real.sqrt a := by
    rw [one_div_one_div, one_div, inv_mul_eq_div, div_eq_div_iff ha.ne' hs.ne', one_mul]
    exact Real.mul_self_sqrt ha.le
  calc ∑ n ∈ Finset.range K, Real.exp (-(a * ((2 * n + 1 : ℕ) : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.range K,
          (1 / a) * (1 / ((1 / Real.sqrt a) ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
    _ = (1 / a) * ∑ n ∈ Finset.range K,
          1 / ((1 / Real.sqrt a) ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / a) * (1 / (1 / Real.sqrt a)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_add_odd_sq_le hcpos K) (by positivity)
    _ = 1 / Real.sqrt a := hfin

/-- At an antiperiodic momentum, `e^{−s x}` is at most the sum of the Gaussians of the index
and of the reflected index. -/
theorem exp_neg_xR_le (N n : ℕ) (hn : n < N) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-(s * xR N n)) ≤
      Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) +
        Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) ^ 2)) := by
  have hN : 0 < N := Nat.zero_lt_of_lt hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ m : ℕ, ((2 * m + 1 : ℕ) : ℝ) / N ≤ sh N n →
      Real.exp (-(s * xR N n)) ≤
        Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hge
    have hq : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) / N := by positivity
    have hsq : (((2 * m + 1 : ℕ) : ℝ) / N) ^ 2 ≤ sh N n ^ 2 := pow_le_pow_left₀ hq hge 2
    have e : 4 * s / (N : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 =
        s * (4 * (((2 * m + 1 : ℕ) : ℝ) / N) ^ 2) := by
      field_simp
    rw [xR_eq_sh, e]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (show 4 * (((2 * m + 1 : ℕ) : ℝ) / N) ^ 2 ≤
      4 * sh N n ^ 2 by linarith) hs
    linarith
  by_cases h : 2 * n + 1 ≤ N
  · have h1 := key n (sh_ge N n hN h)
    have h2 := (Real.exp_pos
      (-(4 * s / (N : ℝ) ^ 2 * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) ^ 2))).le
    linarith
  · have h' : 2 * (N - 1 - n) + 1 ≤ N := by omega
    have hge := sh_ge N (N - 1 - n) hN h'
    rw [sh_reflect N n hn] at hge
    have h1 := key (N - 1 - n) hge
    have h2 := (Real.exp_pos (-(4 * s / (N : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2))).le
    linarith

/-- `AH4` (`heatSum_zero_le`). THE HEAT SUM OF ORDER ZERO IS AT MOST `1/√s`, at every side
`N ≥ 1` and every time `s > 0`. -/
theorem heatSum_zero_le (N : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    heatSum N 0 s ≤ 1 / Real.sqrt s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < 4 * s / (N : ℝ) ^ 2 := by positivity
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : ∑ n ∈ Finset.range N, Real.exp (-(s * xR N n)) ≤
      ∑ n ∈ Finset.range N,
        (Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) +
          Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) ^ 2))) :=
    Finset.sum_le_sum fun n hn ↦ exp_neg_xR_le N n (Finset.mem_range.mp hn) hs.le
  have h2 : ∑ n ∈ Finset.range N,
      Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) ^ 2)) =
        ∑ n ∈ Finset.range N,
          Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) :=
    Finset.sum_range_reflect
      (fun n ↦ Real.exp (-(4 * s / (N : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2))) N
  have h3 := sum_exp_neg_odd_sq_le ha N
  have h4 : Real.sqrt (4 * s / (N : ℝ) ^ 2) = 2 * Real.sqrt s / N := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN'.le,
      show (4 : ℝ) * s = 2 ^ 2 * s by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h5 : 1 / (2 * Real.sqrt s / (N : ℝ)) = (N : ℝ) / (2 * Real.sqrt s) := by
    rw [one_div_div]
  rw [h4, h5] at h3
  rw [Finset.sum_add_distrib, h2] at h1
  unfold heatSum
  simp only [pow_zero, one_mul]
  calc 1 / (N : ℝ) * ∑ n ∈ Finset.range N, Real.exp (-(s * xR N n))
      ≤ 1 / (N : ℝ) * (2 * ((N : ℝ) / (2 * Real.sqrt s))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / Real.sqrt s := by
        field_simp

/-- `x^k e^{−s x} ≤ k! (2/s)^k e^{−(s/2) x}` for `x ≥ 0`. -/
theorem pow_mul_exp_neg_le_factorial (k : ℕ) {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ k * Real.exp (-(s * x)) ≤
      (k.factorial : ℝ) * (2 / s) ^ k * Real.exp (-(s / 2 * x)) := by
  have hy : 0 ≤ s / 2 * x := by positivity
  have h1 := Real.pow_div_factorial_le_exp (s / 2 * x) hy k
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (s / 2 * x) ^ k ≤ (k.factorial : ℝ) * Real.exp (s / 2 * x) := by
    rw [div_le_iff₀ hfact] at h1
    linarith
  have e1 : Real.exp (-(s * x)) = Real.exp (-(s / 2 * x)) * Real.exp (-(s / 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (s / 2 * x) * Real.exp (-(s / 2 * x)) = 1 := by
    rw [← Real.exp_add]
    simp
  have e3 : x ^ k = (2 / s) ^ k * (s / 2 * x) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hE := (Real.exp_pos (-(s / 2 * x))).le
  have h3 : (s / 2 * x) ^ k * Real.exp (-(s / 2 * x)) ≤ (k.factorial : ℝ) := by
    have h := mul_le_mul_of_nonneg_right h2 hE
    rw [mul_assoc, e2, mul_one] at h
    exact h
  have h4 : (0 : ℝ) ≤ (2 / s) ^ k := by positivity
  calc x ^ k * Real.exp (-(s * x))
      = (2 / s) ^ k * ((s / 2 * x) ^ k * Real.exp (-(s / 2 * x))) *
          Real.exp (-(s / 2 * x)) := by
        rw [e1, e3]
        ring
    _ ≤ (2 / s) ^ k * (k.factorial : ℝ) * Real.exp (-(s / 2 * x)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h4) hE
    _ = (k.factorial : ℝ) * (2 / s) ^ k * Real.exp (-(s / 2 * x)) := by ring

/-- `AH4` (`heatSum_le_pow`). THE HEAT SUM OF ORDER `k` IS AT MOST `k! (2/s)^k √2/√s`, at
every side `N ≥ 1` and every time `s > 0`. -/
theorem heatSum_le_pow (N k : ℕ) (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    heatSum N k s ≤ (k.factorial : ℝ) * (2 / s) ^ k * (Real.sqrt 2 / Real.sqrt s) := by
  have h0 := heatSum_zero_le N hN (s := s / 2) (by positivity)
  have hsum : ∑ n ∈ Finset.range N, xR N n ^ k * Real.exp (-(s * xR N n)) ≤
      ∑ n ∈ Finset.range N,
        (k.factorial : ℝ) * (2 / s) ^ k * Real.exp (-(s / 2 * xR N n)) :=
    Finset.sum_le_sum fun n _ ↦ pow_mul_exp_neg_le_factorial k hs (xR_nonneg N n)
  rw [← Finset.mul_sum] at hsum
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : Real.sqrt (s / 2) = Real.sqrt s / Real.sqrt 2 := Real.sqrt_div hs.le 2
  have h3 : 1 / Real.sqrt (s / 2) = Real.sqrt 2 / Real.sqrt s := by
    rw [h2, one_div_div]
  rw [h3] at h0
  unfold heatSum at h0 ⊢
  simp only [pow_zero, one_mul] at h0
  have h1 : 1 / (N : ℝ) * ∑ n ∈ Finset.range N, xR N n ^ k * Real.exp (-(s * xR N n)) ≤
      (k.factorial : ℝ) * (2 / s) ^ k *
        (1 / (N : ℝ) * ∑ n ∈ Finset.range N, Real.exp (-(s / 2 * xR N n))) := by
    have h := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    calc 1 / (N : ℝ) * ∑ n ∈ Finset.range N, xR N n ^ k * Real.exp (-(s * xR N n))
        ≤ 1 / (N : ℝ) * ((k.factorial : ℝ) * (2 / s) ^ k *
            ∑ n ∈ Finset.range N, Real.exp (-(s / 2 * xR N n))) := h
      _ = (k.factorial : ℝ) * (2 / s) ^ k *
            (1 / (N : ℝ) * ∑ n ∈ Finset.range N, Real.exp (-(s / 2 * xR N n))) := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left h0 (by positivity))


/-! ### The scaling of the heat sums under a doubling of the side -/

/-- The reflection `n ↦ N − 1 − n` fixes the squared lattice momentum. -/
theorem xR_reflect (N n : ℕ) (hn : n < N) : xR N (N - 1 - n) = xR N n := by
  rw [xR_eq_sh, xR_eq_sh, sh_reflect N n hn]

/-- The half-angle relation of the squared lattice momenta of the sides `N` and `2N`:
`x_N(n) = x_{2N}(n) (4 − x_{2N}(n))`. -/
theorem xR_double (N n : ℕ) : xR N n = xR (2 * N) n * (4 - xR (2 * N) n) := by
  have hu : Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * (N : ℝ)) =
      2 * (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ))) := by
    push_cast
    ring
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ)))
  rw [xR_eq_sh N n, xR_eq_sh (2 * N) n]
  unfold sh
  rw [hu, Real.sin_two_mul]
  generalize Real.sin (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ))) = S at h1 ⊢
  generalize Real.cos (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ))) = C at h1 ⊢
  have hc : C ^ 2 = 1 - S ^ 2 := by linarith
  calc 4 * (2 * S * C) ^ 2 = 16 * S ^ 2 * C ^ 2 := by ring
    _ = 4 * S ^ 2 * (4 - 4 * S ^ 2) := by
        rw [hc]
        ring

/-- On the lower half of the indices of the side `2N` the reflection `n ↦ N − 1 − n` sends the
squared lattice momentum `x` to `4 − x`. -/
theorem xR_two_mul_reflect (N n : ℕ) (hn : n < N) :
    xR (2 * N) (N - 1 - n) = 4 - xR (2 * N) n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) = 2 * (N : ℝ) - ((2 * n + 1 : ℕ) : ℝ) := by
    have h1 : 2 * (N - 1 - n) + 1 + (2 * n + 1) = 2 * N := by omega
    have h2 : ((2 * (N - 1 - n) + 1 + (2 * n + 1) : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
      rw [h1]
    push_cast at h2 ⊢
    linarith
  have h : Real.pi * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ)) =
      Real.pi / 2 - Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ)) := by
    rw [hc]
    push_cast
    field_simp
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ)))
  rw [xR_eq_sh, xR_eq_sh]
  unfold sh
  rw [h, Real.sin_pi_div_two_sub]
  linarith

/-- A sum over the indices of the side `2N` of a function fixed by the reflection is twice the
sum over the lower half. -/
theorem sum_range_two_mul_reflect (N : ℕ) (g : ℕ → ℝ)
    (hg : ∀ n < 2 * N, g (2 * N - 1 - n) = g n) :
    ∑ n ∈ Finset.range (2 * N), g n = 2 * ∑ n ∈ Finset.range N, g n := by
  have h1 : ∑ n ∈ Finset.range N, g (N + n) = ∑ n ∈ Finset.range N, g (N - 1 - n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    rw [← hg (N + n) (by omega)]
    congr 1
    omega
  have h2 : ∑ n ∈ Finset.range N, g (N - 1 - n) = ∑ n ∈ Finset.range N, g n :=
    Finset.sum_range_reflect g N
  have h3 : ∑ n ∈ Finset.range (N + N), g n =
      ∑ n ∈ Finset.range N, g n + ∑ n ∈ Finset.range N, g (N + n) :=
    Finset.sum_range_add g N N
  have e : 2 * N = N + N := by ring
  rw [e, h3, h1, h2]
  ring

/-- The heat sum of the side `2N` as a mean over the lower half of its indices. -/
theorem heatSum_two_mul (N j : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    heatSum (2 * N) j t =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        xR (2 * N) n ^ j * Real.exp (-(t * xR (2 * N) n)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := sum_range_two_mul_reflect N
    (fun n ↦ xR (2 * N) n ^ j * Real.exp (-(t * xR (2 * N) n)))
    (fun n hn ↦ by simp only [xR_reflect (2 * N) n hn])
  unfold heatSum
  rw [hs]
  push_cast
  field_simp

/-- A sum over the lower half of the indices of the side `2N`, symmetrised under `x ↦ 4 − x`. -/
theorem sum_two_mul_symm (N : ℕ) (f : ℝ → ℝ) :
    2 * ∑ n ∈ Finset.range N, f (xR (2 * N) n) =
      ∑ n ∈ Finset.range N, (f (xR (2 * N) n) + f (4 - xR (2 * N) n)) := by
  have h1 : ∑ n ∈ Finset.range N, f (4 - xR (2 * N) n) =
      ∑ n ∈ Finset.range N, f (xR (2 * N) (N - 1 - n)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [xR_two_mul_reflect N n (Finset.mem_range.mp hn)]
  have h2 : ∑ n ∈ Finset.range N, f (xR (2 * N) (N - 1 - n)) =
      ∑ n ∈ Finset.range N, f (xR (2 * N) n) :=
    Finset.sum_range_reflect (fun n ↦ f (xR (2 * N) n)) N
  rw [Finset.sum_add_distrib, h1, h2]
  ring

/-- The scaling at one momentum, order zero, on the lower half `w ≤ 2`. -/
theorem scaling_zero_low {t w : ℝ} (ht : 0 ≤ t) (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    |Real.exp (-(t * (w * (4 - w)))) -
        (Real.exp (-(4 * t * w)) + Real.exp (-(4 * t * (4 - w))))| ≤
      t * (w ^ 2 * Real.exp (-(2 * t * w))) + Real.exp (-(8 * t)) := by
  have hA : Real.exp (-(t * (w * (4 - w)))) =
      Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hu : 0 ≤ t * w ^ 2 := by positivity
  have h1 : 1 ≤ Real.exp (t * w ^ 2) := Real.one_le_exp hu
  have h2 := Aperanton.ConditionalMeanLocalSlopeOnBox4D.exp_sub_one_le_mul_exp (t * w ^ 2)
  have hB1 := Real.exp_pos (-(4 * t * w))
  have hB2 : Real.exp (-(4 * t * (4 - w))) ≤ Real.exp (-(8 * t)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hw2)])
  have hB2' := Real.exp_pos (-(4 * t * (4 - w)))
  have h3 : Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2) ≤ Real.exp (-(2 * t * w)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (mul_nonneg ht hw0) (sub_nonneg.mpr hw2)])
  have h4 : Real.exp (-(4 * t * w)) * (Real.exp (t * w ^ 2) - 1) ≤
      Real.exp (-(4 * t * w)) * (t * w ^ 2 * Real.exp (t * w ^ 2)) :=
    mul_le_mul_of_nonneg_left h2 hB1.le
  have h5 : t * w ^ 2 * (Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2)) ≤
      t * w ^ 2 * Real.exp (-(2 * t * w)) := mul_le_mul_of_nonneg_left h3 hu
  have h6 := Real.exp_pos (-(8 * t))
  have h7 : 0 ≤ Real.exp (-(4 * t * w)) * (Real.exp (t * w ^ 2) - 1) :=
    mul_nonneg hB1.le (sub_nonneg.mpr h1)
  have h8 : 0 ≤ t * (w ^ 2 * Real.exp (-(2 * t * w))) := by positivity
  rw [hA, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The scaling at one momentum, order zero, at every `0 ≤ y ≤ 4`. -/
theorem scaling_zero {t y : ℝ} (ht : 0 ≤ t) (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    |Real.exp (-(t * (y * (4 - y)))) -
        (Real.exp (-(4 * t * y)) + Real.exp (-(4 * t * (4 - y))))| ≤
      t * (y ^ 2 * Real.exp (-(2 * t * y)) + (4 - y) ^ 2 * Real.exp (-(2 * t * (4 - y)))) +
        Real.exp (-(8 * t)) := by
  have p1 : 0 ≤ t * (y ^ 2 * Real.exp (-(2 * t * y))) := by positivity
  have p2 : 0 ≤ t * ((4 - y) ^ 2 * Real.exp (-(2 * t * (4 - y)))) := by positivity
  by_cases h : y ≤ 2
  · have h1 := scaling_zero_low ht hy0 h
    linarith
  · have h1 := scaling_zero_low (w := 4 - y) ht (by linarith) (by linarith)
    have e1 : (4 - y) * (4 - (4 - y)) = y * (4 - y) := by ring
    have e2 : 4 - (4 - y) = y := by ring
    rw [e1, e2] at h1
    have e3 : Real.exp (-(4 * t * (4 - y))) + Real.exp (-(4 * t * y)) =
        Real.exp (-(4 * t * y)) + Real.exp (-(4 * t * (4 - y))) := by ring
    rw [e3] at h1
    linarith

/-- `AH5` (`abs_heatSum_zero_sub_le`). THE SCALING OF THE HEAT SUM OF ORDER ZERO: at every
side `N ≥ 1` and time `t ≥ 0`,
`|h₀(N, t) − 2 h₀(2N, 4t)| ≤ 2t h₂(2N, 2t) + e^{−8t}`. -/
theorem abs_heatSum_zero_sub_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    |heatSum N 0 t - 2 * heatSum (2 * N) 0 (4 * t)| ≤
      2 * t * heatSum (2 * N) 2 (2 * t) + Real.exp (-(8 * t)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy0 : ∀ n : ℕ, 0 ≤ xR (2 * N) n := fun n ↦ xR_nonneg (2 * N) n
  have hy4 : ∀ n : ℕ, xR (2 * N) n ≤ 4 := fun n ↦ xR_le_four (2 * N) n
  have e0 : heatSum N 0 t =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        Real.exp (-(t * (xR (2 * N) n * (4 - xR (2 * N) n)))) := by
    unfold heatSum
    simp only [pow_zero, one_mul, ← xR_double]
  have e1 : 2 * heatSum (2 * N) 0 (4 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (Real.exp (-(4 * t * xR (2 * N) n)) + Real.exp (-(4 * t * (4 - xR (2 * N) n)))) := by
    rw [heatSum_two_mul N 0 hN, ← sum_two_mul_symm N (fun y ↦ Real.exp (-(4 * t * y)))]
    simp only [pow_zero, one_mul]
    ring
  have e2 : 2 * heatSum (2 * N) 2 (2 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (xR (2 * N) n ^ 2 * Real.exp (-(2 * t * xR (2 * N) n)) +
          (4 - xR (2 * N) n) ^ 2 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) := by
    rw [heatSum_two_mul N 2 hN,
      ← sum_two_mul_symm N (fun y ↦ y ^ 2 * Real.exp (-(2 * t * y)))]
    ring
  have hsum : |∑ n ∈ Finset.range N,
      (Real.exp (-(t * (xR (2 * N) n * (4 - xR (2 * N) n)))) -
        (Real.exp (-(4 * t * xR (2 * N) n)) + Real.exp (-(4 * t * (4 - xR (2 * N) n)))))| ≤
      ∑ n ∈ Finset.range N,
        (t * (xR (2 * N) n ^ 2 * Real.exp (-(2 * t * xR (2 * N) n)) +
            (4 - xR (2 * N) n) ^ 2 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) +
          Real.exp (-(8 * t))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ ↦ scaling_zero ht (hy0 n) (hy4 n))
  have hd : heatSum N 0 t - 2 * heatSum (2 * N) 0 (4 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (Real.exp (-(t * (xR (2 * N) n * (4 - xR (2 * N) n)))) -
          (Real.exp (-(4 * t * xR (2 * N) n)) +
            Real.exp (-(4 * t * (4 - xR (2 * N) n))))) := by
    rw [e0, e1, Finset.sum_sub_distrib]
    ring
  have hr : 2 * t * heatSum (2 * N) 2 (2 * t) + Real.exp (-(8 * t)) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (t * (xR (2 * N) n ^ 2 * Real.exp (-(2 * t * xR (2 * N) n)) +
            (4 - xR (2 * N) n) ^ 2 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) +
          Real.exp (-(8 * t))) := by
    have e3 : 2 * t * heatSum (2 * N) 2 (2 * t) = t * (2 * heatSum (2 * N) 2 (2 * t)) := by
      ring
    have hNN : (1 : ℝ) / N * (N : ℝ) = 1 := by
      field_simp
    rw [e3, e2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    linear_combination (-(Real.exp (-(8 * t)))) * hNN
  rw [hd, hr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `AH5` (`abs_heatSum_zero_sub_le_explicit`). With the uniform bound of the heat sum of
order two: `|h₀(N, t) − 2 h₀(2N, 4t)| ≤ 4/(t √t) + e^{−8t}` at every side `N ≥ 1` and time
`t > 0`. -/
theorem abs_heatSum_zero_sub_le_explicit (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |heatSum N 0 t - 2 * heatSum (2 * N) 0 (4 * t)| ≤
      4 / (t * Real.sqrt t) + Real.exp (-(8 * t)) := by
  have h1 := abs_heatSum_zero_sub_le N hN ht.le
  have h2 := heatSum_le_pow (2 * N) 2 (by omega) (s := 2 * t) (by positivity)
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h3 : Real.sqrt (2 * t) = Real.sqrt 2 * Real.sqrt t := Real.sqrt_mul (by norm_num) t
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have e : ((2 : ℕ).factorial : ℝ) * (2 / (2 * t)) ^ 2 * (Real.sqrt 2 / Real.sqrt (2 * t)) =
      2 / (t ^ 2 * Real.sqrt t) := by
    rw [h3]
    simp only [Nat.factorial]
    push_cast
    field_simp
  rw [e] at h2
  have h4 : 2 * t * heatSum (2 * N) 2 (2 * t) ≤ 2 * t * (2 / (t ^ 2 * Real.sqrt t)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : 2 * t * (2 / (t ^ 2 * Real.sqrt t)) = 4 / (t * Real.sqrt t) := by
    field_simp
    ring
  rw [e2] at h4
  linarith


/-- The scaling at one momentum, order one, on the lower half `w ≤ 2`. -/
theorem scaling_one_low {t w : ℝ} (ht : 0 ≤ t) (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    |w * (4 - w) * Real.exp (-(t * (w * (4 - w)))) -
        (4 * w * Real.exp (-(4 * t * w)) + 4 * (4 - w) * Real.exp (-(4 * t * (4 - w))))| ≤
      4 * t * (w ^ 3 * Real.exp (-(2 * t * w))) + w ^ 2 * Real.exp (-(2 * t * w)) +
        16 * Real.exp (-(8 * t)) := by
  have hA : Real.exp (-(t * (w * (4 - w)))) =
      Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hu : 0 ≤ t * w ^ 2 := by positivity
  have h1 : 1 ≤ Real.exp (t * w ^ 2) := Real.one_le_exp hu
  have h2 := Aperanton.ConditionalMeanLocalSlopeOnBox4D.exp_sub_one_le_mul_exp (t * w ^ 2)
  have hB1 := Real.exp_pos (-(4 * t * w))
  have hB2 : Real.exp (-(4 * t * (4 - w))) ≤ Real.exp (-(8 * t)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hw2)])
  have hB2' := Real.exp_pos (-(4 * t * (4 - w)))
  have h3 : Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2) ≤ Real.exp (-(2 * t * w)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (mul_nonneg ht hw0) (sub_nonneg.mpr hw2)])
  have hBE := mul_pos hB1 (Real.exp_pos (t * w ^ 2))
  have h8 := Real.exp_pos (-(8 * t))
  have hE2 := Real.exp_pos (-(2 * t * w))
  -- the upper side
  have u1 : 4 * w * (Real.exp (-(4 * t * w)) * (Real.exp (t * w ^ 2) - 1)) ≤
      4 * w * (Real.exp (-(4 * t * w)) * (t * w ^ 2 * Real.exp (t * w ^ 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB1.le) (by positivity)
  have u2 : 4 * w * (t * w ^ 2) * (Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2)) ≤
      4 * w * (t * w ^ 2) * Real.exp (-(2 * t * w)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have u3 : 0 ≤ w ^ 2 * (Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2)) := by positivity
  have u4 : 0 ≤ 4 * (4 - w) * Real.exp (-(4 * t * (4 - w))) := by
    have : 0 ≤ 4 - w := by linarith
    positivity
  -- the lower side
  have l1 : 0 ≤ 4 * w * (Real.exp (-(4 * t * w)) * (Real.exp (t * w ^ 2) - 1)) :=
    mul_nonneg (by positivity) (mul_nonneg hB1.le (sub_nonneg.mpr h1))
  have l2 : w ^ 2 * (Real.exp (-(4 * t * w)) * Real.exp (t * w ^ 2)) ≤
      w ^ 2 * Real.exp (-(2 * t * w)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have l3 : 4 * (4 - w) * Real.exp (-(4 * t * (4 - w))) ≤ 16 * Real.exp (-(8 * t)) := by
    have hw4 : 0 ≤ 4 - w := by linarith
    have a1 : 4 * (4 - w) * Real.exp (-(4 * t * (4 - w))) ≤
        4 * (4 - w) * Real.exp (-(8 * t)) := mul_le_mul_of_nonneg_left hB2 (by positivity)
    have a2 : 4 * (4 - w) * Real.exp (-(8 * t)) ≤ 16 * Real.exp (-(8 * t)) :=
      mul_le_mul_of_nonneg_right (by linarith) h8.le
    linarith
  have p1 : 0 ≤ 4 * t * (w ^ 3 * Real.exp (-(2 * t * w))) := by positivity
  have p2 : 0 ≤ w ^ 2 * Real.exp (-(2 * t * w)) := by positivity
  rw [hA, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The scaling at one momentum, order one, at every `0 ≤ y ≤ 4`. -/
theorem scaling_one {t y : ℝ} (ht : 0 ≤ t) (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    |y * (4 - y) * Real.exp (-(t * (y * (4 - y)))) -
        (4 * y * Real.exp (-(4 * t * y)) + 4 * (4 - y) * Real.exp (-(4 * t * (4 - y))))| ≤
      4 * t * (y ^ 3 * Real.exp (-(2 * t * y)) + (4 - y) ^ 3 * Real.exp (-(2 * t * (4 - y)))) +
        (y ^ 2 * Real.exp (-(2 * t * y)) + (4 - y) ^ 2 * Real.exp (-(2 * t * (4 - y)))) +
        16 * Real.exp (-(8 * t)) := by
  have hy4' : 0 ≤ 4 - y := by linarith
  have p1 : 0 ≤ 4 * t * (y ^ 3 * Real.exp (-(2 * t * y))) := by positivity
  have p2 : 0 ≤ 4 * t * ((4 - y) ^ 3 * Real.exp (-(2 * t * (4 - y)))) := by positivity
  have p3 : 0 ≤ y ^ 2 * Real.exp (-(2 * t * y)) := by positivity
  have p4 : 0 ≤ (4 - y) ^ 2 * Real.exp (-(2 * t * (4 - y))) := by positivity
  by_cases h : y ≤ 2
  · have h1 := scaling_one_low ht hy0 h
    linarith
  · have h1 := scaling_one_low (w := 4 - y) ht (by linarith) (by linarith)
    have e1 : (4 - y) * (4 - (4 - y)) = y * (4 - y) := by ring
    have e2 : 4 - (4 - y) = y := by ring
    rw [e1, e2] at h1
    have e3 : 4 * (4 - y) * Real.exp (-(4 * t * (4 - y))) + 4 * y * Real.exp (-(4 * t * y)) =
        4 * y * Real.exp (-(4 * t * y)) + 4 * (4 - y) * Real.exp (-(4 * t * (4 - y))) := by
      ring
    rw [e3] at h1
    linarith

/-- `AH6` (`abs_heatSum_one_sub_le`). THE SCALING OF THE HEAT SUM OF ORDER ONE: at every side
`N ≥ 1` and time `t ≥ 0`,
`|h₁(N, t) − 8 h₁(2N, 4t)| ≤ 8t h₃(2N, 2t) + 2 h₂(2N, 2t) + 16 e^{−8t}`. -/
theorem abs_heatSum_one_sub_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    |heatSum N 1 t - 8 * heatSum (2 * N) 1 (4 * t)| ≤
      8 * t * heatSum (2 * N) 3 (2 * t) + 2 * heatSum (2 * N) 2 (2 * t) +
        16 * Real.exp (-(8 * t)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hy0 : ∀ n : ℕ, 0 ≤ xR (2 * N) n := fun n ↦ xR_nonneg (2 * N) n
  have hy4 : ∀ n : ℕ, xR (2 * N) n ≤ 4 := fun n ↦ xR_le_four (2 * N) n
  have e0 : heatSum N 1 t =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        xR (2 * N) n * (4 - xR (2 * N) n) *
          Real.exp (-(t * (xR (2 * N) n * (4 - xR (2 * N) n)))) := by
    unfold heatSum
    simp only [pow_one, ← xR_double]
  have e1 : 8 * heatSum (2 * N) 1 (4 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (4 * xR (2 * N) n * Real.exp (-(4 * t * xR (2 * N) n)) +
          4 * (4 - xR (2 * N) n) * Real.exp (-(4 * t * (4 - xR (2 * N) n)))) := by
    rw [heatSum_two_mul N 1 hN,
      ← sum_two_mul_symm N (fun y ↦ 4 * y * Real.exp (-(4 * t * y))), Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have e2 : 2 * heatSum (2 * N) 2 (2 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (xR (2 * N) n ^ 2 * Real.exp (-(2 * t * xR (2 * N) n)) +
          (4 - xR (2 * N) n) ^ 2 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) := by
    rw [heatSum_two_mul N 2 hN,
      ← sum_two_mul_symm N (fun y ↦ y ^ 2 * Real.exp (-(2 * t * y)))]
    ring
  have e3 : 2 * heatSum (2 * N) 3 (2 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (xR (2 * N) n ^ 3 * Real.exp (-(2 * t * xR (2 * N) n)) +
          (4 - xR (2 * N) n) ^ 3 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) := by
    rw [heatSum_two_mul N 3 hN,
      ← sum_two_mul_symm N (fun y ↦ y ^ 3 * Real.exp (-(2 * t * y)))]
    ring
  have hsum : |∑ n ∈ Finset.range N,
      (xR (2 * N) n * (4 - xR (2 * N) n) *
          Real.exp (-(t * (xR (2 * N) n * (4 - xR (2 * N) n)))) -
        (4 * xR (2 * N) n * Real.exp (-(4 * t * xR (2 * N) n)) +
          4 * (4 - xR (2 * N) n) * Real.exp (-(4 * t * (4 - xR (2 * N) n)))))| ≤
      ∑ n ∈ Finset.range N,
        (4 * t * (xR (2 * N) n ^ 3 * Real.exp (-(2 * t * xR (2 * N) n)) +
            (4 - xR (2 * N) n) ^ 3 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) +
          (xR (2 * N) n ^ 2 * Real.exp (-(2 * t * xR (2 * N) n)) +
            (4 - xR (2 * N) n) ^ 2 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) +
          16 * Real.exp (-(8 * t))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ ↦ scaling_one ht (hy0 n) (hy4 n))
  have hd : heatSum N 1 t - 8 * heatSum (2 * N) 1 (4 * t) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (xR (2 * N) n * (4 - xR (2 * N) n) *
            Real.exp (-(t * (xR (2 * N) n * (4 - xR (2 * N) n)))) -
          (4 * xR (2 * N) n * Real.exp (-(4 * t * xR (2 * N) n)) +
            4 * (4 - xR (2 * N) n) * Real.exp (-(4 * t * (4 - xR (2 * N) n))))) := by
    rw [e0, e1, Finset.sum_sub_distrib]
    ring
  have hr : 8 * t * heatSum (2 * N) 3 (2 * t) + 2 * heatSum (2 * N) 2 (2 * t) +
        16 * Real.exp (-(8 * t)) =
      1 / (N : ℝ) * ∑ n ∈ Finset.range N,
        (4 * t * (xR (2 * N) n ^ 3 * Real.exp (-(2 * t * xR (2 * N) n)) +
            (4 - xR (2 * N) n) ^ 3 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) +
          (xR (2 * N) n ^ 2 * Real.exp (-(2 * t * xR (2 * N) n)) +
            (4 - xR (2 * N) n) ^ 2 * Real.exp (-(2 * t * (4 - xR (2 * N) n)))) +
          16 * Real.exp (-(8 * t))) := by
    have e4 : 8 * t * heatSum (2 * N) 3 (2 * t) = 4 * t * (2 * heatSum (2 * N) 3 (2 * t)) := by
      ring
    have hNN : (1 : ℝ) / N * (N : ℝ) = 1 := by
      field_simp
    rw [e4, e3, e2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    linear_combination (-(16 * Real.exp (-(8 * t)))) * hNN
  rw [hd, hr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- `AH6` (`abs_heatSum_one_sub_le_explicit`). With the uniform bounds of the heat sums of
orders two and three: `|h₁(N, t) − 8 h₁(2N, 4t)| ≤ 52/(t² √t) + 16 e^{−8t}` at every side
`N ≥ 1` and time `t > 0`. -/
theorem abs_heatSum_one_sub_le_explicit (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |heatSum N 1 t - 8 * heatSum (2 * N) 1 (4 * t)| ≤
      52 / (t ^ 2 * Real.sqrt t) + 16 * Real.exp (-(8 * t)) := by
  have h1 := abs_heatSum_one_sub_le N hN ht.le
  have h2 := heatSum_le_pow (2 * N) 2 (by omega) (s := 2 * t) (by positivity)
  have h3 := heatSum_le_pow (2 * N) 3 (by omega) (s := 2 * t) (by positivity)
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsm : Real.sqrt (2 * t) = Real.sqrt 2 * Real.sqrt t := Real.sqrt_mul (by norm_num) t
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have e2 : ((2 : ℕ).factorial : ℝ) * (2 / (2 * t)) ^ 2 * (Real.sqrt 2 / Real.sqrt (2 * t)) =
      2 / (t ^ 2 * Real.sqrt t) := by
    rw [hsm]
    simp only [Nat.factorial]
    push_cast
    field_simp
  have e3 : ((3 : ℕ).factorial : ℝ) * (2 / (2 * t)) ^ 3 * (Real.sqrt 2 / Real.sqrt (2 * t)) =
      6 / (t ^ 3 * Real.sqrt t) := by
    rw [hsm]
    simp only [Nat.factorial]
    push_cast
    field_simp
  rw [e2] at h2
  rw [e3] at h3
  have h4 : 8 * t * heatSum (2 * N) 3 (2 * t) ≤ 8 * t * (6 / (t ^ 3 * Real.sqrt t)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e4 : 8 * t * (6 / (t ^ 3 * Real.sqrt t)) = 48 / (t ^ 2 * Real.sqrt t) := by
    field_simp
    ring
  have e5 : 2 * (2 / (t ^ 2 * Real.sqrt t)) = 4 / (t ^ 2 * Real.sqrt t) := by ring
  have e6 : 48 / (t ^ 2 * Real.sqrt t) + 4 / (t ^ 2 * Real.sqrt t) =
      52 / (t ^ 2 * Real.sqrt t) := by ring
  rw [e4] at h4
  linarith


/-! ### The midpoint rule and the continuum means of the heat sums -/

/-- The midpoint rule for an antitone function on `[0, N]`: the sum of its values at the
midpoints of the unit cells differs from its integral by at most its total fall. -/
theorem abs_midpoint_sum_sub_integral_le (N : ℕ) (G : ℝ → ℝ)
    (hG : AntitoneOn G (Set.Icc (0 : ℝ) N)) :
    |∑ n ∈ Finset.range N, G (n + 1 / 2) - ∫ v in (0 : ℝ)..N, G v| ≤ G 0 - G N := by
  have hG' : AntitoneOn G (Set.Icc (0 : ℝ) (0 + (N : ℕ))) := by
    rw [zero_add]
    exact hG
  have h1 := AntitoneOn.integral_le_sum hG'
  have h2 := AntitoneOn.sum_le_integral hG'
  simp only [zero_add] at h1 h2
  have hmid_le : ∑ n ∈ Finset.range N, G (n + 1 / 2) ≤ ∑ n ∈ Finset.range N, G n := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn'
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact hG ⟨hn0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hmid_ge : ∑ n ∈ Finset.range N, G ((n + 1 : ℕ) : ℝ)
      ≤ ∑ n ∈ Finset.range N, G (n + 1 / 2) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn'
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hc]
    exact hG ⟨by linarith, by linarith⟩ ⟨by linarith, hnN⟩ (by linarith)
  have htel : ∑ n ∈ Finset.range N, (G (n : ℝ) - G ((n + 1 : ℕ) : ℝ))
      = G ((0 : ℕ) : ℝ) - G (N : ℝ) :=
    Finset.sum_range_sub' (fun n : ℕ ↦ G (n : ℝ)) N
  rw [Finset.sum_sub_distrib, Nat.cast_zero] at htel
  rw [abs_le]
  constructor <;> linarith

/-- The continuum mean of a function of the squared lattice momentum:
`(2/π) ∫₀^{π/2} f(4 sin² u) du`. -/
noncomputable def contMean (f : ℝ → ℝ) : ℝ :=
  2 / Real.pi * ∫ u in (0 : ℝ)..(Real.pi / 2), f (4 * Real.sin u ^ 2)

/-- The mean of a function of the squared lattice momentum over the lower half of the
antiperiodic momenta of the side `2N`. -/
noncomputable def gridMean (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  1 / (N : ℝ) * ∑ n ∈ Finset.range N, f (xR (2 * N) n)

theorem gridMean_congr (N : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x = g x) :
    gridMean N f = gridMean N g := by
  have : f = g := funext h
  rw [this]

theorem contMean_congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) : contMean f = contMean g := by
  have : f = g := funext h
  rw [this]

theorem gridMean_sub_const_mul (N : ℕ) (f g : ℝ → ℝ) (c : ℝ) :
    gridMean N (fun x ↦ f x - c * g x) = gridMean N f - c * gridMean N g := by
  unfold gridMean
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem contMean_sub_const_mul (f g : ℝ → ℝ) (c : ℝ) (hf : Continuous f) (hg : Continuous g) :
    contMean (fun x ↦ f x - c * g x) = contMean f - c * contMean g := by
  have hf' : IntervalIntegrable (fun u : ℝ ↦ f (4 * Real.sin u ^ 2)) volume 0 (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hg' : IntervalIntegrable (fun u : ℝ ↦ c * g (4 * Real.sin u ^ 2)) volume 0
      (Real.pi / 2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold contMean
  rw [intervalIntegral.integral_sub hf' hg', intervalIntegral.integral_const_mul]
  ring

theorem four_sin_sq_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ Real.pi / 2) :
    4 * Real.sin u ^ 2 ≤ 4 * Real.sin v ^ 2 := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
  have h1 : Real.sin u ≤ Real.sin v :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hv huv
  have h2 := pow_le_pow_left₀ h0 h1 2
  linarith

/-- `AH7` (`abs_gridMean_sub_contMean_le`). THE MIDPOINT RULE FOR THE MEANS: for `f` antitone
on `[0, 4]` the mean of `f` over the lower half of the antiperiodic momenta of the side `2N`
differs from its continuum mean by at most `(f 0 − f 4)/N`. -/
theorem abs_gridMean_sub_contMean_le (N : ℕ) (hN : 1 ≤ N) (f : ℝ → ℝ)
    (hf : AntitoneOn f (Set.Icc (0 : ℝ) 4)) :
    |gridMean N f - contMean f| ≤ (f 0 - f 4) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.pi / (2 * N) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hcN : c * N = Real.pi / 2 := by
    rw [hc]
    field_simp
  have hs0 : ∀ z : ℝ, 0 ≤ 4 * Real.sin z ^ 2 := fun z ↦ by positivity
  have hs4 : ∀ z : ℝ, 4 * Real.sin z ^ 2 ≤ 4 := fun z ↦ by
    have := Real.sin_sq_le_one z
    linarith
  have hG : AntitoneOn (fun v : ℝ ↦ f (4 * Real.sin (c * v) ^ 2)) (Set.Icc (0 : ℝ) N) := by
    intro v hv w hw hvw
    have h1 : 0 ≤ c * v := mul_nonneg hcpos.le hv.1
    have h2 : c * v ≤ c * w := mul_le_mul_of_nonneg_left hvw hcpos.le
    have h3 : c * w ≤ Real.pi / 2 := by
      rw [← hcN]
      exact mul_le_mul_of_nonneg_left hw.2 hcpos.le
    exact hf ⟨hs0 _, hs4 _⟩ ⟨hs0 _, hs4 _⟩ (four_sin_sq_mono h1 h2 h3)
  have hmp := abs_midpoint_sum_sub_integral_le N (fun v : ℝ ↦ f (4 * Real.sin (c * v) ^ 2)) hG
  have hG0 : f (4 * Real.sin (c * 0) ^ 2) = f 0 := by
    rw [mul_zero, Real.sin_zero]
    norm_num
  have hGN : f (4 * Real.sin (c * N) ^ 2) = f 4 := by
    rw [hcN, Real.sin_pi_div_two]
    norm_num
  have hsum : ∑ n ∈ Finset.range N, f (4 * Real.sin (c * ((n : ℝ) + 1 / 2)) ^ 2)
      = ∑ n ∈ Finset.range N, f (xR (2 * N) n) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have harg : c * ((n : ℝ) + 1 / 2)
        = Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (2 * ((2 * N : ℕ) : ℝ)) := by
      rw [hc]
      push_cast
      field_simp
    rw [xR_eq_sh]
    unfold sh
    rw [harg]
  have hint : ∫ v in (0 : ℝ)..N, f (4 * Real.sin (c * v) ^ 2)
      = c⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 2), f (4 * Real.sin u ^ 2) := by
    have h : ∫ v in (0 : ℝ)..N, f (4 * Real.sin (c * v) ^ 2)
        = c⁻¹ • ∫ u in c * 0..c * N, f (4 * Real.sin u ^ 2) :=
      intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ f (4 * Real.sin u ^ 2)) hcpos.ne'
    rw [mul_zero, hcN] at h
    rw [h, smul_eq_mul]
  have hmp' : |∑ n ∈ Finset.range N, f (xR (2 * N) n)
      - c⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 2), f (4 * Real.sin u ^ 2)| ≤ f 0 - f 4 := by
    rw [← hsum, ← hint, ← hG0, ← hGN]
    exact hmp
  have hcinv : 1 / (N : ℝ) * c⁻¹ = 2 / Real.pi := by
    rw [hc]
    field_simp
  have hd : gridMean N f - contMean f
      = 1 / (N : ℝ) * (∑ n ∈ Finset.range N, f (xR (2 * N) n)
          - c⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 2), f (4 * Real.sin u ^ 2)) := by
    unfold gridMean contMean
    rw [mul_sub, ← mul_assoc, hcinv]
  rw [hd, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  calc 1 / (N : ℝ) * |∑ n ∈ Finset.range N, f (xR (2 * N) n)
          - c⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 2), f (4 * Real.sin u ^ 2)|
      ≤ 1 / (N : ℝ) * (f 0 - f 4) := mul_le_mul_of_nonneg_left hmp' (by positivity)
    _ = (f 0 - f 4) / N := by ring

/-! ### Three antitone families -/

theorem antitoneOn_exp_neg_mul {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-(t * x))) (Set.Ici 0) := by
  intro x _ y _ hxy
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy ht))

theorem antitoneOn_add_inv_mul_exp {t : ℝ} (ht : 0 < t) :
    AntitoneOn (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  have hd : 0 ≤ t * (y - x) := mul_nonneg ht.le (by linarith)
  have h1 := Real.add_one_le_exp (t * (y - x))
  have hkey : (x + 1 / t) * (t * (y - x) + 1) = y + 1 / t + x * (t * (y - x)) := by
    field_simp
    ring
  have h2 : y + 1 / t ≤ (x + 1 / t) * (t * (y - x) + 1) := by
    rw [hkey]
    have := mul_nonneg hx0 hd
    linarith
  have h3 : (x + 1 / t) * (t * (y - x) + 1) ≤ (x + 1 / t) * Real.exp (t * (y - x)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : Real.exp (t * (y - x)) * Real.exp (-(t * y)) = Real.exp (-(t * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (y + 1 / t) * Real.exp (-(t * y)) ≤ (x + 1 / t) * Real.exp (-(t * x))
  calc (y + 1 / t) * Real.exp (-(t * y))
      ≤ ((x + 1 / t) * Real.exp (t * (y - x))) * Real.exp (-(t * y)) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
    _ = (x + 1 / t) * Real.exp (-(t * x)) := by rw [mul_assoc, h4]

theorem antitoneOn_quad_mul_exp {t : ℝ} (ht : 0 < t) :
    AntitoneOn (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)))
      (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx0 : (0 : ℝ) ≤ x := hx
  have hd : 0 ≤ t * (y - x) := mul_nonneg ht.le (by linarith)
  have h1 := Real.quadratic_le_exp_of_nonneg hd
  have hkey : (x ^ 2 + 2 * x / t + 2 / t ^ 2) * (1 + t * (y - x) + (t * (y - x)) ^ 2 / 2)
      - (y ^ 2 + 2 * y / t + 2 / t ^ 2)
      = t * (y - x) * x ^ 2 + (t * (y - x)) ^ 2 * (x ^ 2 + 2 * x / t) / 2 := by
    field_simp
    ring
  have hp1 : 0 ≤ t * (y - x) * x ^ 2 := mul_nonneg hd (sq_nonneg x)
  have hp2 : 0 ≤ (t * (y - x)) ^ 2 * (x ^ 2 + 2 * x / t) / 2 := by
    have : 0 ≤ x ^ 2 + 2 * x / t := by positivity
    positivity
  have h2 : y ^ 2 + 2 * y / t + 2 / t ^ 2
      ≤ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * (1 + t * (y - x) + (t * (y - x)) ^ 2 / 2) := by
    linarith
  have h3 : (x ^ 2 + 2 * x / t + 2 / t ^ 2) * (1 + t * (y - x) + (t * (y - x)) ^ 2 / 2)
      ≤ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (t * (y - x)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : Real.exp (t * (y - x)) * Real.exp (-(t * y)) = Real.exp (-(t * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (y ^ 2 + 2 * y / t + 2 / t ^ 2) * Real.exp (-(t * y))
    ≤ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x))
  calc (y ^ 2 + 2 * y / t + 2 / t ^ 2) * Real.exp (-(t * y))
      ≤ ((x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (t * (y - x))) * Real.exp (-(t * y)) :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le
    _ = (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)) := by rw [mul_assoc, h4]

theorem abs_gridMean_sub_contMean_exp (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    |gridMean N (fun x : ℝ ↦ Real.exp (-(t * x)))
        - contMean (fun x : ℝ ↦ Real.exp (-(t * x)))|
      ≤ (1 - Real.exp (-(t * 4))) / N := by
  have h := abs_gridMean_sub_contMean_le N hN (fun x : ℝ ↦ Real.exp (-(t * x)))
    ((antitoneOn_exp_neg_mul ht).mono Set.Icc_subset_Ici_self)
  refine h.trans (le_of_eq ?_)
  simp only [mul_zero, neg_zero, Real.exp_zero]

theorem abs_gridMean_sub_contMean_add_inv (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |gridMean N (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
        - contMean (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))|
      ≤ (1 / t - (4 + 1 / t) * Real.exp (-(t * 4))) / N := by
  have h := abs_gridMean_sub_contMean_le N hN
    (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
    ((antitoneOn_add_inv_mul_exp ht).mono Set.Icc_subset_Ici_self)
  refine h.trans (le_of_eq ?_)
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

theorem abs_gridMean_sub_contMean_quad (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |gridMean N (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)))
        - contMean (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)))|
      ≤ (2 / t ^ 2 - (16 + 8 / t + 2 / t ^ 2) * Real.exp (-(t * 4))) / N := by
  have h := abs_gridMean_sub_contMean_le N hN
    (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)))
    ((antitoneOn_quad_mul_exp ht).mono Set.Icc_subset_Ici_self)
  refine h.trans (le_of_eq ?_)
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-! ### The heat sums against their continuum means -/

/-- The continuum heat mean of order `j`: `(2/π) ∫₀^{π/2} (4 sin² u)^j e^{−4t sin² u} du`. -/
noncomputable def heatMean (j : ℕ) (t : ℝ) : ℝ :=
  contMean (fun x ↦ x ^ j * Real.exp (-(t * x)))

theorem heatMean_nonneg (j : ℕ) (t : ℝ) : 0 ≤ heatMean j t := by
  unfold heatMean contMean
  have hpi := Real.pi_pos
  have h : 0 ≤ ∫ u in (0 : ℝ)..(Real.pi / 2),
      (4 * Real.sin u ^ 2) ^ j * Real.exp (-(t * (4 * Real.sin u ^ 2))) :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ by positivity
  positivity

/-- `AH8` (`abs_heatSum_zero_sub_heatMean_le`). The heat sum of order zero of the side `2N`
is within `1/N` of its continuum mean, at every time `t ≥ 0`. -/
theorem abs_heatSum_zero_sub_heatMean_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    |heatSum (2 * N) 0 t - heatMean 0 t| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := abs_gridMean_sub_contMean_exp N hN ht
  have e1 : heatSum (2 * N) 0 t = gridMean N (fun x : ℝ ↦ x ^ 0 * Real.exp (-(t * x))) :=
    heatSum_two_mul N 0 hN t
  have e2 : gridMean N (fun x : ℝ ↦ x ^ 0 * Real.exp (-(t * x)))
      = gridMean N (fun x : ℝ ↦ Real.exp (-(t * x))) :=
    gridMean_congr N fun x ↦ by rw [pow_zero, one_mul]
  have e3 : heatMean 0 t = contMean (fun x : ℝ ↦ Real.exp (-(t * x))) :=
    contMean_congr fun x ↦ by rw [pow_zero, one_mul]
  rw [e1, e2, e3]
  refine h.trans (div_le_div_of_nonneg_right ?_ hN'.le)
  have := Real.exp_pos (-(t * 4))
  linarith

/-- The heat sum of order one of the side `2N` against its continuum mean. -/
theorem abs_heatSum_one_sub_heatMean_raw (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |heatSum (2 * N) 1 t - heatMean 1 t|
      ≤ (-4 + (4 + 2 * (1 / t)) * (1 - Real.exp (-(t * 4)))) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 := abs_gridMean_sub_contMean_exp N hN ht.le
  have a1 := abs_gridMean_sub_contMean_add_inv N hN ht
  have hg := gridMean_sub_const_mul N (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
    (fun x : ℝ ↦ Real.exp (-(t * x))) (1 / t)
  have hc := contMean_sub_const_mul (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
    (fun x : ℝ ↦ Real.exp (-(t * x))) (1 / t) (by fun_prop) (by fun_prop)
  have e1 : heatSum (2 * N) 1 t = gridMean N (fun x : ℝ ↦ x ^ 1 * Real.exp (-(t * x))) :=
    heatSum_two_mul N 1 hN t
  have e2 : gridMean N (fun x : ℝ ↦ x ^ 1 * Real.exp (-(t * x)))
      = gridMean N (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))
          - 1 / t * Real.exp (-(t * x))) :=
    gridMean_congr N fun x ↦ by ring
  have e3 : heatMean 1 t = contMean (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))
      - 1 / t * Real.exp (-(t * x))) :=
    contMean_congr fun x ↦ by ring
  rw [e1, e2, e3, hg, hc]
  have b0 := abs_le.mp a0
  have b1 := abs_le.mp a1
  have hw : 0 < 1 / t := by positivity
  have c0l := mul_le_mul_of_nonneg_left b0.1 hw.le
  have c0u := mul_le_mul_of_nonneg_left b0.2 hw.le
  have e : (-4 + (4 + 2 * (1 / t)) * (1 - Real.exp (-(t * 4)))) / N
      = (1 / t - (4 + 1 / t) * Real.exp (-(t * 4))) / N
        + 1 / t * ((1 - Real.exp (-(t * 4))) / N) := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- The heat sum of order two of the side `2N` against its continuum mean. -/
theorem abs_heatSum_two_sub_heatMean_raw (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |heatSum (2 * N) 2 t - heatMean 2 t|
      ≤ (-16 - 16 * (1 / t) + (16 + 16 * (1 / t) + 4 * (1 / t) ^ 2)
          * (1 - Real.exp (-(t * 4)))) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have a1 := abs_gridMean_sub_contMean_add_inv N hN ht
  have a2 := abs_gridMean_sub_contMean_quad N hN ht
  have hg := gridMean_sub_const_mul N
    (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)))
    (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))) (2 / t)
  have hc := contMean_sub_const_mul
    (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x)))
    (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))) (2 / t) (by fun_prop) (by fun_prop)
  have e1 : heatSum (2 * N) 2 t = gridMean N (fun x : ℝ ↦ x ^ 2 * Real.exp (-(t * x))) :=
    heatSum_two_mul N 2 hN t
  have e2 : gridMean N (fun x : ℝ ↦ x ^ 2 * Real.exp (-(t * x)))
      = gridMean N (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x))
          - 2 / t * ((x + 1 / t) * Real.exp (-(t * x)))) :=
    gridMean_congr N fun x ↦ by ring
  have e3 : heatMean 2 t
      = contMean (fun x : ℝ ↦ (x ^ 2 + 2 * x / t + 2 / t ^ 2) * Real.exp (-(t * x))
          - 2 / t * ((x + 1 / t) * Real.exp (-(t * x)))) :=
    contMean_congr fun x ↦ by ring
  rw [e1, e2, e3, hg, hc]
  have b1 := abs_le.mp a1
  have b2 := abs_le.mp a2
  have hw : 0 < 2 / t := by positivity
  have c1l := mul_le_mul_of_nonneg_left b1.1 hw.le
  have c1u := mul_le_mul_of_nonneg_left b1.2 hw.le
  have e : (-16 - 16 * (1 / t) + (16 + 16 * (1 / t) + 4 * (1 / t) ^ 2)
        * (1 - Real.exp (-(t * 4)))) / N
      = (2 / t ^ 2 - (16 + 8 / t + 2 / t ^ 2) * Real.exp (-(t * 4))) / N
        + 2 / t * ((1 / t - (4 + 1 / t) * Real.exp (-(t * 4))) / N) := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-- The fall `1 − e^{−4t}` of the exponential is between `0` and `min (1, 4t)`. -/
theorem one_sub_exp_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 - Real.exp (-(t * 4)) ∧ 1 - Real.exp (-(t * 4)) ≤ 1
      ∧ 1 / t * (1 - Real.exp (-(t * 4))) ≤ 4 := by
  have h1 := Real.add_one_le_exp (-(t * 4))
  have h2 := Real.exp_pos (-(t * 4))
  have h3 : Real.exp (-(t * 4)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ht]
  linarith

/-- `AH8` (`abs_heatSum_one_sub_heatMean_le`). The heat sum of order one of the side `2N` is
within `2/(tN)`, and within `8/N`, of its continuum mean. -/
theorem abs_heatSum_one_sub_heatMean_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |heatSum (2 * N) 1 t - heatMean 1 t| ≤ 2 * (1 / t) / N
      ∧ |heatSum (2 * N) 1 t - heatMean 1 t| ≤ 8 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := abs_heatSum_one_sub_heatMean_raw N hN ht
  obtain ⟨y0, y1, wy⟩ := one_sub_exp_bounds ht
  have hw : 0 < 1 / t := by positivity
  constructor
  · refine h.trans (div_le_div_of_nonneg_right ?_ hN'.le)
    nlinarith [mul_le_mul_of_nonneg_left y1 hw.le]
  · refine h.trans (div_le_div_of_nonneg_right ?_ hN'.le)
    nlinarith

/-- `AH8` (`abs_heatSum_two_sub_heatMean_le`). The heat sum of order two of the side `2N` is
within `4/(t²N)`, and within `64/N`, of its continuum mean. -/
theorem abs_heatSum_two_sub_heatMean_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |heatSum (2 * N) 2 t - heatMean 2 t| ≤ 4 * (1 / t) ^ 2 / N
      ∧ |heatSum (2 * N) 2 t - heatMean 2 t| ≤ 64 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := abs_heatSum_two_sub_heatMean_raw N hN ht
  obtain ⟨y0, y1, wy⟩ := one_sub_exp_bounds ht
  have hw : 0 < 1 / t := by positivity
  have hww := mul_le_mul_of_nonneg_left wy hw.le
  constructor
  · refine h.trans (div_le_div_of_nonneg_right ?_ hN'.le)
    have hcoef : 0 ≤ 16 + 16 * (1 / t) + 4 * (1 / t) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left y1 hcoef]
  · refine h.trans (div_le_div_of_nonneg_right ?_ hN'.le)
    nlinarith

/-- A real number that is at most `B + d/N` at every `N ≥ 1` is at most `B`. -/
theorem le_of_forall_le_add_div {x B d : ℝ} (hd : 0 ≤ d)
    (h : ∀ N : ℕ, 1 ≤ N → x ≤ B + d / N) : x ≤ B := by
  by_contra hlt
  have hlt' : B < x := lt_of_not_ge hlt
  have hpos : 0 < x - B := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (d / (x - B) + 1)
  have hq : 0 ≤ d / (x - B) := div_nonneg hd hpos.le
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN1' : 1 ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have h1 := h N hN1'
  have h2 : d / N < x - B := by
    rw [div_lt_iff₀ hNpos]
    have h3 : d / (x - B) < N := by linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

/-- The heat sums of orders `0, 1, 2` of the side `2N` tend to their continuum means. -/
theorem exists_abs_heatSum_sub_heatMean_le {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 2) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ N : ℕ, 1 ≤ N → |heatSum (2 * N) j t - heatMean j t| ≤ d / N := by
  interval_cases j
  · exact ⟨1, by norm_num, fun N hN ↦ abs_heatSum_zero_sub_heatMean_le N hN ht.le⟩
  · exact ⟨8, by norm_num, fun N hN ↦ (abs_heatSum_one_sub_heatMean_le N hN ht).2⟩
  · exact ⟨64, by norm_num, fun N hN ↦ (abs_heatSum_two_sub_heatMean_le N hN ht).2⟩

/-- A bound of the heat sums of the sides `2N`, uniform in `N`, passes to the continuum mean. -/
theorem heatMean_le_of_heatSum_le {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 2) (B : ℝ)
    (hB : ∀ N : ℕ, 1 ≤ N → heatSum (2 * N) j t ≤ B) : heatMean j t ≤ B := by
  obtain ⟨d, hd, h⟩ := exists_abs_heatSum_sub_heatMean_le ht j hj
  refine le_of_forall_le_add_div hd fun N hN ↦ ?_
  have h1 := (abs_le.mp (h N hN)).1
  have h2 := hB N hN
  linarith

theorem heatSum_le_four_pow (N j : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    heatSum N j t ≤ 4 ^ j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ n ∈ Finset.range N, xR N n ^ j * Real.exp (-(t * xR N n)) ≤ 4 ^ j := by
    intro n _
    have h1 : xR N n ^ j ≤ 4 ^ j := pow_le_pow_left₀ (xR_nonneg N n) (xR_le_four N n) j
    have h2 : Real.exp (-(t * xR N n)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg ht (xR_nonneg N n)
      linarith
    calc xR N n ^ j * Real.exp (-(t * xR N n)) ≤ 4 ^ j * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = 4 ^ j := mul_one _
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold heatSum
  calc 1 / (N : ℝ) * ∑ n ∈ Finset.range N, xR N n ^ j * Real.exp (-(t * xR N n))
      ≤ 1 / (N : ℝ) * ((N : ℝ) * 4 ^ j) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 ^ j := by field_simp

/-- `AH8` (`heatMean_le_four_pow`, `heatMean_zero_le`, `heatMean_le_pow`). The continuum means
inherit the bounds of the heat sums: at most `4^j`, and the Gaussian forms of `AH4`. -/
theorem heatMean_le_four_pow {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 2) :
    heatMean j t ≤ 4 ^ j :=
  heatMean_le_of_heatSum_le ht j hj _ fun N hN ↦
    heatSum_le_four_pow (2 * N) j (by omega) ht.le

theorem heatMean_zero_le {t : ℝ} (ht : 0 < t) : heatMean 0 t ≤ 1 / Real.sqrt t :=
  heatMean_le_of_heatSum_le ht 0 (by norm_num) _ fun N hN ↦
    heatSum_zero_le (2 * N) (by omega) ht

theorem heatMean_le_pow {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : k ≤ 2) :
    heatMean k t ≤ (k.factorial : ℝ) * (2 / t) ^ k * (Real.sqrt 2 / Real.sqrt t) :=
  heatMean_le_of_heatSum_le ht k hk _ fun N hN ↦ heatSum_le_pow (2 * N) k (by omega) ht


/-! ### The integrand as a polynomial in three heat sums -/

/-- The integrand of the free term as a polynomial in three heat sums and the time. -/
noncomputable def freeP (a b c t : ℝ) : ℝ :=
  (2 / 3) * t ^ 3 * (4 * b - c) ^ 2 * a ^ 2 - 4 * a ^ 4
    - t * (32 * a ^ 4 - 16 * b * a ^ 3 + 2 * b ^ 2 * a ^ 2)

theorem freeQ_eq_freeP (N : ℕ) (t : ℝ) :
    freeQ N t = freeP (heatSum N 0 t) (heatSum N 1 t) (heatSum N 2 t) t := rfl

/-- The integrand of the free term at the continuum means of the heat sums. -/
noncomputable def freeQinf (t : ℝ) : ℝ :=
  freeP (heatMean 0 t) (heatMean 1 t) (heatMean 2 t) t

/-- The leading part of the integrand. -/
noncomputable def freeLead (a b t : ℝ) : ℝ :=
  (32 / 3) * t ^ 3 * b ^ 2 * a ^ 2 - 32 * t * a ^ 4

/-- The rest of the integrand. -/
noncomputable def freeRest (a b c t : ℝ) : ℝ :=
  (2 / 3) * t ^ 3 * (c ^ 2 - 8 * b * c) * a ^ 2 - 4 * a ^ 4 + 16 * t * b * a ^ 3
    - 2 * t * b ^ 2 * a ^ 2

theorem freeP_eq_lead_add_rest (a b c t : ℝ) :
    freeP a b c t = freeLead a b t + freeRest a b c t := by
  unfold freeP freeLead freeRest
  ring

/-- The leading part at the time `4t` and at the time `t`. -/
theorem four_mul_freeLead (a b t : ℝ) :
    4 * freeLead a b (4 * t) = freeLead (2 * a) (8 * b) t := by
  unfold freeLead
  ring

theorem abs_mul4_le {p q r s P Q R S : ℝ} (hp : |p| ≤ P) (hq : |q| ≤ Q) (hr : |r| ≤ R)
    (hs : |s| ≤ S) : |p * q * r * s| ≤ P * Q * R * S := by
  have hP : 0 ≤ P := (abs_nonneg p).trans hp
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  rw [abs_mul, abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul hp hq (abs_nonneg _) hP) hr (abs_nonneg _)
    (mul_nonneg hP hQ)) hs (abs_nonneg _) (mul_nonneg (mul_nonneg hP hQ) hR)

/-- The difference of two products of four factors, by telescoping. -/
theorem abs_mul4_sub_mul4_le {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ X₁ X₂ X₃ X₄ d₁ d₂ d₃ d₄ : ℝ}
    (h₂ : |x₂| ≤ X₂) (h₃ : |x₃| ≤ X₃) (h₄ : |x₄| ≤ X₄)
    (k₁ : |y₁| ≤ X₁) (k₂ : |y₂| ≤ X₂) (k₃ : |y₃| ≤ X₃)
    (e₁ : |x₁ - y₁| ≤ d₁) (e₂ : |x₂ - y₂| ≤ d₂) (e₃ : |x₃ - y₃| ≤ d₃)
    (e₄ : |x₄ - y₄| ≤ d₄) :
    |x₁ * x₂ * x₃ * x₄ - y₁ * y₂ * y₃ * y₄|
      ≤ d₁ * X₂ * X₃ * X₄ + X₁ * d₂ * X₃ * X₄ + X₁ * X₂ * d₃ * X₄ + X₁ * X₂ * X₃ * d₄ := by
  have e : x₁ * x₂ * x₃ * x₄ - y₁ * y₂ * y₃ * y₄
      = (x₁ - y₁) * x₂ * x₃ * x₄ + y₁ * (x₂ - y₂) * x₃ * x₄ + y₁ * y₂ * (x₃ - y₃) * x₄
        + y₁ * y₂ * y₃ * (x₄ - y₄) := by ring
  have b₁ := abs_le.mp (abs_mul4_le e₁ h₂ h₃ h₄)
  have b₂ := abs_le.mp (abs_mul4_le k₁ e₂ h₃ h₄)
  have b₃ := abs_le.mp (abs_mul4_le k₁ k₂ e₃ h₄)
  have b₄ := abs_le.mp (abs_mul4_le k₁ k₂ k₃ e₄)
  rw [e, abs_le]
  constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2, b₃.1, b₃.2, b₄.1, b₄.2]

/-- The integrand is Lipschitz in the three heat sums on a box. -/
theorem abs_freeP_sub_le {a b c a' b' c' A B C da db dc t : ℝ} (ht : 0 ≤ t)
    (ha : |a| ≤ A) (ha' : |a'| ≤ A) (hb : |b| ≤ B) (hb' : |b'| ≤ B) (hc : |c| ≤ C)
    (hc' : |c'| ≤ C) (hda : |a - a'| ≤ da) (hdb : |b - b'| ≤ db) (hdc : |c - c'| ≤ dc) :
    |freeP a b c t - freeP a' b' c' t|
      ≤ (2 / 3) * t ^ 3 * (2 * (4 * db + dc) * (4 * B + C) * A ^ 2
            + 2 * (4 * B + C) ^ 2 * A * da)
        + (4 + 32 * t) * (4 * A ^ 3 * da)
        + 16 * t * (db * A ^ 3 + 3 * B * A ^ 2 * da)
        + 2 * t * (2 * db * B * A ^ 2 + 2 * B ^ 2 * A * da) := by
  have hbb := abs_le.mp hb
  have hbb' := abs_le.mp hb'
  have hcc := abs_le.mp hc
  have hcc' := abs_le.mp hc'
  have hdbb := abs_le.mp hdb
  have hdcc := abs_le.mp hdc
  have hu : |4 * b - c| ≤ 4 * B + C := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu' : |4 * b' - c'| ≤ 4 * B + C := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdu : |(4 * b - c) - (4 * b' - c')| ≤ 4 * db + dc :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have D1 := abs_le.mp (abs_mul4_sub_mul4_le hu ha ha hu' hu' ha' hdu hdu hda hda)
  have D2 := abs_le.mp (abs_mul4_sub_mul4_le ha ha ha ha' ha' ha' hda hda hda hda)
  have D4 := abs_le.mp (abs_mul4_sub_mul4_le ha ha ha hb' ha' ha' hdb hda hda hda)
  have D5 := abs_le.mp (abs_mul4_sub_mul4_le hb ha ha hb' hb' ha' hdb hdb hda hda)
  have e : freeP a b c t - freeP a' b' c' t
      = (2 / 3) * t ^ 3 * ((4 * b - c) * (4 * b - c) * a * a
            - (4 * b' - c') * (4 * b' - c') * a' * a')
        - (4 + 32 * t) * (a * a * a * a - a' * a' * a' * a')
        + 16 * t * (b * a * a * a - b' * a' * a' * a')
        - 2 * t * (b * b * a * a - b' * b' * a' * a') := by
    unfold freeP
    ring
  have k1 : 0 ≤ (2 / 3) * t ^ 3 := by positivity
  have k2 : 0 ≤ 4 + 32 * t := by positivity
  have k4 : 0 ≤ 16 * t := by positivity
  have k5 : 0 ≤ 2 * t := by positivity
  have m1l := mul_le_mul_of_nonneg_left D1.1 k1
  have m1u := mul_le_mul_of_nonneg_left D1.2 k1
  have m2l := mul_le_mul_of_nonneg_left D2.1 k2
  have m2u := mul_le_mul_of_nonneg_left D2.2 k2
  have m4l := mul_le_mul_of_nonneg_left D4.1 k4
  have m4u := mul_le_mul_of_nonneg_left D4.2 k4
  have m5l := mul_le_mul_of_nonneg_left D5.1 k5
  have m5u := mul_le_mul_of_nonneg_left D5.2 k5
  rw [e, abs_le]
  constructor <;> linarith

/-- The leading part is Lipschitz in the two heat sums on a box. -/
theorem abs_freeLead_sub_le {a b a' b' A B da db t : ℝ} (ht : 0 ≤ t)
    (ha : |a| ≤ A) (ha' : |a'| ≤ A) (hb : |b| ≤ B) (hb' : |b'| ≤ B)
    (hda : |a - a'| ≤ da) (hdb : |b - b'| ≤ db) :
    |freeLead a b t - freeLead a' b' t|
      ≤ (32 / 3) * t ^ 3 * (2 * db * B * A ^ 2 + 2 * B ^ 2 * A * da)
        + 32 * t * (4 * A ^ 3 * da) := by
  have D1 := abs_le.mp (abs_mul4_sub_mul4_le hb ha ha hb' hb' ha' hdb hdb hda hda)
  have D2 := abs_le.mp (abs_mul4_sub_mul4_le ha ha ha ha' ha' ha' hda hda hda hda)
  have e : freeLead a b t - freeLead a' b' t
      = (32 / 3) * t ^ 3 * (b * b * a * a - b' * b' * a' * a')
        - 32 * t * (a * a * a * a - a' * a' * a' * a') := by
    unfold freeLead
    ring
  have k1 : 0 ≤ (32 / 3) * t ^ 3 := by positivity
  have k2 : 0 ≤ 32 * t := by positivity
  have m1l := mul_le_mul_of_nonneg_left D1.1 k1
  have m1u := mul_le_mul_of_nonneg_left D1.2 k1
  have m2l := mul_le_mul_of_nonneg_left D2.1 k2
  have m2u := mul_le_mul_of_nonneg_left D2.2 k2
  rw [e, abs_le]
  constructor <;> linarith

/-- The rest of the integrand on a box. -/
theorem abs_freeRest_le {a b c A B C t : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) :
    |freeRest a b c t|
      ≤ (2 / 3) * t ^ 3 * (C ^ 2 + 8 * B * C) * A ^ 2 + 4 * A ^ 4 + 16 * t * B * A ^ 3
        + 2 * t * B ^ 2 * A ^ 2 := by
  have m1 := abs_le.mp (abs_mul4_le hc hc ha ha)
  have m2 := abs_le.mp (abs_mul4_le hb hc ha ha)
  have m3 := abs_le.mp (abs_mul4_le ha ha ha ha)
  have m4 := abs_le.mp (abs_mul4_le hb ha ha ha)
  have m5 := abs_le.mp (abs_mul4_le hb hb ha ha)
  have e : freeRest a b c t
      = (2 / 3) * t ^ 3 * (c * c * a * a) - (16 / 3) * t ^ 3 * (b * c * a * a)
        - 4 * (a * a * a * a) + 16 * t * (b * a * a * a) - 2 * t * (b * b * a * a) := by
    unfold freeRest
    ring
  have k1 : 0 ≤ (2 / 3) * t ^ 3 := by positivity
  have k2 : 0 ≤ (16 / 3) * t ^ 3 := by positivity
  have k4 : 0 ≤ 16 * t := by positivity
  have k5 : 0 ≤ 2 * t := by positivity
  have n1l := mul_le_mul_of_nonneg_left m1.1 k1
  have n1u := mul_le_mul_of_nonneg_left m1.2 k1
  have n2l := mul_le_mul_of_nonneg_left m2.1 k2
  have n2u := mul_le_mul_of_nonneg_left m2.2 k2
  have n4l := mul_le_mul_of_nonneg_left m4.1 k4
  have n4u := mul_le_mul_of_nonneg_left m4.2 k4
  have n5l := mul_le_mul_of_nonneg_left m5.1 k5
  have n5u := mul_le_mul_of_nonneg_left m5.2 k5
  rw [e, abs_le]
  constructor <;> linarith [m3.1, m3.2]

/-! ### The Gaussian scale -/

/-- The Gaussian scale `1/√t`. -/
noncomputable def gaussR (t : ℝ) : ℝ := 1 / Real.sqrt t

theorem gaussR_pos {t : ℝ} (ht : 0 < t) : 0 < gaussR t := by
  unfold gaussR
  have := Real.sqrt_pos.mpr ht
  positivity

theorem gaussR_sq {t : ℝ} (ht : 0 < t) : gaussR t ^ 2 = 1 / t := by
  unfold gaussR
  rw [div_pow, one_pow, Real.sq_sqrt ht.le]

theorem mul_gaussR_sq {t : ℝ} (ht : 0 < t) : t * gaussR t ^ 2 = 1 := by
  rw [gaussR_sq ht]
  exact mul_one_div_cancel ht.ne'

theorem gaussR_le_one {t : ℝ} (ht : 1 ≤ t) : gaussR t ≤ 1 := by
  unfold gaussR
  have h1 : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  rw [div_le_one (by linarith)]
  exact h1

theorem gaussR_four_mul (t : ℝ) : gaussR (4 * t) = gaussR t / 2 := by
  unfold gaussR
  have h4 : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [show (4 : ℝ) * t = 2 ^ 2 * t by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [h4, div_div, mul_comm]

theorem gaussR_cube {t : ℝ} (ht : 0 < t) : gaussR t ^ 3 = 1 / (t * Real.sqrt t) := by
  rw [show gaussR t ^ 3 = gaussR t ^ 2 * gaussR t by ring, gaussR_sq ht]
  unfold gaussR
  rw [div_mul_div_comm, one_mul]

theorem gaussR_pow_five {t : ℝ} (ht : 0 < t) : gaussR t ^ 5 = 1 / (t ^ 2 * Real.sqrt t) := by
  rw [show gaussR t ^ 5 = (gaussR t ^ 2) ^ 2 * gaussR t by ring, gaussR_sq ht]
  unfold gaussR
  rw [div_pow, one_pow, div_mul_div_comm, one_mul]

theorem sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

theorem gauss_one_le {t : ℝ} (ht : 0 < t) :
    ((1 : ℕ).factorial : ℝ) * (2 / t) ^ 1 * (Real.sqrt 2 / Real.sqrt t) ≤ 3 * gaussR t ^ 3 := by
  have hr := gaussR_pos ht
  have hf1 : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  have h2t : 2 / t = 2 * gaussR t ^ 2 := by
    rw [gaussR_sq ht]
    ring
  have hsq : Real.sqrt 2 / Real.sqrt t = Real.sqrt 2 * gaussR t := by
    unfold gaussR
    ring
  rw [hf1, h2t, hsq]
  have := mul_le_mul_of_nonneg_right sqrt_two_le (pow_pos hr 3).le
  nlinarith

theorem gauss_two_le {t : ℝ} (ht : 0 < t) :
    ((2 : ℕ).factorial : ℝ) * (2 / t) ^ 2 * (Real.sqrt 2 / Real.sqrt t) ≤ 12 * gaussR t ^ 5 := by
  have hr := gaussR_pos ht
  have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have h2t : 2 / t = 2 * gaussR t ^ 2 := by
    rw [gaussR_sq ht]
    ring
  have hsq : Real.sqrt 2 / Real.sqrt t = Real.sqrt 2 * gaussR t := by
    unfold gaussR
    ring
  rw [hf2, h2t, hsq]
  have := mul_le_mul_of_nonneg_right sqrt_two_le (pow_pos hr 5).le
  nlinarith

/-- The Gaussian bounds of the heat sums in the scale `r = 1/√t`. -/
theorem heatSum_le_gaussR (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    heatSum N 0 t ≤ gaussR t ∧ heatSum N 1 t ≤ 3 * gaussR t ^ 3
      ∧ heatSum N 2 t ≤ 12 * gaussR t ^ 5 :=
  ⟨heatSum_zero_le N hN ht, (heatSum_le_pow N 1 hN ht).trans (gauss_one_le ht),
    (heatSum_le_pow N 2 hN ht).trans (gauss_two_le ht)⟩

/-- The Gaussian bounds of the continuum means in the scale `r = 1/√t`. -/
theorem heatMean_le_gaussR {t : ℝ} (ht : 0 < t) :
    heatMean 0 t ≤ gaussR t ∧ heatMean 1 t ≤ 3 * gaussR t ^ 3 ∧ heatMean 2 t ≤ 12 * gaussR t ^ 5 :=
  ⟨heatMean_zero_le ht, (heatMean_le_pow ht 1 (by norm_num)).trans (gauss_one_le ht),
    (heatMean_le_pow ht 2 le_rfl).trans (gauss_two_le ht)⟩

theorem abs_le_of_nonneg_of_le {x B : ℝ} (h0 : 0 ≤ x) (h : x ≤ B) : |x| ≤ B := by
  rw [abs_of_nonneg h0]
  exact h

theorem scale_mono {t r : ℝ} (h : t * r ^ 2 = 1) (x : ℝ) : t * (r ^ 2 * x) = x := by
  rw [← mul_assoc, h, one_mul]

theorem scale_mono3 {t r : ℝ} (h : t * r ^ 2 = 1) (x : ℝ) : t ^ 3 * (r ^ 6 * x) = x := by
  have e : t ^ 3 * (r ^ 6 * x) = (t * r ^ 2) ^ 3 * x := by ring
  rw [e, h, one_pow, one_mul]

/-! ### The integrand against its continuum form, and its scaling -/

/-- `AH9` (`abs_freeQ_sub_freeQinf_le`). At every time `t > 0` the integrand of the free term
at the side `2N` is within `6200/N` of the integrand at the continuum means. -/
theorem abs_freeQ_sub_freeQinf_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    |freeQ (2 * N) t - freeQinf t| ≤ 6200 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N : 1 ≤ 2 * N := by omega
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (N : ℝ) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  have d0 : |heatSum (2 * N) 0 t - heatMean 0 t| ≤ δ := by
    rw [hδ]
    exact abs_heatSum_zero_sub_heatMean_le N hN ht.le
  have n0 := heatSum_nonneg (2 * N) 0 t
  have n1 := heatSum_nonneg (2 * N) 1 t
  have n2 := heatSum_nonneg (2 * N) 2 t
  have p0 := heatMean_nonneg 0 t
  have p1 := heatMean_nonneg 1 t
  have p2 := heatMean_nonneg 2 t
  have e : 6200 / (N : ℝ) = 6200 * δ := by
    rw [hδ]
    ring
  rw [freeQ_eq_freeP, e]
  unfold freeQinf
  rcases le_total t 1 with ht1 | ht1
  · have d1 : |heatSum (2 * N) 1 t - heatMean 1 t| ≤ 8 * δ := by
      rw [hδ]
      calc |heatSum (2 * N) 1 t - heatMean 1 t| ≤ 8 / (N : ℝ) :=
            (abs_heatSum_one_sub_heatMean_le N hN ht).2
        _ = 8 * (1 / (N : ℝ)) := by ring
    have d2 : |heatSum (2 * N) 2 t - heatMean 2 t| ≤ 64 * δ := by
      rw [hδ]
      calc |heatSum (2 * N) 2 t - heatMean 2 t| ≤ 64 / (N : ℝ) :=
            (abs_heatSum_two_sub_heatMean_le N hN ht).2
        _ = 64 * (1 / (N : ℝ)) := by ring
    have a0 : |heatSum (2 * N) 0 t| ≤ 1 :=
      abs_le_of_nonneg_of_le n0 ((heatSum_le_four_pow (2 * N) 0 h2N ht.le).trans (by norm_num))
    have a0' : |heatMean 0 t| ≤ 1 :=
      abs_le_of_nonneg_of_le p0 ((heatMean_le_four_pow ht 0 (by norm_num)).trans (by norm_num))
    have a1 : |heatSum (2 * N) 1 t| ≤ 4 :=
      abs_le_of_nonneg_of_le n1 ((heatSum_le_four_pow (2 * N) 1 h2N ht.le).trans (by norm_num))
    have a1' : |heatMean 1 t| ≤ 4 :=
      abs_le_of_nonneg_of_le p1 ((heatMean_le_four_pow ht 1 (by norm_num)).trans (by norm_num))
    have a2 : |heatSum (2 * N) 2 t| ≤ 16 :=
      abs_le_of_nonneg_of_le n2 ((heatSum_le_four_pow (2 * N) 2 h2N ht.le).trans (by norm_num))
    have a2' : |heatMean 2 t| ≤ 16 :=
      abs_le_of_nonneg_of_le p2 ((heatMean_le_four_pow ht 2 le_rfl).trans (by norm_num))
    refine (abs_freeP_sub_le ht.le a0 a0' a1 a1' a2 a2' d0 d1 d2).trans ?_
    have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht1
    have j1 := mul_le_mul_of_nonneg_left ht3 hδ0
    have j2 := mul_le_mul_of_nonneg_left ht1 hδ0
    nlinarith
  · obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = gaussR t := ⟨_, rfl⟩
    have hr : 0 < r := by
      rw [hrdef]
      exact gaussR_pos ht
    have hr1 : r ≤ 1 := by
      rw [hrdef]
      exact gaussR_le_one ht1
    have htr : t * r ^ 2 = 1 := by
      rw [hrdef]
      exact mul_gaussR_sq ht
    have hinv : 1 / t = r ^ 2 := by rw [hrdef, gaussR_sq ht]
    obtain ⟨A0, A1, A2⟩ := heatSum_le_gaussR (2 * N) h2N ht
    obtain ⟨M0, M1, M2⟩ := heatMean_le_gaussR ht
    rw [← hrdef] at A0 A1 A2 M0 M1 M2
    have d1 : |heatSum (2 * N) 1 t - heatMean 1 t| ≤ 2 * r ^ 2 * δ := by
      have h := (abs_heatSum_one_sub_heatMean_le N hN ht).1
      rw [hinv] at h
      rw [hδ]
      calc |heatSum (2 * N) 1 t - heatMean 1 t| ≤ 2 * r ^ 2 / (N : ℝ) := h
        _ = 2 * r ^ 2 * (1 / (N : ℝ)) := by ring
    have d2 : |heatSum (2 * N) 2 t - heatMean 2 t| ≤ 4 * r ^ 4 * δ := by
      have h := (abs_heatSum_two_sub_heatMean_le N hN ht).1
      rw [hinv] at h
      rw [hδ]
      calc |heatSum (2 * N) 2 t - heatMean 2 t| ≤ 4 * (r ^ 2) ^ 2 / (N : ℝ) := h
        _ = 4 * r ^ 4 * (1 / (N : ℝ)) := by ring
    refine (abs_freeP_sub_le ht.le (abs_le_of_nonneg_of_le n0 A0) (abs_le_of_nonneg_of_le p0 M0)
      (abs_le_of_nonneg_of_le n1 A1) (abs_le_of_nonneg_of_le p1 M1)
      (abs_le_of_nonneg_of_le n2 A2) (abs_le_of_nonneg_of_le p2 M2) d0 d1 d2).trans ?_
    have i1 := scale_mono3 htr (r * δ)
    have i2 := scale_mono3 htr (r ^ 3 * δ)
    have i3 := scale_mono3 htr (r ^ 5 * δ)
    have i4 := scale_mono htr (r * δ)
    have i5 := scale_mono htr (r ^ 3 * δ)
    have i6 := scale_mono htr (r ^ 5 * δ)
    have j1 : r * δ ≤ δ := mul_le_of_le_one_left hδ0 hr1
    have j3 : r ^ 3 * δ ≤ δ := mul_le_of_le_one_left hδ0 (pow_le_one₀ hr.le hr1)
    have j5 : r ^ 5 * δ ≤ δ := mul_le_of_le_one_left hδ0 (pow_le_one₀ hr.le hr1)
    nlinarith

theorem exp_neg_eight_mul_le {t : ℝ} (ht : 1 ≤ t) : Real.exp (-(8 * t)) ≤ gaussR t ^ 6 := by
  have ht0 : 0 < t := by linarith
  have h1 := Real.pow_div_factorial_le_exp (8 * t) (by positivity) 3
  have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h1
  have h2 : t ^ 3 ≤ Real.exp (8 * t) := by
    have h3 : 0 ≤ t ^ 3 := by positivity
    have h4 : t ^ 3 ≤ (8 * t) ^ 3 / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    linarith
  have h3 : Real.exp (8 * t) * Real.exp (-(8 * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hE := Real.exp_pos (-(8 * t))
  have h4 : t ^ 3 * Real.exp (-(8 * t)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h2 hE.le
    linarith
  have h5 := scale_mono3 (mul_gaussR_sq ht0) (1 : ℝ)
  have hr6 : 0 ≤ gaussR t ^ 6 := by positivity
  have h6 : t ^ 3 * Real.exp (-(8 * t)) * gaussR t ^ 6 = Real.exp (-(8 * t)) := by
    have e : t ^ 3 * Real.exp (-(8 * t)) * gaussR t ^ 6
        = Real.exp (-(8 * t)) * (t ^ 3 * (gaussR t ^ 6 * 1)) := by ring
    rw [e, h5, mul_one]
  calc Real.exp (-(8 * t)) = t ^ 3 * Real.exp (-(8 * t)) * gaussR t ^ 6 := h6.symm
    _ ≤ 1 * gaussR t ^ 6 := mul_le_mul_of_nonneg_right h4 hr6
    _ = gaussR t ^ 6 := one_mul _

/-- `AH10` (`abs_freeQ_sub_four_mul_freeQ_le`). THE SCALING OF THE INTEGRAND: at every side
`N ≥ 1` and time `t ≥ 1`, `|Q_N(t) − 4 Q_{2N}(4t)| ≤ 6400/t²`. -/
theorem abs_freeQ_sub_four_mul_freeQ_le (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht1 : 1 ≤ t) :
    |freeQ N t - 4 * freeQ (2 * N) (4 * t)| ≤ 6400 * gaussR t ^ 4 := by
  have ht : 0 < t := by linarith
  have h4t : 0 < 4 * t := by positivity
  have h2N : 1 ≤ 2 * N := by omega
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = gaussR t := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact gaussR_pos ht
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact gaussR_le_one ht1
  have htr : t * r ^ 2 = 1 := by
    rw [hrdef]
    exact mul_gaussR_sq ht
  have hr4 : gaussR (4 * t) = r / 2 := by
    rw [hrdef]
    exact gaussR_four_mul t
  obtain ⟨A0, A1, A2⟩ := heatSum_le_gaussR N hN ht
  obtain ⟨B0, B1, B2⟩ := heatSum_le_gaussR (2 * N) h2N h4t
  rw [← hrdef] at A0 A1 A2
  rw [hr4] at B0 B1 B2
  have n0 := heatSum_nonneg N 0 t
  have n1 := heatSum_nonneg N 1 t
  have n2 := heatSum_nonneg N 2 t
  have q0 := heatSum_nonneg (2 * N) 0 (4 * t)
  have q1 := heatSum_nonneg (2 * N) 1 (4 * t)
  have q2 := heatSum_nonneg (2 * N) 2 (4 * t)
  have a0 : |heatSum N 0 t| ≤ r := abs_le_of_nonneg_of_le n0 A0
  have a1 : |heatSum N 1 t| ≤ 3 * r ^ 3 := abs_le_of_nonneg_of_le n1 A1
  have a2 : |heatSum N 2 t| ≤ 12 * r ^ 5 := abs_le_of_nonneg_of_le n2 A2
  have b0 : |heatSum (2 * N) 0 (4 * t)| ≤ r / 2 := abs_le_of_nonneg_of_le q0 B0
  have b1 : |heatSum (2 * N) 1 (4 * t)| ≤ 3 * (r / 2) ^ 3 := abs_le_of_nonneg_of_le q1 B1
  have b2 : |heatSum (2 * N) 2 (4 * t)| ≤ 12 * (r / 2) ^ 5 := abs_le_of_nonneg_of_le q2 B2
  have b0' : |2 * heatSum (2 * N) 0 (4 * t)| ≤ r :=
    abs_le_of_nonneg_of_le (by positivity) (by linarith)
  have b1' : |8 * heatSum (2 * N) 1 (4 * t)| ≤ 3 * r ^ 3 := by
    have e8 : 8 * (3 * (r / 2) ^ 3) = 3 * r ^ 3 := by ring
    exact abs_le_of_nonneg_of_le (by positivity) (by linarith)
  have hE := exp_neg_eight_mul_le ht1
  rw [← hrdef] at hE
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hr4pos : 0 < r ^ 4 := pow_pos hr 4
  have hr5 : 0 < r ^ 5 := pow_pos hr 5
  have hr65 : r ^ 6 ≤ r ^ 5 := by
    have := mul_le_mul_of_nonneg_left hr1 hr5.le
    nlinarith
  have hr63 : r ^ 6 ≤ r ^ 3 := by
    have h3 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
    have := mul_le_mul_of_nonneg_left h3 hr3.le
    nlinarith
  have hr64 : r ^ 6 ≤ r ^ 4 := by
    have h2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have := mul_le_mul_of_nonneg_left h2 hr4pos.le
    nlinarith
  have da : |heatSum N 0 t - 2 * heatSum (2 * N) 0 (4 * t)| ≤ 5 * r ^ 3 := by
    have h := abs_heatSum_zero_sub_le_explicit N hN ht
    have e : 4 / (t * Real.sqrt t) = 4 * r ^ 3 := by
      rw [hrdef, gaussR_cube ht]
      ring
    rw [e] at h
    linarith
  have db : |heatSum N 1 t - 8 * heatSum (2 * N) 1 (4 * t)| ≤ 68 * r ^ 5 := by
    have h := abs_heatSum_one_sub_le_explicit N hN ht
    have e : 52 / (t ^ 2 * Real.sqrt t) = 52 * r ^ 5 := by
      rw [hrdef, gaussR_pow_five ht]
      ring
    rw [e] at h
    linarith
  have i1 := scale_mono3 htr (r ^ 4)
  have i2 := scale_mono3 htr (r ^ 6)
  have i3 := scale_mono htr (r ^ 4)
  have i4 := scale_mono htr (r ^ 6)
  have L := abs_le.mp ((abs_freeLead_sub_le ht.le a0 b0' a1 b1' da db).trans
    (le_of_eq (show _ = 5952 * r ^ 4 by linear_combination 5312 * i1 + 640 * i3)))
  have R1 := abs_le.mp ((abs_freeRest_le ht.le a0 a1 a2).trans
    (le_of_eq (show _ = 244 * r ^ 4 + 114 * r ^ 6 by
      linear_combination 96 * i2 + 192 * i1 + 48 * i3 + 18 * i4)))
  have R2 := abs_le.mp ((abs_freeRest_le h4t.le b0 b1 b2).trans
    (le_of_eq (show _ = 61 / 4 * r ^ 4 + 57 / 32 * r ^ 6 by
      linear_combination (3 / 2) * i2 + 12 * i1 + 3 * i3 + (9 / 32) * i4)))
  have e : freeQ N t - 4 * freeQ (2 * N) (4 * t)
      = (freeLead (heatSum N 0 t) (heatSum N 1 t) t
          - freeLead (2 * heatSum (2 * N) 0 (4 * t)) (8 * heatSum (2 * N) 1 (4 * t)) t)
        + freeRest (heatSum N 0 t) (heatSum N 1 t) (heatSum N 2 t) t
        - 4 * freeRest (heatSum (2 * N) 0 (4 * t)) (heatSum (2 * N) 1 (4 * t))
            (heatSum (2 * N) 2 (4 * t)) (4 * t) := by
    rw [freeQ_eq_freeP, freeQ_eq_freeP, freeP_eq_lead_add_rest, freeP_eq_lead_add_rest,
      ← four_mul_freeLead]
    ring
  rw [e, ← hrdef, abs_le]
  constructor <;> linarith [L.1, L.2, R1.1, R1.2, R2.1, R2.2]


/-! ### The Gaussian forms of the continuum means -/

/-- The Gaussian amplitude `1/(2√π)`. -/
noncomputable def gaussA : ℝ := 1 / (2 * Real.sqrt Real.pi)

theorem gaussA_pos : 0 < gaussA := by
  unfold gaussA
  have := Real.sqrt_pos.mpr Real.pi_pos
  positivity

theorem gaussA_le_half : gaussA ≤ 1 / 2 := by
  unfold gaussA
  have h1 : (1 : ℝ) ≤ Real.sqrt Real.pi :=
    Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

theorem intervalIntegral_le_integral_Ioi {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hg0 : ∀ u, 0 ≤ g u) (hgi : IntegrableOn g (Set.Ioi 0)) :
    ∫ u in (0 : ℝ)..b, g u ≤ ∫ u in Set.Ioi (0 : ℝ), g u := by
  rw [intervalIntegral.integral_of_le hb]
  exact setIntegral_mono_set hgi (Filter.Eventually.of_forall hg0)
    (Set.Ioc_subset_Ioi_self.eventuallyLE)

theorem sqrt_div_le_mul_gaussR {c K t : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hc : c ≤ K ^ 2) :
    Real.sqrt (c / t) ≤ K * gaussR t := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg hK (gaussR_pos ht).le, ?_⟩
  rw [mul_pow, gaussR_sq ht, mul_one_div]
  exact div_le_div_of_nonneg_right hc ht.le

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

/-- `(2/π)` times the Gaussian integral at the rate `4t` is `(1/(2√π)) t^{−1/2}`. -/
theorem two_div_pi_mul_gauss {t : ℝ} (ht : 0 < t) :
    2 / Real.pi * (Real.sqrt (Real.pi / (4 * t)) / 2) = gaussA * gaussR t := by
  have hpi := Real.pi_pos
  have h4 : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [show (4 : ℝ) * t = 2 ^ 2 * t by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hpi.le, h4]
  unfold gaussA gaussR
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.sqrt Real.pi := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt t := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact Real.sqrt_pos.mpr hpi
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.mpr ht
  have hpp : Real.pi = p ^ 2 := by rw [hp, Real.sq_sqrt hpi.le]
  rw [← hp, ← hs, hpp]
  field_simp

/-- The sine on `[0, π/2]`: between `u/2` and `u`, and `u² − sin² u ≤ u⁴/3`. -/
theorem sin_facts {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.pi / 2) :
    0 ≤ Real.sin u ∧ Real.sin u ≤ u ∧ u / 2 ≤ Real.sin u
      ∧ u ^ 2 - Real.sin u ^ 2 ≤ u ^ 4 / 3 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have hs0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
  have hsu : Real.sin u ≤ u := Real.sin_le hu0
  have hcube := Real.sin_ge_sub_cube hu0
  have hj := Real.mul_le_sin hu0 hu
  have hhalf : u / 2 ≤ Real.sin u := by
    have h2 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) hpi]
      linarith
    have := mul_le_mul_of_nonneg_right h2 hu0
    linarith
  refine ⟨hs0, hsu, hhalf, ?_⟩
  have h1 : (u - Real.sin u) * (u + Real.sin u) ≤ u ^ 3 / 6 * (2 * u) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  nlinarith

/-- The exponential of the squared lattice momentum against the Gaussian, on `[0, π/2]`. -/
theorem exp_neg_four_sin_sq_bounds {t u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u)
    (hu : u ≤ Real.pi / 2) :
    Real.exp (-(4 * t) * u ^ 2) ≤ Real.exp (-(t * (4 * Real.sin u ^ 2)))
      ∧ Real.exp (-(t * (4 * Real.sin u ^ 2)))
        ≤ Real.exp (-(4 * t) * u ^ 2) + 32 / (3 * t) * Real.exp (-(t / 2) * u ^ 2) := by
  obtain ⟨hs0, hsu, hhalf, hquart⟩ := sin_facts hu0 hu
  generalize Real.sin u = s at hs0 hsu hhalf hquart ⊢
  have hss : s ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs0 hsu 2
  have hss4 : u ^ 2 / 4 ≤ s ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ u / 2) hhalf 2
    nlinarith
  have h4t : (0 : ℝ) ≤ 4 * t := by positivity
  constructor
  · apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hss h4t
    linarith
  · have hAB : 4 * t * u ^ 2 - t * (4 * s ^ 2) ≤ 4 * t / 3 * u ^ 4 := by
      have := mul_le_mul_of_nonneg_left hquart h4t
      linarith
    have hAB0 : 0 ≤ 4 * t * u ^ 2 - t * (4 * s ^ 2) := by
      have := mul_le_mul_of_nonneg_left hss h4t
      linarith
    have hE := Real.exp_pos (-(t * (4 * s ^ 2)))
    have hmv : Real.exp (-(t * (4 * s ^ 2))) - Real.exp (-(4 * t) * u ^ 2)
        ≤ (4 * t * u ^ 2 - t * (4 * s ^ 2)) * Real.exp (-(t * (4 * s ^ 2))) := by
      have h1 := Real.add_one_le_exp (-(4 * t * u ^ 2 - t * (4 * s ^ 2)))
      have h2 : Real.exp (-(4 * t) * u ^ 2)
          = Real.exp (-(t * (4 * s ^ 2)))
            * Real.exp (-(4 * t * u ^ 2 - t * (4 * s ^ 2))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2]
      have := mul_le_mul_of_nonneg_left h1 hE.le
      linarith
    have hA : Real.exp (-(t * (4 * s ^ 2))) ≤ Real.exp (-(t * u ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hss4 h4t
      linarith
    have hfac := pow_mul_exp_neg_le_factorial 2 ht (sq_nonneg u)
    have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf2] at hfac
    have hE2 : Real.exp (-(t / 2) * u ^ 2) = Real.exp (-(t / 2 * u ^ 2)) := by
      congr 1
      ring
    rw [hE2]
    have h3 : (4 * t * u ^ 2 - t * (4 * s ^ 2)) * Real.exp (-(t * (4 * s ^ 2)))
        ≤ 4 * t / 3 * u ^ 4 * Real.exp (-(t * u ^ 2)) :=
      mul_le_mul hAB hA hE.le (by positivity)
    have h4 : 4 * t / 3 * u ^ 4 * Real.exp (-(t * u ^ 2))
        ≤ 32 / (3 * t) * Real.exp (-(t / 2 * u ^ 2)) := by
      have e1 : 4 * t / 3 * u ^ 4 * Real.exp (-(t * u ^ 2))
          = 4 * t / 3 * ((u ^ 2) ^ 2 * Real.exp (-(t * u ^ 2))) := by ring
      have e2 : 32 / (3 * t) * Real.exp (-(t / 2 * u ^ 2))
          = 4 * t / 3 * (2 * (2 / t) ^ 2 * Real.exp (-(t / 2 * u ^ 2))) := by
        field_simp
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    linarith

theorem gauss_tail_le {b : ℝ} (hb : 0 < b) :
    ∫ u in Set.Ioi (Real.pi / 2), Real.exp (-(2 * b) * u ^ 2)
      ≤ Real.exp (-(2 * b)) * (Real.sqrt (Real.pi / b) / 2) := by
  have hpi := Real.pi_gt_three
  have h2b : 0 < 2 * b := by positivity
  have hpt : ∀ u ∈ Set.Ioi (Real.pi / 2),
      Real.exp (-(2 * b) * u ^ 2) ≤ Real.exp (-(2 * b)) * Real.exp (-b * u ^ 2) := by
    intro u hu
    have hu' : Real.pi / 2 < u := hu
    have hu2 : 2 ≤ u ^ 2 := by nlinarith
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hu2 hb.le
    linarith
  have hi1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(2 * b) * u ^ 2))
      (Set.Ioi (Real.pi / 2)) :=
    (integrable_exp_neg_mul_sq h2b).integrableOn
  have hi2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(2 * b)) * Real.exp (-b * u ^ 2))
      (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb).const_mul _).integrableOn
  have hsub : Set.Ioi (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (by linarith)
  calc ∫ u in Set.Ioi (Real.pi / 2), Real.exp (-(2 * b) * u ^ 2)
      ≤ ∫ u in Set.Ioi (Real.pi / 2), Real.exp (-(2 * b)) * Real.exp (-b * u ^ 2) :=
        setIntegral_mono_on hi1 (hi2.mono_set hsub) measurableSet_Ioi hpt
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * b)) * Real.exp (-b * u ^ 2) :=
        setIntegral_mono_set hi2 (Filter.Eventually.of_forall fun u ↦ by positivity)
          hsub.eventuallyLE
    _ = Real.exp (-(2 * b)) * (Real.sqrt (Real.pi / b) / 2) := by
        rw [integral_const_mul, integral_gaussian_Ioi]

theorem integral_exp_four_sin_le {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(t * (4 * Real.sin u ^ 2)))
      ≤ Real.sqrt (Real.pi / (4 * t)) / 2
        + 32 / (3 * t) * (Real.sqrt (Real.pi / (t / 2)) / 2) := by
  have hpi := Real.pi_pos
  have h4t : 0 < 4 * t := by positivity
  have ht2 : 0 < t / 2 := by positivity
  have hi1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(4 * t) * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq h4t).integrableOn
  have hi2 : IntegrableOn (fun u : ℝ ↦ 32 / (3 * t) * Real.exp (-(t / 2) * u ^ 2))
      (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq ht2).const_mul _).integrableOn
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(t * (4 * Real.sin u ^ 2)))
      ≤ ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.exp (-(4 * t) * u ^ 2)
          + 32 / (3 * t) * Real.exp (-(t / 2) * u ^ 2)) :=
    intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun u hu ↦ (exp_neg_four_sin_sq_bounds ht hu.1 hu.2).2
  have h2 := intervalIntegral_le_integral_Ioi
    (g := fun u : ℝ ↦ Real.exp (-(4 * t) * u ^ 2)
      + 32 / (3 * t) * Real.exp (-(t / 2) * u ^ 2))
    (b := Real.pi / 2) (by positivity) (fun u ↦ by positivity) (hi1.add hi2)
  have h3 : ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(4 * t) * u ^ 2)
        + 32 / (3 * t) * Real.exp (-(t / 2) * u ^ 2))
      = Real.sqrt (Real.pi / (4 * t)) / 2
        + 32 / (3 * t) * (Real.sqrt (Real.pi / (t / 2)) / 2) := by
    rw [integral_add hi1 hi2, integral_const_mul, integral_gaussian_Ioi,
      integral_gaussian_Ioi]
  linarith

theorem integral_exp_four_sin_ge {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.pi / (4 * t)) / 2
        - Real.exp (-(4 * t)) * (Real.sqrt (Real.pi / (2 * t)) / 2)
      ≤ ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(t * (4 * Real.sin u ^ 2))) := by
  have hpi := Real.pi_pos
  have h4t : 0 < 4 * t := by positivity
  have hgi : IntegrableOn (fun u : ℝ ↦ Real.exp (-(4 * t) * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq h4t).integrableOn
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(4 * t) * u ^ 2)
      ≤ ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(t * (4 * Real.sin u ^ 2))) :=
    intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun u hu ↦ (exp_neg_four_sin_sq_bounds ht hu.1 hu.2).1
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(4 * t) * u ^ 2)
      = (∫ u in Set.Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-(4 * t) * u ^ 2))
        + ∫ u in Set.Ioi (Real.pi / 2), Real.exp (-(4 * t) * u ^ 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hgi.mono_set Set.Ioc_subset_Ioi_self)
      (hgi.mono_set (Set.Ioi_subset_Ioi (by positivity)))
  have htail := gauss_tail_le (b := 2 * t) (by positivity)
  rw [show (2 : ℝ) * (2 * t) = 4 * t by ring] at htail
  rw [integral_gaussian_Ioi] at hsplit
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at h1
  linarith

theorem heatMean_zero_eq (t : ℝ) :
    heatMean 0 t = 2 / Real.pi
      * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(t * (4 * Real.sin u ^ 2))) := by
  unfold heatMean contMean
  simp only [pow_zero, one_mul]

/-- `AH11` (`abs_heatMean_zero_sub_le`). THE GAUSSIAN FORM OF THE CONTINUUM MEAN OF ORDER
ZERO: `|J₀(t) − (1/(2√π)) t^{−1/2}| ≤ 11 t^{−3/2}` at every `t > 0`. -/
theorem abs_heatMean_zero_sub_le {t : ℝ} (ht : 0 < t) :
    |heatMean 0 t - gaussA * gaussR t| ≤ 11 * gaussR t ^ 3 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hr := gaussR_pos ht
  have hr3 := pow_pos hr 3
  have hinv : 1 / t = gaussR t ^ 2 := (gaussR_sq ht).symm
  have hU := integral_exp_four_sin_le ht
  have hL := integral_exp_four_sin_ge ht
  have hmain := two_div_pi_mul_gauss ht
  have hc : 0 < 2 / Real.pi := by positivity
  have hc1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one hpi]
    linarith
  have hc23 : 2 / Real.pi ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hpi (by norm_num)]
    linarith
  have e1 : Real.sqrt (Real.pi / (t / 2)) ≤ 3 * gaussR t := by
    have h : Real.pi / (t / 2) = 2 * Real.pi / t := by
      rw [div_div_eq_mul_div, mul_comm]
    rw [h]
    exact sqrt_div_le_mul_gaussR ht (by norm_num) (by norm_num; linarith)
  have e2 : Real.sqrt (Real.pi / (2 * t)) ≤ 2 * gaussR t := by
    have h : Real.pi / (2 * t) = Real.pi / 2 / t := (div_div _ _ _).symm
    rw [h]
    exact sqrt_div_le_mul_gaussR ht (by norm_num) (by norm_num; linarith)
  have e3 : Real.exp (-(4 * t)) ≤ 1 / 4 * gaussR t ^ 2 := by
    have h := exp_neg_le_inv (x := 4 * t) (by positivity)
    have h' : 1 / (4 * t) = 1 / 4 * (1 / t) := by rw [div_mul_div_comm, one_mul]
    rw [h', hinv] at h
    exact h
  have e4 : 32 / (3 * t) = 32 / 3 * gaussR t ^ 2 := by
    rw [← hinv, div_mul_div_comm, mul_one]
  have hUm := mul_le_mul_of_nonneg_left hU hc.le
  have hLm := mul_le_mul_of_nonneg_left hL hc.le
  rw [mul_add, hmain] at hUm
  rw [mul_sub, hmain] at hLm
  rw [heatMean_zero_eq, abs_le]
  constructor
  · have h1 : 2 / Real.pi * (Real.exp (-(4 * t)) * (Real.sqrt (Real.pi / (2 * t)) / 2))
        ≤ 1 * (1 / 4 * gaussR t ^ 2 * (2 * gaussR t / 2)) := by
      refine mul_le_mul hc1 ?_ (by positivity) (by norm_num)
      refine mul_le_mul e3 ?_ (by positivity) (by positivity)
      linarith
    nlinarith
  · have h1 : 2 / Real.pi * (32 / (3 * t) * (Real.sqrt (Real.pi / (t / 2)) / 2))
        ≤ 2 / 3 * (32 / 3 * gaussR t ^ 2 * (3 * gaussR t / 2)) := by
      rw [e4]
      refine mul_le_mul hc23 ?_ (by positivity) (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    nlinarith

/-! ### The continuum mean of order one -/

/-- The second moment of the Gaussian on the half line. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2)
      = Real.sqrt Real.pi / (4 * (b * Real.sqrt b)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := b) (by norm_num)
    (by norm_num) hb
  simp only [Real.rpow_two] at h
  rw [h]
  have hG : Real.Gamma ((2 + 1) / 2) = Real.sqrt Real.pi / 2 := by
    have e : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
    rw [e, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hb32 : b ^ (-(2 + 1) / 2 : ℝ) = (b * Real.sqrt b)⁻¹ := by
    have e : (-(2 + 1) / 2 : ℝ) = -(1 + 1 / 2) := by norm_num
    rw [e, Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hG, hb32]
  have hbs : 0 < b * Real.sqrt b := mul_pos hb (Real.sqrt_pos.mpr hb)
  field_simp
  norm_num

theorem integrableOn_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-b * u ^ 2)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa only [Real.rpow_two] using h

/-- A difference of two values of `(x + 1/t) e^{−tx}`. -/
theorem add_inv_mul_exp_sub_le {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (x + 1 / t) * Real.exp (-(t * x)) - (y + 1 / t) * Real.exp (-(t * y))
      ≤ t * (y - x) * y * Real.exp (-(t * x)) := by
  have hy0 : 0 ≤ y := hx.trans hxy
  have h1 := Real.add_one_le_exp (-(t * (y - x)))
  have h2 : Real.exp (-(t * y)) = Real.exp (-(t * x)) * Real.exp (-(t * (y - x))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE := Real.exp_pos (-(t * x))
  have hy : 0 ≤ y + 1 / t := by positivity
  have h3 : (y + 1 / t) * (Real.exp (-(t * x)) * (-(t * (y - x)) + 1))
      ≤ (y + 1 / t) * Real.exp (-(t * y)) := by
    rw [h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hE.le) hy
  have hkey : x + 1 / t - (y + 1 / t) * (-(t * (y - x)) + 1) = t * (y - x) * y := by
    field_simp
    ring
  calc (x + 1 / t) * Real.exp (-(t * x)) - (y + 1 / t) * Real.exp (-(t * y))
      ≤ (x + 1 / t) * Real.exp (-(t * x))
          - (y + 1 / t) * (Real.exp (-(t * x)) * (-(t * (y - x)) + 1)) := by linarith
    _ = (x + 1 / t - (y + 1 / t) * (-(t * (y - x)) + 1)) * Real.exp (-(t * x)) := by ring
    _ = t * (y - x) * y * Real.exp (-(t * x)) := by rw [hkey]

/-- The function `(x + 1/t) e^{−tx}` of the squared lattice momentum against its Gaussian
form, on `[0, π/2]`. -/
theorem add_inv_four_sin_sq_bounds {t u : ℝ} (ht : 0 < t) (hu0 : 0 ≤ u)
    (hu : u ≤ Real.pi / 2) :
    4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)
        ≤ (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2)))
      ∧ (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2)))
        ≤ 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)
          + 256 / t ^ 2 * Real.exp (-(t / 2) * u ^ 2) := by
  obtain ⟨hs0, hsu, hhalf, hquart⟩ := sin_facts hu0 hu
  generalize Real.sin u = s at hs0 hsu hhalf hquart ⊢
  have hss : s ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs0 hsu 2
  have hss4 : u ^ 2 / 4 ≤ s ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ u / 2) hhalf 2
    nlinarith
  have hx0 : (0 : ℝ) ≤ 4 * s ^ 2 := by positivity
  have hxy : 4 * s ^ 2 ≤ 4 * u ^ 2 := by linarith
  have eG : 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)
      = (4 * u ^ 2 + 1 / t) * Real.exp (-(t * (4 * u ^ 2))) := by
    have : Real.exp (-(4 * t) * u ^ 2) = Real.exp (-(t * (4 * u ^ 2))) := by
      congr 1
      ring
    rw [this]
    ring
  rw [eG]
  constructor
  · exact antitoneOn_add_inv_mul_exp ht (Set.mem_Ici.mpr hx0)
      (Set.mem_Ici.mpr (hx0.trans hxy)) hxy
  · have h1 := add_inv_mul_exp_sub_le ht hx0 hxy
    have hE := Real.exp_pos (-(t * (4 * s ^ 2)))
    have hA : Real.exp (-(t * (4 * s ^ 2))) ≤ Real.exp (-(t * u ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hss4 (by positivity : (0 : ℝ) ≤ 4 * t)
      linarith
    have hd : 4 * u ^ 2 - 4 * s ^ 2 ≤ 4 / 3 * u ^ 4 := by linarith
    have hd0 : 0 ≤ 4 * u ^ 2 - 4 * s ^ 2 := by linarith
    have h2 : t * (4 * u ^ 2 - 4 * s ^ 2) * (4 * u ^ 2) * Real.exp (-(t * (4 * s ^ 2)))
        ≤ t * (4 / 3 * u ^ 4) * (4 * u ^ 2) * Real.exp (-(t * u ^ 2)) := by
      refine mul_le_mul ?_ hA hE.le (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hd ht.le
    have hfac := pow_mul_exp_neg_le_factorial 3 ht (sq_nonneg u)
    have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf3] at hfac
    have hE2 : Real.exp (-(t / 2) * u ^ 2) = Real.exp (-(t / 2 * u ^ 2)) := by
      congr 1
      ring
    rw [hE2]
    have h3 : t * (4 / 3 * u ^ 4) * (4 * u ^ 2) * Real.exp (-(t * u ^ 2))
        ≤ 256 / t ^ 2 * Real.exp (-(t / 2 * u ^ 2)) := by
      have e1 : t * (4 / 3 * u ^ 4) * (4 * u ^ 2) * Real.exp (-(t * u ^ 2))
          = 16 * t / 3 * ((u ^ 2) ^ 3 * Real.exp (-(t * u ^ 2))) := by ring
      have e2 : 256 / t ^ 2 * Real.exp (-(t / 2 * u ^ 2))
          = 16 * t / 3 * (6 * (2 / t) ^ 3 * Real.exp (-(t / 2 * u ^ 2))) := by
        field_simp
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    linarith

theorem contMean_add_inv_eq (t : ℝ) :
    contMean (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
      = 2 / Real.pi * ∫ u in (0 : ℝ)..(Real.pi / 2),
          (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2))) := rfl

/-- `(2/π)` times the integral of the Gaussian form of `(x + 1/t) e^{−tx}`. -/
theorem two_div_pi_mul_gauss_one {t : ℝ} (ht : 0 < t) :
    2 / Real.pi * (4 * (Real.sqrt Real.pi / (4 * (4 * t * Real.sqrt (4 * t))))
        + 1 / t * (Real.sqrt (Real.pi / (4 * t)) / 2))
      = 3 / 2 * gaussA * gaussR t ^ 3 := by
  have hpi := Real.pi_pos
  have h4 : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [show (4 : ℝ) * t = 2 ^ 2 * t by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_div hpi.le, h4]
  unfold gaussA gaussR
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.sqrt Real.pi := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt t := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact Real.sqrt_pos.mpr hpi
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.mpr ht
  have hpp : Real.pi = p ^ 2 := by rw [hp, Real.sq_sqrt hpi.le]
  have hts : t = s ^ 2 := by rw [hs, Real.sq_sqrt ht.le]
  rw [← hp, ← hs, hpp, hts]
  field_simp
  ring

theorem integral_add_inv_four_sin_le {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..(Real.pi / 2),
        (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2)))
      ≤ 4 * (Real.sqrt Real.pi / (4 * (4 * t * Real.sqrt (4 * t))))
        + 1 / t * (Real.sqrt (Real.pi / (4 * t)) / 2)
        + 256 / t ^ 2 * (Real.sqrt (Real.pi / (t / 2)) / 2) := by
  have hpi := Real.pi_pos
  have h4t : 0 < 4 * t := by positivity
  have ht2 : 0 < t / 2 := by positivity
  have hi1 : IntegrableOn (fun u : ℝ ↦ 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)))
      (Set.Ioi 0) := (integrableOn_sq_mul_exp_neg_mul_sq h4t).const_mul 4
  have hi2 : IntegrableOn (fun u : ℝ ↦ 1 / t * Real.exp (-(4 * t) * u ^ 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq h4t).const_mul _).integrableOn
  have hi3 : IntegrableOn (fun u : ℝ ↦ 256 / t ^ 2 * Real.exp (-(t / 2) * u ^ 2))
      (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq ht2).const_mul _).integrableOn
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2),
        (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2)))
      ≤ ∫ u in (0 : ℝ)..(Real.pi / 2),
          (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)
            + 256 / t ^ 2 * Real.exp (-(t / 2) * u ^ 2)) :=
    intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun u hu ↦ (add_inv_four_sin_sq_bounds ht hu.1 hu.2).2
  have hi12 : IntegrableOn (fun u : ℝ ↦ 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2))
      + 1 / t * Real.exp (-(4 * t) * u ^ 2)) (Set.Ioi 0) := hi1.add hi2
  have h2 := intervalIntegral_le_integral_Ioi
    (g := fun u : ℝ ↦ 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2))
      + 1 / t * Real.exp (-(4 * t) * u ^ 2) + 256 / t ^ 2 * Real.exp (-(t / 2) * u ^ 2))
    (b := Real.pi / 2) (by positivity) (fun u ↦ by positivity) (hi12.add hi3)
  have h3 : ∫ u in Set.Ioi (0 : ℝ),
        (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)
          + 256 / t ^ 2 * Real.exp (-(t / 2) * u ^ 2))
      = 4 * (Real.sqrt Real.pi / (4 * (4 * t * Real.sqrt (4 * t))))
        + 1 / t * (Real.sqrt (Real.pi / (4 * t)) / 2)
        + 256 / t ^ 2 * (Real.sqrt (Real.pi / (t / 2)) / 2) := by
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sq_mul_exp_neg_mul_sq h4t,
      integral_gaussian_Ioi, integral_gaussian_Ioi]
  linarith

theorem integral_add_inv_four_sin_ge {t : ℝ} (ht : 0 < t) :
    4 * (Real.sqrt Real.pi / (4 * (4 * t * Real.sqrt (4 * t))))
        + 1 / t * (Real.sqrt (Real.pi / (4 * t)) / 2)
        - 2 / t * (Real.exp (-(2 * t)) * (Real.sqrt (Real.pi / t) / 2))
      ≤ ∫ u in (0 : ℝ)..(Real.pi / 2),
          (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2))) := by
  have hpi := Real.pi_pos
  have h4t : 0 < 4 * t := by positivity
  have h2t : 0 < 2 * t := by positivity
  have hi1 : IntegrableOn (fun u : ℝ ↦ 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)))
      (Set.Ioi 0) := (integrableOn_sq_mul_exp_neg_mul_sq h4t).const_mul 4
  have hi2 : IntegrableOn (fun u : ℝ ↦ 1 / t * Real.exp (-(4 * t) * u ^ 2)) (Set.Ioi 0) :=
    ((integrable_exp_neg_mul_sq h4t).const_mul _).integrableOn
  have hgi := hi1.add hi2
  have h1 : ∫ u in (0 : ℝ)..(Real.pi / 2),
        (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2))
      ≤ ∫ u in (0 : ℝ)..(Real.pi / 2),
          (4 * Real.sin u ^ 2 + 1 / t) * Real.exp (-(t * (4 * Real.sin u ^ 2))) :=
    intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun u hu ↦ (add_inv_four_sin_sq_bounds ht hu.1 hu.2).1
  have hsub : Set.Ioi (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (by positivity)
  have hsplit : ∫ u in Set.Ioi (0 : ℝ),
        (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2))
      = (∫ u in Set.Ioc (0 : ℝ) (Real.pi / 2),
          (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)))
        + ∫ u in Set.Ioi (Real.pi / 2),
          (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2))
            + 1 / t * Real.exp (-(4 * t) * u ^ 2)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hgi.mono_set Set.Ioc_subset_Ioi_self) (hgi.mono_set hsub)
  have hval : ∫ u in Set.Ioi (0 : ℝ),
        (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2))
      = 4 * (Real.sqrt Real.pi / (4 * (4 * t * Real.sqrt (4 * t))))
        + 1 / t * (Real.sqrt (Real.pi / (4 * t)) / 2) := by
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_sq_mul_exp_neg_mul_sq h4t, integral_gaussian_Ioi]
  have hpt : ∀ u ∈ Set.Ioi (Real.pi / 2),
      4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2)
        ≤ 2 / t * Real.exp (-(2 * t) * u ^ 2) := by
    intro u _
    have h := Real.add_one_le_exp (2 * t * u ^ 2)
    have hE := Real.exp_pos (-(4 * t) * u ^ 2)
    have e1 : Real.exp (-(2 * t) * u ^ 2)
        = Real.exp (2 * t * u ^ 2) * Real.exp (-(4 * t) * u ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : 4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2))
          + 1 / t * Real.exp (-(4 * t) * u ^ 2)
        = 2 / t * ((2 * t * u ^ 2 + 1 / 2) * Real.exp (-(4 * t) * u ^ 2)) := by
      field_simp
      ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hE.le
    have : (0 : ℝ) ≤ 2 * t * u ^ 2 := by positivity
    linarith
  have hi3 : IntegrableOn (fun u : ℝ ↦ 2 / t * Real.exp (-(2 * t) * u ^ 2))
      (Set.Ioi (Real.pi / 2)) :=
    ((integrable_exp_neg_mul_sq h2t).const_mul _).integrableOn
  have htail0 := gauss_tail_le (b := t) ht
  have htail : ∫ u in Set.Ioi (Real.pi / 2),
        (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2))
      ≤ 2 / t * (Real.exp (-(2 * t)) * (Real.sqrt (Real.pi / t) / 2)) := by
    calc ∫ u in Set.Ioi (Real.pi / 2),
          (4 * (u ^ 2 * Real.exp (-(4 * t) * u ^ 2)) + 1 / t * Real.exp (-(4 * t) * u ^ 2))
        ≤ ∫ u in Set.Ioi (Real.pi / 2), 2 / t * Real.exp (-(2 * t) * u ^ 2) :=
          setIntegral_mono_on (hgi.mono_set hsub) hi3 measurableSet_Ioi hpt
      _ = 2 / t * ∫ u in Set.Ioi (Real.pi / 2), Real.exp (-(2 * t) * u ^ 2) := by
          rw [integral_const_mul]
      _ ≤ 2 / t * (Real.exp (-(2 * t)) * (Real.sqrt (Real.pi / t) / 2)) :=
          mul_le_mul_of_nonneg_left htail0 (by positivity)
  rw [hval] at hsplit
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at h1
  linarith

/-- The continuum mean of `(x + 1/t) e^{−tx}` against its Gaussian form. -/
theorem abs_contMean_add_inv_sub_le {t : ℝ} (ht : 0 < t) :
    |contMean (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))) - 3 / 2 * gaussA * gaussR t ^ 3|
      ≤ 256 * gaussR t ^ 5 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hr := gaussR_pos ht
  have hr5 := pow_pos hr 5
  have hinv : 1 / t = gaussR t ^ 2 := (gaussR_sq ht).symm
  have hU := integral_add_inv_four_sin_le ht
  have hL := integral_add_inv_four_sin_ge ht
  have hmain := two_div_pi_mul_gauss_one ht
  have hc : 0 < 2 / Real.pi := by positivity
  have hc1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one hpi]
    linarith
  have hc23 : 2 / Real.pi ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hpi (by norm_num)]
    linarith
  have e1 : Real.sqrt (Real.pi / (t / 2)) ≤ 3 * gaussR t := by
    have h : Real.pi / (t / 2) = 2 * Real.pi / t := by
      rw [div_div_eq_mul_div, mul_comm]
    rw [h]
    exact sqrt_div_le_mul_gaussR ht (by norm_num) (by norm_num; linarith)
  have e2 : Real.sqrt (Real.pi / t) ≤ 2 * gaussR t :=
    sqrt_div_le_mul_gaussR ht (by norm_num) (by norm_num; linarith)
  have e3 : Real.exp (-(2 * t)) ≤ 1 / 2 * gaussR t ^ 2 := by
    have h := exp_neg_le_inv (x := 2 * t) (by positivity)
    have h' : 1 / (2 * t) = 1 / 2 * (1 / t) := by rw [div_mul_div_comm, one_mul]
    rw [h', hinv] at h
    exact h
  have e4 : 256 / t ^ 2 = 256 * gaussR t ^ 4 := by
    rw [show gaussR t ^ 4 = (gaussR t ^ 2) ^ 2 by ring, ← hinv, div_pow, one_pow, mul_one_div]
  have e5 : 2 / t = 2 * gaussR t ^ 2 := by
    rw [← hinv, mul_one_div]
  have hUm := mul_le_mul_of_nonneg_left hU hc.le
  have hLm := mul_le_mul_of_nonneg_left hL hc.le
  rw [mul_add, hmain] at hUm
  rw [mul_sub, hmain] at hLm
  rw [contMean_add_inv_eq, abs_le]
  constructor
  · have h1 : 2 / Real.pi * (2 / t * (Real.exp (-(2 * t)) * (Real.sqrt (Real.pi / t) / 2)))
        ≤ 1 * (2 * gaussR t ^ 2 * (1 / 2 * gaussR t ^ 2 * (2 * gaussR t / 2))) := by
      rw [e5]
      refine mul_le_mul hc1 ?_ (by positivity) (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul e3 ?_ (by positivity) (by positivity)
      linarith
    nlinarith
  · have h1 : 2 / Real.pi * (256 / t ^ 2 * (Real.sqrt (Real.pi / (t / 2)) / 2))
        ≤ 2 / 3 * (256 * gaussR t ^ 4 * (3 * gaussR t / 2)) := by
      rw [e4]
      refine mul_le_mul hc23 ?_ (by positivity) (by norm_num)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    nlinarith

theorem heatMean_one_eq (t : ℝ) :
    heatMean 1 t = contMean (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
      - 1 / t * heatMean 0 t := by
  have hc := contMean_sub_const_mul (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x)))
    (fun x : ℝ ↦ Real.exp (-(t * x))) (1 / t) (by fun_prop) (by fun_prop)
  have e3 : heatMean 1 t = contMean (fun x : ℝ ↦ (x + 1 / t) * Real.exp (-(t * x))
      - 1 / t * Real.exp (-(t * x))) :=
    contMean_congr fun x ↦ by ring
  have e0 : heatMean 0 t = contMean (fun x : ℝ ↦ Real.exp (-(t * x))) :=
    contMean_congr fun x ↦ by rw [pow_zero, one_mul]
  rw [e3, hc, e0]

/-- `AH11` (`abs_heatMean_one_sub_le`). THE GAUSSIAN FORM OF THE CONTINUUM MEAN OF ORDER ONE:
`|J₁(t) − (1/(4√π)) t^{−3/2}| ≤ 267 t^{−5/2}` at every `t > 0`. -/
theorem abs_heatMean_one_sub_le {t : ℝ} (ht : 0 < t) :
    |heatMean 1 t - gaussA / 2 * gaussR t ^ 3| ≤ 267 * gaussR t ^ 5 := by
  have hr := gaussR_pos ht
  have hinv : 1 / t = gaussR t ^ 2 := (gaussR_sq ht).symm
  have h0 := abs_le.mp (abs_heatMean_zero_sub_le ht)
  have h1 := abs_le.mp (abs_contMean_add_inv_sub_le ht)
  have hw : 0 ≤ 1 / t := by positivity
  have m0l := mul_le_mul_of_nonneg_left h0.1 hw
  have m0u := mul_le_mul_of_nonneg_left h0.2 hw
  have e1 : 1 / t * (gaussA * gaussR t) = gaussA * gaussR t ^ 3 := by
    rw [hinv]
    ring
  have e3 : 1 / t * (11 * gaussR t ^ 3) = 11 * gaussR t ^ 5 := by
    rw [hinv]
    ring
  rw [heatMean_one_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-! ### The integrand at the continuum means against the logarithm's density -/

/-- The coefficient of the logarithm in the scale of the heat sums: `(88/3) (1/(2√π))⁴`. -/
noncomputable def gaussC : ℝ := 88 / 3 * gaussA ^ 4

theorem gaussC_eq : gaussC = 11 / (6 * Real.pi ^ 2) := by
  unfold gaussC gaussA
  have hpi := Real.pi_pos
  have hp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have h4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    rw [show Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 by ring, hp]
  rw [div_pow, one_pow, mul_pow, h4]
  field_simp
  ring

/-- `AH12` (`abs_freeQinf_add_le`). THE INTEGRAND AT THE CONTINUUM MEANS: at every time
`t ≥ 1`, `|Q_∞(t) + (11/(6π²))/t| ≤ 21000/t²`. -/
theorem abs_freeQinf_add_le {t : ℝ} (ht1 : 1 ≤ t) :
    |freeQinf t + gaussC * gaussR t ^ 2| ≤ 21000 * gaussR t ^ 4 := by
  have ht : 0 < t := by linarith
  have hA := gaussA_pos
  have hA2 := gaussA_le_half
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = gaussR t := ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]
    exact gaussR_pos ht
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact gaussR_le_one ht1
  have htr : t * r ^ 2 = 1 := by
    rw [hrdef]
    exact mul_gaussR_sq ht
  obtain ⟨M0, M1, M2⟩ := heatMean_le_gaussR ht
  have d0 := abs_heatMean_zero_sub_le ht
  have d1 := abs_heatMean_one_sub_le ht
  rw [← hrdef] at M0 M1 M2 d0 d1
  have p0 := heatMean_nonneg 0 t
  have p1 := heatMean_nonneg 1 t
  have p2 := heatMean_nonneg 2 t
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hr4 : 0 < r ^ 4 := pow_pos hr 4
  have a0 : |gaussA * r| ≤ r := by
    refine abs_le_of_nonneg_of_le (by positivity) ?_
    nlinarith
  have a1 : |gaussA / 2 * r ^ 3| ≤ 3 * r ^ 3 := by
    refine abs_le_of_nonneg_of_le (by positivity) ?_
    nlinarith
  have i1 := scale_mono3 htr (r ^ 4)
  have i2 := scale_mono3 htr (r ^ 6)
  have i3 := scale_mono htr (r ^ 4)
  have i4 := scale_mono htr (r ^ 6)
  have ia := scale_mono3 htr (r ^ 2)
  have ib := scale_mono htr (r ^ 2)
  have hr64 : r ^ 6 ≤ r ^ 4 := by
    have h2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have := mul_le_mul_of_nonneg_left h2 hr4.le
    nlinarith
  have L := abs_le.mp ((abs_freeLead_sub_le ht.le (abs_le_of_nonneg_of_le p0 M0) a0
    (abs_le_of_nonneg_of_le p1 M1) a1 d0 d1).trans
    (le_of_eq (show _ = 20608 * r ^ 4 by linear_combination 19200 * i1 + 1408 * i3)))
  have R := abs_le.mp ((abs_freeRest_le ht.le (abs_le_of_nonneg_of_le p0 M0)
    (abs_le_of_nonneg_of_le p1 M1) (abs_le_of_nonneg_of_le p2 M2)).trans
    (le_of_eq (show _ = 244 * r ^ 4 + 114 * r ^ 6 by
      linear_combination 96 * i2 + 192 * i1 + 48 * i3 + 18 * i4)))
  have hlead : freeLead (gaussA * r) (gaussA / 2 * r ^ 3) t = -(gaussC * r ^ 2) := by
    unfold freeLead gaussC
    linear_combination (8 / 3 * gaussA ^ 4) * ia - (32 * gaussA ^ 4) * ib
  have e : freeQinf t + gaussC * r ^ 2
      = (freeLead (heatMean 0 t) (heatMean 1 t) t
          - freeLead (gaussA * r) (gaussA / 2 * r ^ 3) t)
        + freeRest (heatMean 0 t) (heatMean 1 t) (heatMean 2 t) t := by
    unfold freeQinf
    rw [freeP_eq_lead_add_rest, hlead]
    ring
  rw [← hrdef, e, abs_le]
  constructor <;> linarith [L.1, L.2, R.1, R.2]


/-! ### The doubling law of the term without the background -/

theorem integrableOn_freeQ (N : ℕ) (hN : 0 < N) :
    IntegrableOn (fun t ↦ freeQ N t) (Set.Ioi 0) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have I4 : ∀ a b c q, Integrable (fun t ↦ freeG N q a b c t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := fun a b c q ↦ integrableOn_freeG N hN q a b c
  have I3 : ∀ a b c, Integrable (fun t ↦ ∑ q ∈ Finset.range N, freeG N q a b c t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun a b c ↦ integrable_finsetSum _ fun q _ ↦ I4 a b c q
  have I2 : ∀ a b, Integrable (fun t ↦ ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
      freeG N q a b c t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun a b ↦ integrable_finsetSum _ fun c _ ↦ I3 a b c
  have I1 : ∀ a, Integrable (fun t ↦ ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
      ∑ q ∈ Finset.range N, freeG N q a b c t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun a ↦ integrable_finsetSum _ fun b _ ↦ I2 a b
  have I0 : Integrable (fun t ↦ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N, freeG N q a b c t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_finsetSum _ fun a _ ↦ I1 a
  have hfun : (fun t ↦ freeQ N t) = fun t ↦ (1 / (4 * (N : ℝ) ^ 4))
      * ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
          ∑ q ∈ Finset.range N, freeG N q a b c t := by
    funext t
    rw [sum_freeG N hN t]
    field_simp
  rw [hfun]
  exact I0.const_mul _

/-- An integral over a half line, split at a point. -/
theorem integral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioi a)) :
    ∫ t in Set.Ioi a, f t = (∫ t in a..b, f t) + ∫ t in Set.Ioi b, f t := by
  rw [intervalIntegral.integral_of_le hab,
    ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hab)),
    Set.Ioc_union_Ioi_eq_Ioi hab]

/-- `AH13` (`abs_freeT_doubling_le`). THE DOUBLING LAW OF THE TERM WITHOUT THE BACKGROUND, with
a cut-off time `a ≥ 1`: at every `M ≥ 1`,
`|freeT (4M) − freeT (2M) + (11/(6π²)) log 4| ≤ 18600 a/M + 69400/a`. -/
theorem abs_freeT_doubling_le (M : ℕ) (hM : 1 ≤ M) {a : ℝ} (ha : 1 ≤ a) :
    |freeT (2 * (2 * M)) - freeT (2 * M) + gaussC * Real.log 4|
      ≤ 18600 * a / M + 69400 / a := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ha0 : 0 < a := by linarith
  have h4a : a ≤ 4 * a := by linarith
  have h2M : 0 < 2 * M := by omega
  have h4M : 0 < 2 * (2 * M) := by omega
  have hI2 := integrableOn_freeQ (2 * M) h2M
  have hI4 := integrableOn_freeQ (2 * (2 * M)) h4M
  have hI2a : IntegrableOn (fun t ↦ freeQ (2 * M) t) (Set.Ioi a) :=
    hI2.mono_set (Set.Ioi_subset_Ioi ha0.le)
  have hI4a : IntegrableOn (fun t ↦ freeQ (2 * (2 * M)) t) (Set.Ioi a) :=
    hI4.mono_set (Set.Ioi_subset_Ioi ha0.le)
  -- the splits of the two integrals
  have s2 : freeT (2 * M) = (∫ t in (0 : ℝ)..a, freeQ (2 * M) t)
      + ∫ t in Set.Ioi a, freeQ (2 * M) t := by
    rw [freeT_eq_integral (2 * M) h2M]
    exact integral_Ioi_split ha0.le hI2
  have s4 : freeT (2 * (2 * M)) = (∫ t in (0 : ℝ)..a, freeQ (2 * (2 * M)) t)
      + ((∫ t in a..(4 * a), freeQ (2 * (2 * M)) t)
        + ∫ t in Set.Ioi (4 * a), freeQ (2 * (2 * M)) t) := by
    rw [freeT_eq_integral (2 * (2 * M)) h4M, integral_Ioi_split ha0.le hI4,
      integral_Ioi_split h4a hI4a]
  -- the change of the time by the factor four
  have hsub : ∫ t in Set.Ioi (4 * a), freeQ (2 * (2 * M)) t
      = ∫ t in Set.Ioi a, 4 * freeQ (2 * (2 * M)) (4 * t) := by
    have h : ∫ t in Set.Ioi a, freeQ (2 * (2 * M)) (4 * t)
        = (4 : ℝ)⁻¹ • ∫ t in Set.Ioi (4 * a), freeQ (2 * (2 * M)) t :=
      integral_comp_mul_left_Ioi (fun t ↦ freeQ (2 * (2 * M)) t) a (by norm_num)
    rw [integral_const_mul, h, smul_eq_mul]
    ring
  have hI4s : IntegrableOn (fun t ↦ 4 * freeQ (2 * (2 * M)) (4 * t)) (Set.Ioi a) :=
    ((integrableOn_Ioi_comp_mul_left_iff (fun t ↦ freeQ (2 * (2 * M)) t) a
      (by norm_num : (0 : ℝ) < 4)).mpr
      (hI4.mono_set (Set.Ioi_subset_Ioi (by positivity)))).const_mul 4
  have hdiff : (∫ t in Set.Ioi a, freeQ (2 * M) t)
      - ∫ t in Set.Ioi a, 4 * freeQ (2 * (2 * M)) (4 * t)
      = ∫ t in Set.Ioi a, (freeQ (2 * M) t - 4 * freeQ (2 * (2 * M)) (4 * t)) :=
    (integral_sub hI2a hI4s).symm
  -- the integrals over bounded intervals
  have j2 : IntervalIntegrable (fun t ↦ freeQ (2 * M) t) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mpr
      (hI2.mono_set Set.Ioc_subset_Ioi_self)
  have j4 : IntervalIntegrable (fun t ↦ freeQ (2 * (2 * M)) t) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mpr
      (hI4.mono_set Set.Ioc_subset_Ioi_self)
  have j4' : IntervalIntegrable (fun t ↦ freeQ (2 * (2 * M)) t) volume a (4 * a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h4a).mpr
      (hI4a.mono_set Set.Ioc_subset_Ioi_self)
  have jd : IntervalIntegrable (fun t : ℝ ↦ gaussC * (1 / t)) volume a (4 * a) := by
    refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id
      fun t ht ↦ ?_)).intervalIntegrable
    rw [Set.uIcc_of_le h4a] at ht
    exact (lt_of_lt_of_le ha0 ht.1).ne'
  have hlog : ∫ t in a..(4 * a), gaussC * (1 / t) = gaussC * Real.log 4 := by
    have e : 4 * a / a = 4 := by field_simp
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ha0 (by positivity), e]
  have A1 : (∫ t in (0 : ℝ)..a, freeQ (2 * (2 * M)) t)
      - ∫ t in (0 : ℝ)..a, freeQ (2 * M) t
      = ∫ t in (0 : ℝ)..a, (freeQ (2 * (2 * M)) t - freeQ (2 * M) t) :=
    (intervalIntegral.integral_sub j4 j2).symm
  have A2 : (∫ t in a..(4 * a), freeQ (2 * (2 * M)) t) + gaussC * Real.log 4
      = ∫ t in a..(4 * a), (freeQ (2 * (2 * M)) t + gaussC * (1 / t)) := by
    rw [← hlog]
    exact (intervalIntegral.integral_add j4' jd).symm
  have e6200 : (6200 : ℝ) / ((2 * M : ℕ) : ℝ) = 3100 / M := by
    push_cast
    rw [← div_div]
    norm_num
  -- the three bounds
  have B1 : |∫ t in (0 : ℝ)..a, (freeQ (2 * (2 * M)) t - freeQ (2 * M) t)|
      ≤ 9300 / M * a := by
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) a,
        ‖freeQ (2 * (2 * M)) t - freeQ (2 * M) t‖ ≤ 9300 / (M : ℝ) := by
      intro t ht
      rw [Set.uIoc_of_le ha0.le] at ht
      have h1 := abs_le.mp (abs_freeQ_sub_freeQinf_le (2 * M) (by omega) ht.1)
      have h2 := abs_le.mp (abs_freeQ_sub_freeQinf_le M hM ht.1)
      rw [e6200] at h1
      have e2 : (9300 : ℝ) / M = 3100 / M + 6200 / M := by ring
      rw [Real.norm_eq_abs, abs_le, e2]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha0] at h
    exact h
  have B2 : |∫ t in a..(4 * a), (freeQ (2 * (2 * M)) t + gaussC * (1 / t))|
      ≤ (3100 / M + 21000 / a ^ 2) * (3 * a) := by
    have hpt : ∀ t ∈ Set.uIoc a (4 * a),
        ‖freeQ (2 * (2 * M)) t + gaussC * (1 / t)‖ ≤ 3100 / (M : ℝ) + 21000 / a ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le h4a] at ht
      have hat : a ≤ t := ht.1.le
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have h1 := abs_le.mp (abs_freeQ_sub_freeQinf_le (2 * M) (by omega) ht0)
      have h2 := abs_le.mp (abs_freeQinf_add_le ht1)
      rw [e6200] at h1
      rw [gaussR_sq ht0] at h2
      have e4 : gaussR t ^ 4 ≤ 1 / a ^ 2 := by
        rw [show gaussR t ^ 4 = (gaussR t ^ 2) ^ 2 by ring, gaussR_sq ht0, div_pow, one_pow]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha0.le hat 2)
      have e5 : 21000 * gaussR t ^ 4 ≤ 21000 / a ^ 2 := by
        have := mul_le_mul_of_nonneg_left e4 (by norm_num : (0 : ℝ) ≤ 21000)
        rw [mul_one_div] at this
        exact this
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, show 4 * a - a = 3 * a by ring,
      abs_of_pos (show (0 : ℝ) < 3 * a by positivity)] at h
    exact h
  have B3 : |∫ t in Set.Ioi a, (freeQ (2 * M) t - 4 * freeQ (2 * (2 * M)) (4 * t))|
      ≤ 6400 / a := by
    have hg : IntegrableOn (fun t : ℝ ↦ 6400 * t ^ (-2 : ℝ)) (Set.Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha0).const_mul 6400
    have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioi a)),
        ‖freeQ (2 * M) t - 4 * freeQ (2 * (2 * M)) (4 * t)‖ ≤ 6400 * t ^ (-2 : ℝ) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht ↦ ?_)
      have hat : a < t := ht
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have h := abs_freeQ_sub_four_mul_freeQ_le (2 * M) (by omega) ht1
      have e : gaussR t ^ 4 = t ^ (-2 : ℝ) := by
        rw [show gaussR t ^ 4 = (gaussR t ^ 2) ^ 2 by ring, gaussR_sq ht0, Real.rpow_neg ht0.le,
          Real.rpow_two, div_pow, one_pow, one_div]
      rw [e] at h
      rw [Real.norm_eq_abs]
      exact h
    have h := norm_integral_le_of_norm_le hg hpt
    rw [Real.norm_eq_abs, integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha0] at h
    have e : (6400 : ℝ) * (-a ^ (-2 + 1 : ℝ) / (-2 + 1)) = 6400 / a := by
      have h1 : (-2 + 1 : ℝ) = -1 := by norm_num
      rw [h1, Real.rpow_neg_one]
      field_simp
    rw [e] at h
    exact h
  -- the assembly
  have key : freeT (2 * (2 * M)) - freeT (2 * M) + gaussC * Real.log 4
      = (∫ t in (0 : ℝ)..a, (freeQ (2 * (2 * M)) t - freeQ (2 * M) t))
        + (∫ t in a..(4 * a), (freeQ (2 * (2 * M)) t + gaussC * (1 / t)))
        - ∫ t in Set.Ioi a, (freeQ (2 * M) t - 4 * freeQ (2 * (2 * M)) (4 * t)) := by
    rw [s4, s2, hsub, ← A1, ← A2, ← hdiff]
    ring
  have ebound : 18600 * a / M + 69400 / a
      = 9300 / M * a + (3100 / M + 21000 / a ^ 2) * (3 * a) + 6400 / a := by
    field_simp
    ring
  have b1 := abs_le.mp B1
  have b2 := abs_le.mp B2
  have b3 := abs_le.mp B3
  rw [key, ebound, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- `AH13` (`abs_freeT_doubling_sqrt_le`). THE DOUBLING LAW OF THE TERM WITHOUT THE
BACKGROUND: at every `M ≥ 1`,
`|freeT (4M) − freeT (2M) + (11/(3π²)) log 2| ≤ 88000/√M`. -/
theorem abs_freeT_doubling_sqrt_le (M : ℕ) (hM : 1 ≤ M) :
    |freeT (2 * (2 * M)) - freeT (2 * M) + 11 / (3 * Real.pi ^ 2) * Real.log 2|
      ≤ 88000 / Real.sqrt M := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM'
  have hs0 : 0 < Real.sqrt M := by linarith
  have h := abs_freeT_doubling_le M hM hs1
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hpi := Real.pi_pos
  have e1 : gaussC * Real.log 4 = 11 / (3 * Real.pi ^ 2) * Real.log 2 := by
    rw [gaussC_eq, hlog]
    ring
  have hMs : (M : ℝ) = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (by linarith)).symm
  have e2 : 18600 * Real.sqrt M / M + 69400 / Real.sqrt M = 88000 / Real.sqrt M := by
    have : 18600 * Real.sqrt M / M = 18600 / Real.sqrt M := by
      rw [div_eq_div_iff (lt_of_lt_of_le one_pos hM').ne' hs0.ne']
      rw [mul_assoc, ← hMs]
    rw [this]
    ring
  rw [e1, e2] at h
  exact h

/-- `AH13` (`summable_freeT_doubling`). Along the dyadic sides the doubling differences of
the term without the background, corrected by `(11/(3π²)) log 2`, are absolutely summable. -/
theorem summable_freeT_doubling :
    Summable fun k : ℕ ↦
      |freeT (2 ^ (k + 2)) - freeT (2 ^ (k + 1)) + 11 / (3 * Real.pi ^ 2) * Real.log 2| := by
  have hgeo : Summable fun k : ℕ ↦ 88000 * (3 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 88000
  refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ ?_) hgeo
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h := abs_freeT_doubling_sqrt_le (2 ^ k) hk
  have e1 : 2 * (2 * 2 ^ k) = 2 ^ (k + 2) := by ring
  have e2 : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
  rw [e1, e2] at h
  refine h.trans ?_
  have hs : (4 / 3 : ℝ) ^ k ≤ Real.sqrt ((2 ^ k : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ k := by positivity
  calc 88000 / Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ 88000 / (4 / 3 : ℝ) ^ k :=
        div_le_div_of_nonneg_left (by norm_num) hpos hs
    _ = 88000 * (3 / 4 : ℝ) ^ k := by
        rw [div_eq_mul_inv, ← inv_pow]
        norm_num

/-- `AH13` (`exists_tendsto_freeT_add_log`). THE TERM WITHOUT THE BACKGROUND CARRIES THE
LOGARITHM: along the dyadic sides `freeT (2^(k+1)) + (11/(3π²)) log 2^(k+1)` converges. -/
theorem exists_tendsto_freeT_add_log :
    ∃ B : ℝ, Filter.Tendsto
      (fun k : ℕ ↦ freeT (2 ^ (k + 1))
        + 11 / (3 * Real.pi ^ 2) * (((k + 1 : ℕ) : ℝ) * Real.log 2))
      Filter.atTop (nhds B) := by
  have hsum := summable_freeT_doubling
  have hcauchy : CauchySeq fun k : ℕ ↦ freeT (2 ^ (k + 1))
      + 11 / (3 * Real.pi ^ 2) * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
    refine cauchySeq_of_summable_dist (hsum.congr fun k ↦ ?_)
    rw [Real.dist_eq, abs_sub_comm]
    congr 1
    change freeT (2 ^ (k + 2)) - freeT (2 ^ (k + 1)) + 11 / (3 * Real.pi ^ 2) * Real.log 2
      = freeT (2 ^ (k + 1 + 1))
          + 11 / (3 * Real.pi ^ 2) * (((k + 1 + 1 : ℕ) : ℝ) * Real.log 2)
        - (freeT (2 ^ (k + 1)) + 11 / (3 * Real.pi ^ 2) * (((k + 1 : ℕ) : ℝ) * Real.log 2))
    have e : k + 1 + 1 = k + 2 := rfl
    rw [e]
    push_cast
    ring
  exact cauchySeq_tendsto_of_complete hcauchy


/-! ### The box of the side `2M` inside the box of the side `4M` -/

/-- The index of the side `4M` whose angle is half the angle of the index `n` of the side
`2M`, up to a turn. -/
def iotaIdx (M n : ℕ) : ℕ := if n < M then n else n + 2 * M

theorem iotaIdx_of_lt {M n : ℕ} (h : n < M) : iotaIdx M n = n := by
  unfold iotaIdx
  simp [h]

theorem iotaIdx_add (M n : ℕ) : iotaIdx M (M + n) = 3 * M + n := by
  unfold iotaIdx
  split_ifs <;> omega

theorem sum_range_two_mul_iota (M : ℕ) (G : ℕ → ℝ) :
    ∑ n ∈ Finset.range (2 * M), G (iotaIdx M n)
      = ∑ n ∈ Finset.range M, G n + ∑ n ∈ Finset.range M, G (3 * M + n) := by
  have e : 2 * M = M + M := by ring
  rw [e, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun n hn ↦ by rw [iotaIdx_of_lt (Finset.mem_range.mp hn)]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [iotaIdx_add]

/-- A sum over the indices of the side `4M`: the indices matched with the side `2M`, and the
middle block `[M, 3M)`. -/
theorem sum_range_four_mul_split (M : ℕ) (G : ℕ → ℝ) :
    ∑ n ∈ Finset.range (4 * M), G n
      = ∑ n ∈ Finset.range (2 * M), G (iotaIdx M n)
        + ∑ n ∈ Finset.range (2 * M), G (M + n) := by
  rw [sum_range_two_mul_iota]
  have e4 : 4 * M = M + 2 * M + M := by ring
  rw [e4, Finset.sum_range_add, Finset.sum_range_add]
  have e3 : ∀ n, M + 2 * M + n = 3 * M + n := fun n ↦ by ring
  simp only [e3]
  ring

theorem sum_iota_le (M : ℕ) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    ∑ n ∈ Finset.range (2 * M), G (iotaIdx M n) ≤ ∑ n ∈ Finset.range (4 * M), G n := by
  rw [sum_range_four_mul_split]
  have := Finset.sum_nonneg fun n (_ : n ∈ Finset.range (2 * M)) ↦ hG (M + n)
  linarith

theorem sum_mid_le (M : ℕ) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    ∑ n ∈ Finset.range (2 * M), G (M + n) ≤ ∑ n ∈ Finset.range (4 * M), G n := by
  rw [sum_range_four_mul_split]
  have := Finset.sum_nonneg fun n (_ : n ∈ Finset.range (2 * M)) ↦ hG (iotaIdx M n)
  linarith

/-- One level of the comparison of the two boxes. -/
theorem abs_sum_four_mul_sub_iota_le (M : ℕ) (A H : ℕ → ℝ) (hH : ∀ n, 0 ≤ H n)
    (hmid : ∀ n, n < 2 * M → |A (M + n)| ≤ H (M + n)) :
    |∑ n ∈ Finset.range (4 * M), A n - ∑ n ∈ Finset.range (2 * M), A (iotaIdx M n)|
      ≤ ∑ n ∈ Finset.range (4 * M), H n := by
  rw [sum_range_four_mul_split M A, add_sub_cancel_left]
  calc |∑ n ∈ Finset.range (2 * M), A (M + n)|
      ≤ ∑ n ∈ Finset.range (2 * M), |A (M + n)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (2 * M), H (M + n) :=
        Finset.sum_le_sum fun n hn ↦ hmid n (Finset.mem_range.mp hn)
    _ ≤ ∑ n ∈ Finset.range (4 * M), H n := sum_mid_le M H hH

theorem abs_sum_le_of_abs_le {s : Finset ℕ} {F K : ℕ → ℝ} (h : ∀ x, |F x| ≤ K x) :
    |∑ x ∈ s, F x| ≤ ∑ x ∈ s, K x :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ h x)

/-- THE BOX SPLIT. A function on the box of the side `4M`, bounded by `h ≥ 0` wherever one of
its four indices is in the middle block `[M, 3M)`: its sum over the box differs from its sum
over the image of the box of the side `2M` by at most four times the sum of `h`. -/
theorem abs_boxSum_four_mul_sub_le (M : ℕ) (g h : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hh : ∀ q a b c, 0 ≤ h q a b c)
    (hq : ∀ n, n < 2 * M → ∀ a b c, |g (M + n) a b c| ≤ h (M + n) a b c)
    (ha : ∀ n, n < 2 * M → ∀ q b c, |g q (M + n) b c| ≤ h q (M + n) b c)
    (hb : ∀ n, n < 2 * M → ∀ q a c, |g q a (M + n) c| ≤ h q a (M + n) c)
    (hc : ∀ n, n < 2 * M → ∀ q a b, |g q a b (M + n)| ≤ h q a b (M + n)) :
    |boxSum (4 * M) g
        - boxSum (2 * M) (fun q a b c ↦
            g (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))|
      ≤ 4 * boxSum (4 * M) h := by
  have hH0 : ∀ a b c, 0 ≤ ∑ q ∈ Finset.range (4 * M), h q a b c :=
    fun a b c ↦ Finset.sum_nonneg fun q _ ↦ hh q a b c
  have hH1 : ∀ a b, 0 ≤ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), h q a b c :=
    fun a b ↦ Finset.sum_nonneg fun c _ ↦ hH0 a b c
  have hH2 : ∀ a, 0 ≤ ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
      ∑ q ∈ Finset.range (4 * M), h q a b c :=
    fun a ↦ Finset.sum_nonneg fun b _ ↦ hH1 a b
  -- the four hybrid sums
  have d1 : |boxSum (4 * M) g
      - ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
          ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) b c| ≤ boxSum (4 * M) h := by
    unfold boxSum
    refine abs_sum_four_mul_sub_iota_le M
      (fun a ↦ ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
        ∑ q ∈ Finset.range (4 * M), g q a b c)
      (fun a ↦ ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
        ∑ q ∈ Finset.range (4 * M), h q a b c) hH2 fun n hn ↦ ?_
    exact abs_sum_le_of_abs_le fun b ↦ abs_sum_le_of_abs_le fun c ↦
      abs_sum_le_of_abs_le fun q ↦ ha n hn q b c
  have d2 : |(∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (4 * M),
        ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) b c)
      - ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
          ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) (iotaIdx M b) c|
      ≤ boxSum (4 * M) h := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ a ∈ Finset.range (2 * M),
          ((∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
              ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) b c)
            - ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
              ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) (iotaIdx M b) c)|
        ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (4 * M),
            ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
              h q (iotaIdx M a) b c :=
          abs_sum_le_of_abs_le fun a ↦ abs_sum_four_mul_sub_iota_le M
            (fun b ↦ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) b c)
            (fun b ↦ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M a) b c)
            (fun b ↦ hH1 (iotaIdx M a) b)
            fun n hn ↦ abs_sum_le_of_abs_le fun c ↦ abs_sum_le_of_abs_le fun q ↦
              hb n hn q (iotaIdx M a) c
      _ ≤ boxSum (4 * M) h := sum_iota_le M _ hH2
  have d3 : |(∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
        ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
          g q (iotaIdx M a) (iotaIdx M b) c)
      - ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
          ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)|
      ≤ boxSum (4 * M) h := by
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    calc |∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
          ((∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
              g q (iotaIdx M a) (iotaIdx M b) c)
            - ∑ c ∈ Finset.range (2 * M), ∑ q ∈ Finset.range (4 * M),
              g q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))|
        ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
            ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
              h q (iotaIdx M a) (iotaIdx M b) c :=
          abs_sum_le_of_abs_le fun a ↦ abs_sum_le_of_abs_le fun b ↦
            abs_sum_four_mul_sub_iota_le M
              (fun c ↦ ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) (iotaIdx M b) c)
              (fun c ↦ ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M a) (iotaIdx M b) c)
              (fun c ↦ hH0 (iotaIdx M a) (iotaIdx M b) c)
              fun n hn ↦ abs_sum_le_of_abs_le fun q ↦
                hc n hn q (iotaIdx M a) (iotaIdx M b)
      _ ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (4 * M),
            ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
              h q (iotaIdx M a) b c :=
          Finset.sum_le_sum fun a _ ↦ sum_iota_le M _ fun b ↦ hH1 (iotaIdx M a) b
      _ ≤ boxSum (4 * M) h := sum_iota_le M _ hH2
  have d4 : |(∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
        ∑ c ∈ Finset.range (2 * M), ∑ q ∈ Finset.range (4 * M),
          g q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
      - boxSum (2 * M) (fun q a b c ↦
          g (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))|
      ≤ boxSum (4 * M) h := by
    unfold boxSum
    simp only [← Finset.sum_sub_distrib]
    calc |∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
          ∑ c ∈ Finset.range (2 * M),
          ((∑ q ∈ Finset.range (4 * M), g q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
            - ∑ q ∈ Finset.range (2 * M),
              g (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))|
        ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
            ∑ c ∈ Finset.range (2 * M), ∑ q ∈ Finset.range (4 * M),
              h q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) :=
          abs_sum_le_of_abs_le fun a ↦ abs_sum_le_of_abs_le fun b ↦
            abs_sum_le_of_abs_le fun c ↦ abs_sum_four_mul_sub_iota_le M
              (fun q ↦ g q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
              (fun q ↦ h q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
              (fun q ↦ hh q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
              fun n hn ↦ hq n hn (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      _ ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
            ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
              h q (iotaIdx M a) (iotaIdx M b) c :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            sum_iota_le M _ fun c ↦ hH0 (iotaIdx M a) (iotaIdx M b) c
      _ ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (4 * M),
            ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
              h q (iotaIdx M a) b c :=
          Finset.sum_le_sum fun a _ ↦ sum_iota_le M _ fun b ↦ hH1 (iotaIdx M a) b
      _ ≤ boxSum (4 * M) h := sum_iota_le M _ hH2
  have e1 := abs_le.mp d1
  have e2 := abs_le.mp d2
  have e3 := abs_le.mp d3
  have e4 := abs_le.mp d4
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- The sum over the image of the box of the side `2M` of a nonnegative function is at most
its sum over the box of the side `4M`. -/
theorem boxSum_iota_le (M : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℝ) (hh : ∀ q a b c, 0 ≤ h q a b c) :
    boxSum (2 * M) (fun q a b c ↦
        h (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
      ≤ boxSum (4 * M) h := by
  have hH0 : ∀ a b c, 0 ≤ ∑ q ∈ Finset.range (4 * M), h q a b c :=
    fun a b c ↦ Finset.sum_nonneg fun q _ ↦ hh q a b c
  have hH1 : ∀ a b, 0 ≤ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), h q a b c :=
    fun a b ↦ Finset.sum_nonneg fun c _ ↦ hH0 a b c
  have hH2 : ∀ a, 0 ≤ ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
      ∑ q ∈ Finset.range (4 * M), h q a b c :=
    fun a ↦ Finset.sum_nonneg fun b _ ↦ hH1 a b
  unfold boxSum
  calc ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
        ∑ q ∈ Finset.range (2 * M), h (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
          ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
          sum_iota_le M _ fun q ↦ hh q (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
    _ ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
          ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M a) (iotaIdx M b) c :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          sum_iota_le M _ fun c ↦ hH0 (iotaIdx M a) (iotaIdx M b) c
    _ ≤ ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
          ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M a) b c :=
        Finset.sum_le_sum fun a _ ↦ sum_iota_le M _ fun b ↦ hH1 (iotaIdx M a) b
    _ ≤ ∑ a ∈ Finset.range (4 * M), ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M),
          ∑ q ∈ Finset.range (4 * M), h q a b c := sum_iota_le M _ hH2

/-- The sum over the box of `1/λ²` at the shifted momentum of direction 1 is the sum of
`1/λ²`. -/
theorem boxSum_inv_lamR_succ_sq (K : ℕ) (hK : 0 < K) :
    boxSum K (fun q a b c ↦ 1 / lamR K (q + 1) a b c ^ 2)
      = boxSum K (fun q a b c ↦ 1 / lamR K q a b c ^ 2) := by
  unfold boxSum
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  have hper := lamR_add_side K hK 0 a b c
  rw [zero_add] at hper
  exact sum_range_shift K (fun q ↦ 1 / lamR K q a b c ^ 2) (by rw [hper])


/-! ### The tables of the two sides at matched indices -/

theorem cs_half (M m : ℕ) : cs (2 * M) m = 2 * cs (4 * M) m ^ 2 - 1 := by
  have h : Real.pi * (m : ℝ) / ((2 * M : ℕ) : ℝ)
      = 2 * (Real.pi * (m : ℝ) / ((4 * M : ℕ) : ℝ)) := by
    push_cast
    ring
  unfold cs
  rw [h, Real.cos_two_mul]

theorem sn_half (M m : ℕ) : sn (2 * M) m = 2 * sn (4 * M) m * cs (4 * M) m := by
  have h : Real.pi * (m : ℝ) / ((2 * M : ℕ) : ℝ)
      = 2 * (Real.pi * (m : ℝ) / ((4 * M : ℕ) : ℝ)) := by
    push_cast
    ring
  unfold sn cs
  rw [h, Real.sin_two_mul]

theorem cs_add_four_mul (M : ℕ) (hM : 0 < M) (m : ℕ) :
    cs (4 * M) (m + 4 * M) = -cs (4 * M) m := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : Real.pi * ((m + 4 * M : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ)
      = Real.pi * (m : ℝ) / ((4 * M : ℕ) : ℝ) + Real.pi := by
    push_cast
    field_simp
  unfold cs
  rw [h, Real.cos_add_pi]

theorem sn_add_four_mul (M : ℕ) (hM : 0 < M) (m : ℕ) :
    sn (4 * M) (m + 4 * M) = -sn (4 * M) m := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : Real.pi * ((m + 4 * M : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ)
      = Real.pi * (m : ℝ) / ((4 * M : ℕ) : ℝ) + Real.pi := by
    push_cast
    field_simp
  unfold sn
  rw [h, Real.sin_add_pi]

/-- At matched indices the cosine of the side `2M` is the double-angle form of the cosine of
the side `4M`, at every offset `j`. -/
theorem cs_matched (M : ℕ) (hM : 0 < M) (n j : ℕ) :
    cs (2 * M) (2 * n + j) = 2 * cs (4 * M) (2 * iotaIdx M n + j) ^ 2 - 1 := by
  rw [cs_half]
  unfold iotaIdx
  split_ifs
  · rfl
  · have e : 2 * (n + 2 * M) + j = 2 * n + j + 4 * M := by ring
    rw [e, cs_add_four_mul M hM, neg_sq]

theorem sn_matched (M : ℕ) (hM : 0 < M) (n j : ℕ) :
    sn (2 * M) (2 * n + j)
      = 2 * sn (4 * M) (2 * iotaIdx M n + j) * cs (4 * M) (2 * iotaIdx M n + j) := by
  rw [sn_half]
  unfold iotaIdx
  split_ifs
  · rfl
  · have e : 2 * (n + 2 * M) + j = 2 * n + j + 4 * M := by ring
    rw [e, sn_add_four_mul M hM, cs_add_four_mul M hM]
    ring

theorem p2R_half (M : ℕ) : p2R (2 * M) = p2R (4 * M) * (4 - p2R (4 * M)) := by
  unfold p2R
  rw [cs_half]
  ring

theorem xR_matched (M : ℕ) (hM : 0 < M) (n : ℕ) :
    xR (2 * M) n = xR (4 * M) (iotaIdx M n) * (4 - xR (4 * M) (iotaIdx M n)) := by
  unfold xR
  rw [cs_matched M hM n 1]
  ring

theorem xR_matched_succ (M : ℕ) (hM : 0 < M) (n : ℕ) :
    xR (2 * M) (n + 1)
      = xR (4 * M) (iotaIdx M n + 1) * (4 - xR (4 * M) (iotaIdx M n + 1)) := by
  unfold xR
  have e1 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
  have e2 : 2 * (iotaIdx M n + 1) + 1 = 2 * iotaIdx M n + 3 := by ring
  rw [e1, e2, cs_matched M hM n 3]
  ring

theorem cs_lower_nonneg (M n : ℕ) (hM : 0 < M) (hn : n < M) : 0 ≤ cs (4 * M) (2 * n + 1) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  have h1 : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : 2 * n + 1 ≤ 2 * M)
  unfold cs
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have : 0 ≤ Real.pi * ((2 * n + 1 : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ) := by positivity
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left h1 hpi.le
    push_cast at this ⊢
    linarith

theorem cs_iota_nonneg (M n : ℕ) (hM : 0 < M) (hn : n < 2 * M) :
    0 ≤ cs (4 * M) (2 * iotaIdx M n + 1) := by
  unfold iotaIdx
  split_ifs with h
  · exact cs_lower_nonneg M n hM h
  · have h1 : n + 2 * M = 4 * M - 1 - (2 * M - 1 - n) := by omega
    rw [h1, cs_reflect (4 * M) (by omega : 2 * M - 1 - n < 4 * M)]
    exact cs_lower_nonneg M (2 * M - 1 - n) hM (by omega)

theorem cs_mid_nonpos (M n : ℕ) (hM : 0 < M) (hn : n < 2 * M) :
    cs (4 * M) (2 * (M + n) + 1) ≤ 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpi := Real.pi_pos
  have hn' : (n : ℝ) + 1 ≤ 2 * M := by exact_mod_cast (by omega : n + 1 ≤ 2 * M)
  have e : Real.pi * ((2 * (M + n) + 1 : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ)
      = Real.pi / 2 + Real.pi * (2 * (n : ℝ) + 1) / (4 * M) := by
    push_cast
    field_simp
    ring
  unfold cs
  rw [e]
  have h0 : 0 ≤ Real.pi * (2 * (n : ℝ) + 1) / (4 * M) := by positivity
  have h1 : Real.pi * (2 * (n : ℝ) + 1) / (4 * M) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

/-- At a matched index the cosine at the next index is at least `−4/5`. -/
theorem cs_iota_succ_ge (M n : ℕ) (hM : 2 ≤ M) (hn : n < 2 * M) :
    -(4 / 5) ≤ cs (4 * M) (2 * iotaIdx M n + 3) := by
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have h0 := cs_iota_nonneg M n (by omega) hn
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have e : Real.pi * ((2 * iotaIdx M n + 3 : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ)
      = Real.pi * ((2 * iotaIdx M n + 1 : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ)
        + Real.pi / (2 * (M : ℝ)) := by
    push_cast
    field_simp
    ring
  unfold cs at h0 ⊢
  rw [e, Real.cos_add]
  have hd0 : 0 ≤ Real.pi / (2 * (M : ℝ)) := by positivity
  have hd1 : Real.pi / (2 * (M : ℝ)) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith)
  have hcd : 0 ≤ Real.cos (Real.pi / (2 * (M : ℝ))) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsd0 : 0 ≤ Real.sin (Real.pi / (2 * (M : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith)
  have hsd : Real.sin (Real.pi / (2 * (M : ℝ))) ≤ Real.pi / (2 * (M : ℝ)) := Real.sin_le hd0
  have hst := Real.sin_le_one
    (Real.pi * ((2 * iotaIdx M n + 1 : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ))
  have h1 := mul_nonneg h0 hcd
  have h2 := mul_le_of_le_one_left hsd0 hst
  linarith

theorem xR_iota_le_two (M n : ℕ) (hM : 0 < M) (hn : n < 2 * M) :
    xR (4 * M) (iotaIdx M n) ≤ 2 := by
  have h := cs_iota_nonneg M n hM hn
  unfold xR
  linarith

theorem two_le_xR_mid (M n : ℕ) (hM : 0 < M) (hn : n < 2 * M) : 2 ≤ xR (4 * M) (M + n) := by
  have h := cs_mid_nonpos M n hM hn
  unfold xR
  linarith

theorem xR_iota_succ_le (M n : ℕ) (hM : 2 ≤ M) (hn : n < 2 * M) :
    xR (4 * M) (iotaIdx M n + 1) ≤ 18 / 5 := by
  have h := cs_iota_succ_ge M n hM hn
  have e2 : 2 * (iotaIdx M n + 1) + 1 = 2 * iotaIdx M n + 3 := by ring
  unfold xR
  rw [e2]
  linarith

theorem one_div_le_sh (K n : ℕ) (hn : n < K) : 1 / (K : ℝ) ≤ sh K n := by
  have hK : 0 < K := Nat.zero_lt_of_lt hn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rcases Nat.lt_or_ge (2 * n + 1) (K + 1) with h | h
  · have h1 := sh_ge K n hK (by omega)
    have h2 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    have h3 : 1 / (K : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) / K := div_le_div_of_nonneg_right h2 hK'.le
    linarith
  · have h1 := sh_ge K (K - 1 - n) hK (by omega)
    rw [sh_reflect K n hn] at h1
    have h2 : (1 : ℝ) ≤ ((2 * (K - 1 - n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (K - 1 - n) + 1)
    have h3 : 1 / (K : ℝ) ≤ ((2 * (K - 1 - n) + 1 : ℕ) : ℝ) / K :=
      div_le_div_of_nonneg_right h2 hK'.le
    linarith

/-- The squared momentum of the background is at most ten times the squared momentum of any
antiperiodic index. -/
theorem p2R_le_ten_mul_xR (K n : ℕ) (hn : n < K) : p2R K ≤ 10 * xR K n := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt hn
  have h1 := p2R_le K
  have h2 := one_div_le_sh K n hn
  have h3 : (1 / (K : ℝ)) ^ 2 ≤ sh K n ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have e : (2 * Real.pi / K) ^ 2 = 4 * Real.pi ^ 2 * (1 / (K : ℝ)) ^ 2 := by ring
  rw [e] at h1
  have hp2 : Real.pi ^ 2 ≤ 10 := by nlinarith
  have h4 : 4 * Real.pi ^ 2 * (1 / (K : ℝ)) ^ 2 ≤ 4 * 10 * (1 / (K : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [xR_eq_sh]
  linarith

theorem xR_add_side (K : ℕ) (hK : 0 < K) (n : ℕ) : xR K (n + K) = xR K n := by
  unfold xR
  have e : 2 * (n + K) + 1 = 2 * n + 1 + 2 * K := by ring
  rw [e, cs_add_two_mul K hK]

theorem p2R_le_ten_mul_xR_succ (K n : ℕ) (hn : n < K) : p2R K ≤ 10 * xR K (n + 1) := by
  rcases Nat.lt_or_ge (n + 1) K with h | h
  · exact p2R_le_ten_mul_xR K (n + 1) h
  · have hK : 0 < K := Nat.zero_lt_of_lt hn
    have e : n + 1 = 0 + K := by omega
    rw [e, xR_add_side K hK]
    exact p2R_le_ten_mul_xR K 0 hK

/-! ### The propagators of the two sides at matched indices -/

/-- The propagator's denominators of the side `2M` against those of the side `4M` at matched
indices, from the doubling relation `x ↦ x(4 − x)`. -/
theorem lam_matched_alg {xq xqP xa xb xc : ℝ} (hq0 : 0 ≤ xq) (hq2 : xq ≤ 2)
    (hqP0 : 0 ≤ xqP) (hqP : xqP ≤ 18 / 5) (ha0 : 0 ≤ xa) (ha2 : xa ≤ 2) (hb0 : 0 ≤ xb)
    (hb2 : xb ≤ 2) (hc0 : 0 ≤ xc) (hc2 : xc ≤ 2) :
    2 * (xq + xa + xb + xc)
        ≤ xq * (4 - xq) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc)
      ∧ xq * (4 - xq) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc)
        ≤ 4 * (xq + xa + xb + xc)
      ∧ 4 * (xq + xa + xb + xc)
          - (xq * (4 - xq) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc))
        ≤ (xq + xa + xb + xc) ^ 2
      ∧ 2 / 5 * (xqP + xa + xb + xc)
        ≤ xqP * (4 - xqP) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc)
      ∧ xqP * (4 - xqP) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc)
        ≤ 4 * (xqP + xa + xb + xc)
      ∧ 4 * (xqP + xa + xb + xc)
          - (xqP * (4 - xqP) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc))
        ≤ (xqP + xa + xb + xc) ^ 2 := by
  have p1 := mul_nonneg hq0 (sub_nonneg.mpr hq2)
  have p2 := mul_nonneg ha0 (sub_nonneg.mpr ha2)
  have p3 := mul_nonneg hb0 (sub_nonneg.mpr hb2)
  have p4 := mul_nonneg hc0 (sub_nonneg.mpr hc2)
  have p5 := mul_nonneg hqP0 (sub_nonneg.mpr hqP)
  have m1 := mul_nonneg hq0 ha0
  have m2 := mul_nonneg hq0 hb0
  have m3 := mul_nonneg hq0 hc0
  have m4 := mul_nonneg ha0 hb0
  have m5 := mul_nonneg ha0 hc0
  have m6 := mul_nonneg hb0 hc0
  have m7 := mul_nonneg hqP0 ha0
  have m8 := mul_nonneg hqP0 hb0
  have m9 := mul_nonneg hqP0 hc0
  refine ⟨by nlinarith, by nlinarith [sq_nonneg xq, sq_nonneg xa, sq_nonneg xb, sq_nonneg xc],
    by nlinarith, by nlinarith,
    by nlinarith [sq_nonneg xqP, sq_nonneg xa, sq_nonneg xb, sq_nonneg xc], by nlinarith⟩

/-- The inverse squares of the products of the two propagators at matched indices. -/
theorem inv_sq_matched_le {l lP lN lNP : ℝ} (hl : 0 < l) (hlP : 0 < lP)
    (h1 : 2 * l ≤ lN) (h2 : lN ≤ 4 * l) (h3 : 4 * l - lN ≤ l ^ 2)
    (h4 : 2 / 5 * lP ≤ lNP) (h5 : lNP ≤ 4 * lP) (h6 : 4 * lP - lNP ≤ lP ^ 2) :
    0 ≤ 1 / (lN * lNP) ^ 2 ∧ 1 / (lN * lNP) ^ 2 ≤ 25 / 16 * (1 / (l * lP) ^ 2)
      ∧ |1 / (lN * lNP) ^ 2 - 1 / (16 * (l * lP)) ^ 2|
        ≤ 25 / 32 * ((l + lP) * (1 / (l * lP) ^ 2)) := by
  have hllP : 0 < l * lP := mul_pos hl hlP
  have hlN : 0 < lN := by linarith
  have hlNP : 0 < lNP := by linarith
  have hR : 0 < lN * lNP := mul_pos hlN hlNP
  have hRlo : 4 / 5 * (l * lP) ≤ lN * lNP := by
    have := mul_le_mul h1 h4 (by positivity) hlN.le
    linarith
  have hRhi : lN * lNP ≤ 16 * (l * lP) := by
    have := mul_le_mul h2 h5 hlNP.le (by positivity)
    linarith
  have hd : 16 * (l * lP) - lN * lNP ≤ 4 * (l * lP) * (l + lP) := by
    have ha0 : 0 ≤ 4 * l - lN := by linarith
    have hb0 : 0 ≤ 4 * lP - lNP := by linarith
    have e : 16 * (l * lP) - lN * lNP
        = 4 * l * (4 * lP - lNP) + 4 * lP * (4 * l - lN) - (4 * l - lN) * (4 * lP - lNP) := by
      ring
    have t1 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4 * l)
    have t2 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * lP)
    have t3 := mul_nonneg ha0 hb0
    rw [e]
    nlinarith
  have hsq : (4 / 5 * (l * lP)) ^ 2 ≤ (lN * lNP) ^ 2 := pow_le_pow_left₀ (by positivity) hRlo 2
  refine ⟨by positivity, ?_, ?_⟩
  · have h := one_div_le_one_div_of_le (by positivity) hsq
    have e : 1 / (4 / 5 * (l * lP)) ^ 2 = 25 / 16 * (1 / (l * lP) ^ 2) := by
      field_simp
      ring
    rw [e] at h
    exact h
  · have key : 1 / (lN * lNP) ^ 2 - 1 / (16 * (l * lP)) ^ 2
        = (16 * (l * lP) - lN * lNP) * (16 * (l * lP) + lN * lNP)
          / ((lN * lNP) ^ 2 * (16 * (l * lP)) ^ 2) := by
      field_simp
      ring
    have hnum0 : 0 ≤ (16 * (l * lP) - lN * lNP) * (16 * (l * lP) + lN * lNP) :=
      mul_nonneg (by linarith) (by positivity)
    have hnum : (16 * (l * lP) - lN * lNP) * (16 * (l * lP) + lN * lNP)
        ≤ 4 * (l * lP) * (l + lP) * (2 * (16 * (l * lP))) :=
      mul_le_mul hd (by linarith) (by positivity) (by positivity)
    have hden : (4 / 5 * (l * lP)) ^ 2 * (16 * (l * lP)) ^ 2
        ≤ (lN * lNP) ^ 2 * (16 * (l * lP)) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have hbound := div_le_div₀ (by positivity) hnum (by positivity) hden
    have e : 4 * (l * lP) * (l + lP) * (2 * (16 * (l * lP)))
          / ((4 / 5 * (l * lP)) ^ 2 * (16 * (l * lP)) ^ 2)
        = 25 / 32 * ((l + lP) * (1 / (l * lP) ^ 2)) := by
      field_simp
      ring
    rw [key, abs_of_nonneg (div_nonneg hnum0 (by positivity)), ← e]
    exact hbound

theorem two_div_mul_le {l lP : ℝ} (hl : 0 < l) (hlP : 0 < lP) :
    2 * (1 / (l * lP)) ≤ 1 / l ^ 2 + 1 / lP ^ 2 := by
  have h := sq_nonneg (1 / l - 1 / lP)
  have e : (1 / l - 1 / lP) ^ 2 = 1 / l ^ 2 + 1 / lP ^ 2 - 2 * (1 / (l * lP)) := by
    field_simp
    ring
  linarith

/-- The summand of `redT1` at the side `2M` against the summand at the side `4M`, at matched
indices: the difference is at most `525 (1/λ² + 1/λ′²)`. -/
theorem redT1_term_sub_le {P y l lP lN lNP : ℝ} (hP0 : 0 ≤ P) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hyl : y ≤ l) (hylP : y ≤ lP) (hPlP : P ≤ 5 / 2 * lP) (hl : 0 < l) (hlP : 0 < lP)
    (h1 : 2 * l ≤ lN) (h2 : lN ≤ 4 * l) (h3 : 4 * l - lN ≤ l ^ 2)
    (h4 : 2 / 5 * lP ≤ lNP) (h5 : lNP ≤ 4 * lP) (h6 : 4 * lP - lNP ≤ lP ^ 2) :
    |64 * (4 - P) * (y * (1 - y)) / (lN * lNP) ^ 2 - y / (l * lP) ^ 2|
      ≤ 525 * (1 / l ^ 2 + 1 / lP ^ 2) := by
  obtain ⟨hA0, hA, hAB⟩ := inv_sq_matched_le hl hlP h1 h2 h3 h4 h5 h6
  have hllP : 0 < l * lP := mul_pos hl hlP
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 1 / (lN * lNP) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 / (16 * (l * lP)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 1 / (l * lP) ^ 2 := ⟨_, rfl⟩
  rw [← hAdef, ← hBdef, ← hudef] at hAB
  rw [← hAdef] at hA0
  rw [← hAdef, ← hudef] at hA
  have hu0 : 0 ≤ u := by
    rw [hudef]
    positivity
  have huB : u = 256 * B := by
    rw [hudef, hBdef]
    field_simp
    ring
  have e : 64 * (4 - P) * (y * (1 - y)) / (lN * lNP) ^ 2 - y / (l * lP) ^ 2
      = y * ((64 * (4 - P) * (1 - y) - 256) * A + 256 * (A - B)) := by
    have e1 : y / (l * lP) ^ 2 = y * u := by
      rw [hudef]
      ring
    have e2 : 64 * (4 - P) * (y * (1 - y)) / (lN * lNP) ^ 2
        = 64 * (4 - P) * (y * (1 - y)) * A := by
      rw [hAdef]
      ring
    rw [e1, e2, huB]
    ring
  have hc1 : -(64 * (P + 4 * y)) ≤ 64 * (4 - P) * (1 - y) - 256 := by
    nlinarith [mul_nonneg hP0 hy0]
  have hc2 : 64 * (4 - P) * (1 - y) - 256 ≤ 0 := by
    nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hy1)]
  have hPy : 0 ≤ 64 * (P + 4 * y) := by positivity
  have t1 : |(64 * (4 - P) * (1 - y) - 256) * A| ≤ 64 * (P + 4 * y) * A := by
    rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hc1, by linarith⟩) hA0
  have t2 : |256 * (A - B)| ≤ 256 * (25 / 32 * ((l + lP) * u)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256)]
    exact mul_le_mul_of_nonneg_left hAB (by norm_num)
  have t3 : |(64 * (4 - P) * (1 - y) - 256) * A + 256 * (A - B)|
      ≤ (100 * (P + 4 * y) + 200 * (l + lP)) * u := by
    have ha := mul_le_mul_of_nonneg_left hA hPy
    have := (abs_add_le ((64 * (4 - P) * (1 - y) - 256) * A) (256 * (A - B))).trans
      (add_le_add t1 t2)
    linarith
  have hy : y * (100 * (P + 4 * y) + 200 * (l + lP)) ≤ 1050 * (l * lP) := by
    have q1 := mul_le_mul hyl hPlP hP0 hl.le
    have q2 := mul_le_mul hyl hylP hy0 hl.le
    have q3 := mul_le_mul_of_nonneg_right hylP hl.le
    have q4 := mul_le_mul_of_nonneg_right hyl hlP.le
    nlinarith
  have hlu : l * lP * u = 1 / (l * lP) := by
    rw [hudef]
    field_simp
  rw [e, abs_mul, abs_of_nonneg hy0]
  calc y * |(64 * (4 - P) * (1 - y) - 256) * A + 256 * (A - B)|
      ≤ y * ((100 * (P + 4 * y) + 200 * (l + lP)) * u) := mul_le_mul_of_nonneg_left t3 hy0
    _ = y * (100 * (P + 4 * y) + 200 * (l + lP)) * u := by ring
    _ ≤ 1050 * (l * lP) * u := mul_le_mul_of_nonneg_right hy hu0
    _ = 525 * (2 * (1 / (l * lP))) := by
        rw [mul_assoc, hlu]
        ring
    _ ≤ 525 * (1 / l ^ 2 + 1 / lP ^ 2) :=
        mul_le_mul_of_nonneg_left (two_div_mul_le hl hlP) (by norm_num)


/-! ### The first reduced term under a doubling of the side -/

theorem boxSum_const_mul (K : ℕ) (k : ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    boxSum K (fun q a b c ↦ k * f q a b c) = k * boxSum K f := by
  unfold boxSum
  simp only [Finset.mul_sum]

theorem boxSum_add (K : ℕ) (f g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    boxSum K (fun q a b c ↦ f q a b c + g q a b c) = boxSum K f + boxSum K g := by
  unfold boxSum
  simp only [Finset.sum_add_distrib]

theorem abs_boxSum_sub_boxSum_le (K : ℕ) {f g h : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hpt : ∀ q a b c, q < K → a < K → b < K → c < K →
      |f q a b c - g q a b c| ≤ h q a b c) :
    |boxSum K f - boxSum K g| ≤ boxSum K h := by
  unfold boxSum
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  exact hpt q a b c (Finset.mem_range.mp hq) (Finset.mem_range.mp ha)
    (Finset.mem_range.mp hb) (Finset.mem_range.mp hc)

theorem iotaIdx_lt {M n : ℕ} (h : n < 2 * M) : iotaIdx M n < 4 * M := by
  unfold iotaIdx
  split_ifs <;> omega

theorem cs_sq_le_one (K m : ℕ) : cs K m ^ 2 ≤ 1 := by
  unfold cs
  have h1 := Real.neg_one_le_cos (Real.pi * (m : ℝ) / (K : ℝ))
  have h2 := Real.cos_le_one (Real.pi * (m : ℝ) / (K : ℝ))
  nlinarith

/-- The summand of `redT1`. -/
noncomputable def redT1Summand (K q a b c : ℕ) : ℝ :=
  64 * (1 - cs K (2 * a + 1) ^ 2) / (lamR K q a b c * lamR K (q + 1) a b c) ^ 2

theorem redT1_eq (K : ℕ) :
    redT1 K = p2R K / (4 * (K : ℝ) ^ 4) * boxSum K (redT1Summand K) := rfl

/-- Where the propagator's denominator is at least two the summand of `redT1` is at most
`16/λ′²`. -/
theorem abs_redT1Summand_le (K : ℕ) (hK : 0 < K) (q a b c : ℕ) (h2 : 2 ≤ lamR K q a b c) :
    |redT1Summand K q a b c| ≤ 16 / lamR K (q + 1) a b c ^ 2 := by
  have hlP := lamR_pos K hK (q + 1) a b c
  have hcs := cs_sq_le_one K (2 * a + 1)
  have hcs0 := sq_nonneg (cs K (2 * a + 1))
  have hl : 0 < lamR K q a b c := by linarith
  unfold redT1Summand
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  have hden : 4 * lamR K (q + 1) a b c ^ 2
      ≤ (lamR K q a b c * lamR K (q + 1) a b c) ^ 2 := by
    rw [mul_pow]
    have h4 : (2 : ℝ) ^ 2 ≤ lamR K q a b c ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    nlinarith [sq_nonneg (lamR K (q + 1) a b c)]
  have h := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 64)
    (by linarith : 64 * (1 - cs K (2 * a + 1) ^ 2) ≤ 64)
    (by positivity : (0 : ℝ) < 4 * lamR K (q + 1) a b c ^ 2) hden
  have e : (64 : ℝ) / (4 * lamR K (q + 1) a b c ^ 2) = 16 / lamR K (q + 1) a b c ^ 2 := by
    rw [show (64 : ℝ) = 4 * 16 by norm_num, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [e] at h
  exact h

/-- The summands of `redT1` of the two sides at matched indices. -/
theorem redT1_matched_sub_le (M : ℕ) (hM : 2 ≤ M) (q a b c : ℕ) (hq : q < 2 * M)
    (ha : a < 2 * M) (hb : b < 2 * M) (hc : c < 2 * M) :
    |p2R (4 * M) / (4 * ((4 * M : ℕ) : ℝ) ^ 4)
          * redT1Summand (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
        - p2R (2 * M) / (4 * ((2 * M : ℕ) : ℝ) ^ 4) * redT1Summand (2 * M) q a b c|
      ≤ p2R (4 * M) / (16 * (M : ℝ) ^ 4)
        * (525
          * (1 / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
            + 1 / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
                (iotaIdx M c) ^ 2)) := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h4M : 0 < 4 * M := by omega
  obtain ⟨xq, hxq⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M q) := ⟨_, rfl⟩
  obtain ⟨xqP, hxqP⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M q + 1) := ⟨_, rfl⟩
  obtain ⟨xa, hxa⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M a) := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M b) := ⟨_, rfl⟩
  obtain ⟨xc, hxc⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M c) := ⟨_, rfl⟩
  obtain ⟨ca, hca⟩ : ∃ x : ℝ, x = cs (4 * M) (2 * iotaIdx M a + 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = p2R (4 * M) := ⟨_, rfl⟩
  have hq0 : 0 < xq := by
    rw [hxq]
    exact xR_pos _ h4M _
  have hq2 : xq ≤ 2 := by
    rw [hxq]
    exact xR_iota_le_two M q hM0 hq
  have hqP0 : 0 < xqP := by
    rw [hxqP]
    exact xR_pos _ h4M _
  have hqP : xqP ≤ 18 / 5 := by
    rw [hxqP]
    exact xR_iota_succ_le M q hM hq
  have ha0 : 0 < xa := by
    rw [hxa]
    exact xR_pos _ h4M _
  have ha2 : xa ≤ 2 := by
    rw [hxa]
    exact xR_iota_le_two M a hM0 ha
  have hb0 : 0 < xb := by
    rw [hxb]
    exact xR_pos _ h4M _
  have hb2 : xb ≤ 2 := by
    rw [hxb]
    exact xR_iota_le_two M b hM0 hb
  have hc0 : 0 < xc := by
    rw [hxc]
    exact xR_pos _ h4M _
  have hc2 : xc ≤ 2 := by
    rw [hxc]
    exact xR_iota_le_two M c hM0 hc
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact p2R_nonneg _
  have hxaca : xa = 2 - 2 * ca := by
    rw [hxa, hca]
    rfl
  have hca0 : 0 ≤ ca := by
    rw [hca]
    exact cs_iota_nonneg M a hM0 ha
  have hca1 : ca ≤ 1 := by linarith
  have hPq : P ≤ 10 * xqP := by
    rw [hP, hxqP]
    exact p2R_le_ten_mul_xR_succ (4 * M) _ (iotaIdx_lt hq)
  have hPa : P ≤ 10 * xa := by
    rw [hP, hxa]
    exact p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt ha)
  have hPb : P ≤ 10 * xb := by
    rw [hP, hxb]
    exact p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hb)
  have hPc : P ≤ 10 * xc := by
    rw [hP, hxc]
    exact p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hc)
  obtain ⟨l, hl⟩ : ∃ x : ℝ, x = xq + xa + xb + xc := ⟨_, rfl⟩
  obtain ⟨lP, hlP⟩ : ∃ x : ℝ, x = xqP + xa + xb + xc := ⟨_, rfl⟩
  obtain ⟨lN, hlN⟩ : ∃ x : ℝ,
      x = xq * (4 - xq) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc) := ⟨_, rfl⟩
  obtain ⟨lNP, hlNP⟩ : ∃ x : ℝ,
      x = xqP * (4 - xqP) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc) := ⟨_, rfl⟩
  have el : lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) = l := by
    rw [hl, hxq, hxa, hxb, hxc]
    rfl
  have elP : lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = lP := by
    rw [hlP, hxqP, hxa, hxb, hxc]
    rfl
  have elN : lamR (2 * M) q a b c = lN := by
    rw [hlN, hxq, hxa, hxb, hxc, ← xR_matched M hM0 q, ← xR_matched M hM0 a,
      ← xR_matched M hM0 b, ← xR_matched M hM0 c]
    rfl
  have elNP : lamR (2 * M) (q + 1) a b c = lNP := by
    rw [hlNP, hxqP, hxa, hxb, hxc, ← xR_matched_succ M hM0 q, ← xR_matched M hM0 a,
      ← xR_matched M hM0 b, ← xR_matched M hM0 c]
    rfl
  have ecs : cs (2 * M) (2 * a + 1) = 2 * ca ^ 2 - 1 := by
    rw [hca]
    exact cs_matched M hM0 a 1
  have eP : p2R (2 * M) = P * (4 - P) := by
    rw [hP]
    exact p2R_half M
  have ec2 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by
    push_cast
    ring
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ :=
    lam_matched_alg hq0.le hq2 hqP0.le hqP ha0.le ha2 hb0.le hb2 hc0.le hc2
  rw [← hl, ← hlN] at g1 g2 g3
  rw [← hlP, ← hlNP] at g4 g5 g6
  have hlpos : 0 < l := by
    rw [hl]
    linarith
  have hlPpos : 0 < lP := by
    rw [hlP]
    linarith
  have hlNpos : 0 < lN := by linarith
  have hlNPpos : 0 < lNP := by linarith
  have hca2 : ca ^ 2 ≤ 1 := pow_le_one₀ hca0 hca1
  have hy0 : 0 ≤ 1 - ca ^ 2 := by linarith
  have hy1 : 1 - ca ^ 2 ≤ 1 := by linarith [sq_nonneg ca]
  have hyxa : 1 - ca ^ 2 ≤ xa := by
    have h := sq_nonneg (1 - ca)
    have e : (1 - ca) ^ 2 = 1 - 2 * ca + ca ^ 2 := by ring
    rw [e] at h
    rw [hxaca]
    linarith
  have key := redT1_term_sub_le hP0 hy0 hy1 (by rw [hl]; linarith : 1 - ca ^ 2 ≤ l)
    (by rw [hlP]; linarith : 1 - ca ^ 2 ≤ lP) (by rw [hlP]; linarith : P ≤ 5 / 2 * lP)
    hlpos hlPpos g1 g2 g3 g4 g5 g6
  have t4 : p2R (4 * M) / (4 * ((4 * M : ℕ) : ℝ) ^ 4)
        * redT1Summand (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = P / (16 * (M : ℝ) ^ 4) * ((1 - ca ^ 2) / (l * lP) ^ 2) := by
    unfold redT1Summand
    rw [← hca, el, elP, ec4, ← hP]
    field_simp
    ring
  have t2 : p2R (2 * M) / (4 * ((2 * M : ℕ) : ℝ) ^ 4) * redT1Summand (2 * M) q a b c
      = P / (16 * (M : ℝ) ^ 4)
        * (64 * (4 - P) * ((1 - ca ^ 2) * (1 - (1 - ca ^ 2))) / (lN * lNP) ^ 2) := by
    unfold redT1Summand
    rw [elN, elNP, ecs, eP, ec2]
    field_simp
    ring
  have hk : 0 ≤ P / (16 * (M : ℝ) ^ 4) := by positivity
  rw [t4, t2, el, elP, ← hP, ← mul_sub, abs_mul, abs_of_nonneg hk, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left key hk

/-- THE SKELETON OF A DOUBLING BOUND. Two summands on the boxes of the sides `4M` and `2M`
with prefactors `k₄`, `k₂`: a bound of the first by `C₁/λ′²` wherever `λ ≥ 2`, and a bound of
the difference at matched indices by `C₂ (1/λ² + 1/λ′²)`, bound the difference of the two
sums by `(4 k₄ C₁ + 2 C₂)` times the sum of `1/λ²` over the box of the side `4M`. -/
theorem abs_boxSum_doubling_le (M : ℕ) (hM : 2 ≤ M) (F4 F2 : ℕ → ℕ → ℕ → ℕ → ℝ)
    (k4 k2 C1 C2 : ℝ) (hk4 : 0 ≤ k4) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hfar : ∀ q a b c, 2 ≤ lamR (4 * M) q a b c →
      |F4 q a b c| ≤ C1 / lamR (4 * M) (q + 1) a b c ^ 2)
    (hmat : ∀ q a b c, q < 2 * M → a < 2 * M → b < 2 * M → c < 2 * M →
      |k4 * F4 (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) - k2 * F2 q a b c|
        ≤ C2
          * (1 / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
            + 1 / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
                (iotaIdx M c) ^ 2)) :
    |k4 * boxSum (4 * M) F4 - k2 * boxSum (2 * M) F2|
      ≤ (4 * k4 * C1 + 2 * C2)
        * boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := by
  have hM0 : 0 < M := by omega
  have h4M : 0 < 4 * M := by omega
  have hS' := boxSum_inv_lamR_succ_sq (4 * M) h4M
  have hx0 : ∀ n, 0 ≤ xR (4 * M) n := fun n ↦ xR_nonneg _ _
  have hA := abs_boxSum_four_mul_sub_le M F4
    (fun q a b c ↦ C1 / lamR (4 * M) (q + 1) a b c ^ 2)
    (fun q a b c ↦ by positivity)
    (fun n hn a b c ↦ hfar (M + n) a b c (by
      have := two_le_xR_mid M n hM0 hn
      rw [lamR_eq_xR]
      linarith [hx0 a, hx0 b, hx0 c]))
    (fun n hn q b c ↦ hfar q (M + n) b c (by
      have := two_le_xR_mid M n hM0 hn
      rw [lamR_eq_xR]
      linarith [hx0 q, hx0 b, hx0 c]))
    (fun n hn q a c ↦ hfar q a (M + n) c (by
      have := two_le_xR_mid M n hM0 hn
      rw [lamR_eq_xR]
      linarith [hx0 q, hx0 a, hx0 c]))
    (fun n hn q a b ↦ hfar q a b (M + n) (by
      have := two_le_xR_mid M n hM0 hn
      rw [lamR_eq_xR]
      linarith [hx0 q, hx0 a, hx0 b]))
  have hA2 : boxSum (4 * M) (fun q a b c ↦ C1 / lamR (4 * M) (q + 1) a b c ^ 2)
      = C1 * boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := by
    rw [← hS', ← boxSum_const_mul]
    congr 1
    funext q a b c
    ring
  have hB := abs_boxSum_sub_boxSum_le (2 * M)
    (f := fun q a b c ↦ k4 * F4 (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
    (g := fun q a b c ↦ k2 * F2 q a b c)
    (h := fun q a b c ↦ C2
      * (1 / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
        + 1 / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
            (iotaIdx M c) ^ 2))
    hmat
  have hB2 : boxSum (2 * M) (fun q a b c ↦ C2
      * (1 / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
        + 1 / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
            (iotaIdx M c) ^ 2))
      ≤ C2 * (2 * boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2)) := by
    have h1 := boxSum_iota_le M
      (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2 + 1 / lamR (4 * M) (q + 1) a b c ^ 2)
      (fun q a b c ↦ by positivity)
    have e1 : boxSum (4 * M) (fun q a b c ↦
          1 / lamR (4 * M) q a b c ^ 2 + 1 / lamR (4 * M) (q + 1) a b c ^ 2)
        = 2 * boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := by
      rw [boxSum_add (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2)
        (fun q a b c ↦ 1 / lamR (4 * M) (q + 1) a b c ^ 2), hS']
      ring
    rw [e1] at h1
    rw [boxSum_const_mul]
    exact mul_le_mul_of_nonneg_left h1 hC2
  rw [boxSum_const_mul, boxSum_const_mul] at hB
  rw [hA2] at hA
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := ⟨_, rfl⟩
  obtain ⟨G4, hG4⟩ : ∃ G : ℝ, G = boxSum (4 * M) F4 := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ G : ℝ, G = boxSum (2 * M) (fun q a b c ↦
      F4 (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)) := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ, G = boxSum (2 * M) F2 := ⟨_, rfl⟩
  rw [← hSdef] at hA hB2 ⊢
  rw [← hG4, ← hGi] at hA
  rw [← hGi, ← hG2] at hB
  rw [← hG4, ← hG2]
  have hBB := hB.trans hB2
  have a1 := abs_le.mp hA
  have a2 := abs_le.mp hBB
  have m1l := mul_le_mul_of_nonneg_left a1.1 hk4
  have m1u := mul_le_mul_of_nonneg_left a1.2 hk4
  rw [abs_le]
  constructor <;> linarith

/-- The sum of `1/λ²` over the box of the side `4M` is at most `16 M⁴ (1 + log 4M)⁴`. -/
theorem boxSum_inv_lamR_sq_four_mul_le (M : ℕ) (hM : 1 ≤ M) :
    boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2)
      ≤ 16 * (M : ℝ) ^ 4 * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := by
  have hS := boxSum_inv_lamR_sq_le (4 * M) (by omega)
  have ec4 : ((4 * M : ℕ) : ℝ) ^ 4 = 256 * (M : ℝ) ^ 4 := by
    push_cast
    ring
  rw [ec4] at hS
  linarith

/-- `AH14` (`abs_redT1_doubling_le`). THE FIRST REDUCED TERM UNDER A DOUBLING OF THE SIDE: at
every `M ≥ 2`, `|redT1 (4M) − redT1 (2M)| ≤ 1051 p̂²(4M) (1 + log 4M)⁴`. -/
theorem abs_redT1_doubling_le (M : ℕ) (hM : 2 ≤ M) :
    |redT1 (4 * M) - redT1 (2 * M)|
      ≤ 1051 * p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h4M : 0 < 4 * M := by omega
  have hP0 := p2R_nonneg (4 * M)
  have hS := boxSum_inv_lamR_sq_four_mul_le M (by omega)
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have h := abs_boxSum_doubling_le M hM (redT1Summand (4 * M)) (redT1Summand (2 * M))
    (p2R (4 * M) / (4 * ((4 * M : ℕ) : ℝ) ^ 4)) (p2R (2 * M) / (4 * ((2 * M : ℕ) : ℝ) ^ 4))
    16 (p2R (4 * M) / (16 * (M : ℝ) ^ 4) * 525) (by positivity) (by norm_num) (by positivity)
    (fun q a b c h2 ↦ abs_redT1Summand_le (4 * M) h4M q a b c h2)
    (fun q a b c hq ha hb hc ↦
      (redT1_matched_sub_le M hM q a b c hq ha hb hc).trans (le_of_eq (by ring)))
  rw [redT1_eq, redT1_eq]
  refine h.trans ?_
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = p2R (4 * M) := ⟨_, rfl⟩
  rw [← hSdef, ← hLdef] at hS
  rw [← hSdef, ← hLdef, ← hPdef, ec4]
  rw [← hPdef] at hP0
  have hk : 0 ≤ 4 * (P / (4 * (4 * (M : ℝ)) ^ 4)) * 16 + 2 * (P / (16 * (M : ℝ) ^ 4) * 525) := by
    positivity
  have h1 := mul_le_mul_of_nonneg_left hS hk
  have e : (4 * (P / (4 * (4 * (M : ℝ)) ^ 4)) * 16 + 2 * (P / (16 * (M : ℝ) ^ 4) * 525))
        * (16 * (M : ℝ) ^ 4 * L)
      = 1051 * P * L := by
    field_simp
    ring
  linarith


/-! ### The third reduced term under a doubling of the side -/

theorem one_sub_cos_add_le (α β : ℝ) :
    1 - Real.cos (α + β) ≤ 2 * (1 - Real.cos α) + 2 * (1 - Real.cos β) := by
  rw [Real.cos_add]
  have h1 := Real.sin_sq_add_cos_sq α
  have h2 := Real.sin_sq_add_cos_sq β
  nlinarith [sq_nonneg (Real.sin α - Real.sin β), sq_nonneg (Real.cos α + Real.cos β - 2)]

/-- `1 − cos(k + k⁺)` is at most the sum of the squared momenta at the two indices. -/
theorem one_sub_cs_sum_le (K n : ℕ) :
    1 - cs K (4 * n + 4) ≤ xR K n + xR K (n + 1) := by
  have e : Real.pi * ((4 * n + 4 : ℕ) : ℝ) / (K : ℝ)
      = Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (K : ℝ)
        + Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) / (K : ℝ) := by
    push_cast
    ring
  have h := one_sub_cos_add_le (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (K : ℝ))
    (Real.pi * ((2 * (n + 1) + 1 : ℕ) : ℝ) / (K : ℝ))
  unfold xR cs
  rw [e]
  linarith

theorem abs_cs_le_one (K m : ℕ) : |cs K m| ≤ 1 := by
  unfold cs
  exact Real.abs_cos_le_one _

theorem abs_chXiR_le (K q a : ℕ) : |chXiR K q a| ≤ 144 := by
  have h1 := abs_le.mp (abs_cs_le_one K (2 * a + 1))
  have h2 := abs_le.mp (abs_cs_le_one K (4 * q + 4))
  have h3 := abs_le.mp (abs_cs_le_one K (2 * q + 1))
  have h4 := abs_le.mp (abs_cs_le_one K (2 * q + 3))
  have h5 := cs_sq_le_one K (2 * a + 1)
  have h6 := sq_nonneg (cs K (2 * a + 1))
  have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cs K (2 * a + 1))
    (by linarith : (0 : ℝ) ≤ 2 - (cs K (2 * q + 1) + cs K (2 * q + 3)))
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + cs K (2 * a + 1))
    (by linarith : (0 : ℝ) ≤ 2 + (cs K (2 * q + 1) + cs K (2 * q + 3)))
  unfold chXiR
  rw [abs_le]
  constructor <;> nlinarith

theorem cs_matched_four (M : ℕ) (hM : 0 < M) (q : ℕ) :
    cs (2 * M) (4 * q + 4) = 2 * cs (4 * M) (4 * iotaIdx M q + 4) ^ 2 - 1 := by
  rw [cs_half]
  unfold iotaIdx
  split_ifs
  · rfl
  · have e : 4 * (q + 2 * M) + 4 = 4 * q + 4 + 2 * (4 * M) := by ring
    rw [e, cs_add_two_mul (4 * M) (by omega)]

/-- The propagators of the two sides at matched indices: positivity and the six comparisons. -/
theorem lam_matched (M : ℕ) (hM : 2 ≤ M) (q a b c : ℕ) (hq : q < 2 * M)
    (ha : a < 2 * M) (hb : b < 2 * M) (hc : c < 2 * M) :
    0 < lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      ∧ 0 < lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      ∧ 2 * lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          ≤ lamR (2 * M) q a b c
      ∧ lamR (2 * M) q a b c
          ≤ 4 * lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      ∧ 4 * lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
            - lamR (2 * M) q a b c
          ≤ lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
      ∧ 2 / 5 * lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          ≤ lamR (2 * M) (q + 1) a b c
      ∧ lamR (2 * M) (q + 1) a b c
          ≤ 4 * lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      ∧ 4 * lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
            - lamR (2 * M) (q + 1) a b c
          ≤ lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2 := by
  have hM0 : 0 < M := by omega
  have h4M : 0 < 4 * M := by omega
  have hq0 := xR_pos (4 * M) h4M (iotaIdx M q)
  have hqP0 := xR_pos (4 * M) h4M (iotaIdx M q + 1)
  have ha0 := xR_pos (4 * M) h4M (iotaIdx M a)
  have hb0 := xR_pos (4 * M) h4M (iotaIdx M b)
  have hc0 := xR_pos (4 * M) h4M (iotaIdx M c)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ :=
    lam_matched_alg hq0.le (xR_iota_le_two M q hM0 hq) hqP0.le (xR_iota_succ_le M q hM hq)
      ha0.le (xR_iota_le_two M a hM0 ha) hb0.le (xR_iota_le_two M b hM0 hb) hc0.le
      (xR_iota_le_two M c hM0 hc)
  have elN : lamR (2 * M) q a b c
      = xR (4 * M) (iotaIdx M q) * (4 - xR (4 * M) (iotaIdx M q))
        + xR (4 * M) (iotaIdx M a) * (4 - xR (4 * M) (iotaIdx M a))
        + xR (4 * M) (iotaIdx M b) * (4 - xR (4 * M) (iotaIdx M b))
        + xR (4 * M) (iotaIdx M c) * (4 - xR (4 * M) (iotaIdx M c)) := by
    rw [← xR_matched M hM0 q, ← xR_matched M hM0 a, ← xR_matched M hM0 b,
      ← xR_matched M hM0 c]
    rfl
  have elNP : lamR (2 * M) (q + 1) a b c
      = xR (4 * M) (iotaIdx M q + 1) * (4 - xR (4 * M) (iotaIdx M q + 1))
        + xR (4 * M) (iotaIdx M a) * (4 - xR (4 * M) (iotaIdx M a))
        + xR (4 * M) (iotaIdx M b) * (4 - xR (4 * M) (iotaIdx M b))
        + xR (4 * M) (iotaIdx M c) * (4 - xR (4 * M) (iotaIdx M c)) := by
    rw [← xR_matched_succ M hM0 q, ← xR_matched M hM0 a, ← xR_matched M hM0 b,
      ← xR_matched M hM0 c]
    rfl
  rw [elN, elNP, lamR_eq_xR, lamR_eq_xR]
  exact ⟨by linarith, by linarith, g1, g2, g3, g4, g5, g6⟩

theorem add_sq_mul_inv_le {l lP : ℝ} (hl : 0 < l) (hlP : 0 < lP) :
    (l + lP) ^ 2 * (1 / (l * lP) ^ 2) ≤ 2 * (1 / l ^ 2 + 1 / lP ^ 2) := by
  have h := two_div_mul_le hl hlP
  have e : (l + lP) ^ 2 * (1 / (l * lP) ^ 2)
      = 1 / l ^ 2 + 1 / lP ^ 2 + 2 * (1 / (l * lP)) := by
    field_simp
    ring
  rw [e]
  linarith

theorem abs_double_sub_le {c : ℝ} (hc : |c| ≤ 1) : |(2 * c ^ 2 - 1) - c| ≤ 3 * (1 - c) := by
  have h := abs_le.mp hc
  have e : (2 * c ^ 2 - 1) - c = -((1 - c) * (2 * c + 1)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c), mul_comm 3]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)

theorem abs_double_le_one {c : ℝ} (hc : |c| ≤ 1) : |2 * c ^ 2 - 1| ≤ 1 := by
  have h := abs_le.mp hc
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) (by linarith : (0 : ℝ) ≤ 1 + c)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg c]

/-- The factor `Ξ` of the side `2M` against the factor of the side `4M` at matched indices. -/
theorem chXi_matched_sub_le {ca cq cqP w : ℝ} (ha : |ca| ≤ 1) (hq : |cq| ≤ 1)
    (hqP : |cqP| ≤ 1) (hw : |w| ≤ 1) :
    |(16 * (2 * ca ^ 2 - 1) ^ 2 + 32 * (2 * ca ^ 2 - 1) + 24 - 8 * (2 * w ^ 2 - 1)
          + 16 * (1 + (2 * ca ^ 2 - 1)) * ((2 * cq ^ 2 - 1) + (2 * cqP ^ 2 - 1)))
        - (16 * ca ^ 2 + 32 * ca + 24 - 8 * w + 16 * (1 + ca) * (cq + cqP))|
      ≤ 144 * (2 - 2 * ca) + 24 * (1 - w) + 48 * ((2 - 2 * cq) + (2 - 2 * cqP)) := by
  have dA := abs_double_sub_le ha
  have dQ := abs_double_sub_le hq
  have dQP := abs_double_sub_le hqP
  have dW := abs_double_sub_le hw
  have bA := abs_double_le_one ha
  have bQ := abs_double_le_one hq
  have bQP := abs_double_le_one hqP
  obtain ⟨Ca, hCa⟩ : ∃ x : ℝ, x = 2 * ca ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨Cq, hCq⟩ : ∃ x : ℝ, x = 2 * cq ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨CqP, hCqP⟩ : ∃ x : ℝ, x = 2 * cqP ^ 2 - 1 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ x : ℝ, x = 2 * w ^ 2 - 1 := ⟨_, rfl⟩
  rw [← hCa] at dA bA
  rw [← hCq] at dQ bQ
  rw [← hCqP] at dQP bQP
  rw [← hW] at dW
  rw [← hCa, ← hCq, ← hCqP, ← hW]
  have e : (16 * Ca ^ 2 + 32 * Ca + 24 - 8 * W + 16 * (1 + Ca) * (Cq + CqP))
        - (16 * ca ^ 2 + 32 * ca + 24 - 8 * w + 16 * (1 + ca) * (cq + cqP))
      = (Ca - ca) * (16 * (Ca + ca) + 32 + 16 * (Cq + CqP)) - 8 * (W - w)
        + 16 * (1 + ca) * ((Cq - cq) + (CqP - cqP)) := by ring
  rw [e]
  have ha' := abs_le.mp ha
  have bA' := abs_le.mp bA
  have bQ' := abs_le.mp bQ
  have bQP' := abs_le.mp bQP
  have p1 : |(Ca - ca) * (16 * (Ca + ca) + 32 + 16 * (Cq + CqP))| ≤ 3 * (1 - ca) * 96 := by
    rw [abs_mul]
    exact mul_le_mul dA (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
  have p2 : |8 * (W - w)| ≤ 8 * (3 * (1 - w)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    exact mul_le_mul_of_nonneg_left dW (by norm_num)
  have p3 : |16 * (1 + ca) * ((Cq - cq) + (CqP - cqP))|
      ≤ 16 * 2 * (3 * (1 - cq) + 3 * (1 - cqP)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 16 * (1 + ca))]
    exact mul_le_mul (by linarith) ((abs_add_le _ _).trans (add_le_add dQ dQP))
      (abs_nonneg _) (by norm_num)
  have q1 := abs_le.mp p1
  have q2 := abs_le.mp p2
  have q3 := abs_le.mp p3
  rw [abs_le]
  constructor <;> linarith

/-- The summand of `redT3` at the side `2M` against the summand at the side `4M`, at matched
indices: the difference is at most `266400 (1/λ² + 1/λ′²)`. -/
theorem redT3_term_sub_le {P v X2 X4 l lP lN lNP : ℝ} (hP0 : 0 ≤ P) (hP4 : P ≤ 4)
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2) (hX4 : |X4| ≤ 144) (hX : |X2 - X4| ≤ 144 * (l + lP))
    (hvl : v ≤ l + lP) (hPl : P ≤ 5 / 4 * (l + lP)) (hl : 0 < l) (hlP : 0 < lP)
    (h1 : 2 * l ≤ lN) (h2 : lN ≤ 4 * l) (h3 : 4 * l - lN ≤ l ^ 2)
    (h4 : 2 / 5 * lP ≤ lNP) (h5 : lNP ≤ 4 * lP) (h6 : 4 * lP - lNP ≤ lP ^ 2) :
    |32 * (4 - P) * (2 - v) * X2 * v / (lN * lNP) ^ 2 - X4 * v / (l * lP) ^ 2|
      ≤ 266400 * (1 / l ^ 2 + 1 / lP ^ 2) := by
  obtain ⟨hA0, hA, hAB⟩ := inv_sq_matched_le hl hlP h1 h2 h3 h4 h5 h6
  have hllP : 0 < l * lP := mul_pos hl hlP
  have hs0 : 0 ≤ l + lP := by linarith
  have hsum := add_sq_mul_inv_le hl hlP
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 1 / (lN * lNP) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 / (16 * (l * lP)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 1 / (l * lP) ^ 2 := ⟨_, rfl⟩
  rw [← hAdef, ← hBdef, ← hudef] at hAB
  rw [← hAdef] at hA0
  rw [← hAdef, ← hudef] at hA
  rw [← hudef] at hsum
  have hu0 : 0 ≤ u := by
    rw [hudef]
    positivity
  have huB : u = 256 * B := by
    rw [hudef, hBdef]
    field_simp
    ring
  obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = 32 * (4 - P) * (2 - v) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by
    rw [hkdef]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hk1 : k ≤ 256 := by
    rw [hkdef]
    nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hv2)]
  have hk2 : 256 - k ≤ 32 * (2 * P + 4 * v) := by
    rw [hkdef]
    nlinarith [mul_nonneg hP0 hv0]
  have e : 32 * (4 - P) * (2 - v) * X2 * v / (lN * lNP) ^ 2 - X4 * v / (l * lP) ^ 2
      = v * ((k * (X2 - X4) - (256 - k) * X4) * A + 256 * X4 * (A - B)) := by
    have e1 : X4 * v / (l * lP) ^ 2 = X4 * v * u := by
      rw [hudef]
      ring
    have e2 : 32 * (4 - P) * (2 - v) * X2 * v / (lN * lNP) ^ 2 = k * X2 * v * A := by
      rw [hAdef, hkdef]
      ring
    rw [e1, e2, huB]
    ring
  have t1 : |k * (X2 - X4) - (256 - k) * X4| ≤ 66816 * (l + lP) := by
    have a1 : |k * (X2 - X4)| ≤ 256 * (144 * (l + lP)) := by
      rw [abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul hk1 hX (abs_nonneg _) (by norm_num)
    have a2 : |(256 - k) * X4| ≤ 32 * (2 * P + 4 * v) * 144 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 256 - k)]
      exact mul_le_mul hk2 hX4 (abs_nonneg _) (by positivity)
    have b1 := abs_le.mp a1
    have b2 := abs_le.mp a2
    rw [abs_le]
    constructor <;> linarith
  have t2 : |(k * (X2 - X4) - (256 - k) * X4) * A| ≤ 66816 * (l + lP) * (25 / 16 * u) := by
    rw [abs_mul, abs_of_nonneg hA0]
    exact mul_le_mul t1 hA hA0 (by positivity)
  have t3 : |256 * X4 * (A - B)| ≤ 256 * 144 * (25 / 32 * ((l + lP) * u)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hX4 (by norm_num)) hAB (abs_nonneg _)
      (by norm_num)
  have t4 : |(k * (X2 - X4) - (256 - k) * X4) * A + 256 * X4 * (A - B)|
      ≤ 133200 * ((l + lP) * u) := by
    have h := (abs_add_le ((k * (X2 - X4) - (256 - k) * X4) * A) (256 * X4 * (A - B))).trans
      (add_le_add t2 t3)
    linarith
  have hfin : v * (133200 * ((l + lP) * u)) ≤ 133200 * ((l + lP) ^ 2 * u) := by
    have h := mul_le_mul_of_nonneg_right hvl (mul_nonneg hs0 hu0)
    linarith
  rw [e, abs_mul, abs_of_nonneg hv0]
  calc v * |(k * (X2 - X4) - (256 - k) * X4) * A + 256 * X4 * (A - B)|
      ≤ v * (133200 * ((l + lP) * u)) := mul_le_mul_of_nonneg_left t4 hv0
    _ ≤ 133200 * ((l + lP) ^ 2 * u) := hfin
    _ ≤ 133200 * (2 * (1 / l ^ 2 + 1 / lP ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 266400 * (1 / l ^ 2 + 1 / lP ^ 2) := by ring

/-- The summand of `redT3`. -/
noncomputable def redT3Summand (K q a b c : ℕ) : ℝ :=
  chXiR K q a * (1 - cs K (4 * q + 4)) / (lamR K q a b c * lamR K (q + 1) a b c) ^ 2

theorem redT3_eq (K : ℕ) :
    redT3 K = p2R K / (4 * (K : ℝ) ^ 4) * boxSum K (redT3Summand K) := rfl

/-- Where the propagator's denominator is at least two the summand of `redT3` is at most
`72/λ′²`. -/
theorem abs_redT3Summand_le (K : ℕ) (hK : 0 < K) (q a b c : ℕ) (h2 : 2 ≤ lamR K q a b c) :
    |redT3Summand K q a b c| ≤ 72 / lamR K (q + 1) a b c ^ 2 := by
  have hlP := lamR_pos K hK (q + 1) a b c
  have hl : 0 < lamR K q a b c := by linarith
  have hX := abs_chXiR_le K q a
  have hw := abs_le.mp (abs_cs_le_one K (4 * q + 4))
  have hnum : |chXiR K q a * (1 - cs K (4 * q + 4))| ≤ 288 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - cs K (4 * q + 4))]
    have h := mul_le_mul hX (by linarith : 1 - cs K (4 * q + 4) ≤ 2) (by linarith)
      (by norm_num)
    linarith
  have hden : 4 * lamR K (q + 1) a b c ^ 2
      ≤ (lamR K q a b c * lamR K (q + 1) a b c) ^ 2 := by
    rw [mul_pow]
    have h4 : (2 : ℝ) ^ 2 ≤ lamR K q a b c ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    nlinarith [sq_nonneg (lamR K (q + 1) a b c)]
  have hpos : (0 : ℝ) < (lamR K q a b c * lamR K (q + 1) a b c) ^ 2 := by positivity
  unfold redT3Summand
  rw [abs_div, abs_of_pos hpos]
  have h := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 288) hnum
    (by positivity : (0 : ℝ) < 4 * lamR K (q + 1) a b c ^ 2) hden
  have e : (288 : ℝ) / (4 * lamR K (q + 1) a b c ^ 2) = 72 / lamR K (q + 1) a b c ^ 2 := by
    rw [show (288 : ℝ) = 4 * 72 by norm_num, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  rw [e] at h
  exact h

/-- The summands of `redT3` of the two sides at matched indices. -/
theorem redT3_matched_sub_le (M : ℕ) (hM : 2 ≤ M) (q a b c : ℕ) (hq : q < 2 * M)
    (ha : a < 2 * M) (hb : b < 2 * M) (hc : c < 2 * M) :
    |p2R (4 * M) / (4 * ((4 * M : ℕ) : ℝ) ^ 4)
          * redT3Summand (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
        - p2R (2 * M) / (4 * ((2 * M : ℕ) : ℝ) ^ 4) * redT3Summand (2 * M) q a b c|
      ≤ p2R (4 * M) / (1024 * (M : ℝ) ^ 4)
        * (266400
          * (1 / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
            + 1 / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
                (iotaIdx M c) ^ 2)) := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h4M : 0 < 4 * M := by omega
  obtain ⟨hlpos, hlPpos, g1, g2, g3, g4, g5, g6⟩ := lam_matched M hM q a b c hq ha hb hc
  have hx0 : ∀ n, 0 ≤ xR (4 * M) n := fun n ↦ xR_nonneg _ _
  have n1 := hx0 (iotaIdx M q)
  have n2 := hx0 (iotaIdx M q + 1)
  have n3 := hx0 (iotaIdx M a)
  have n4 := hx0 (iotaIdx M b)
  have n5 := hx0 (iotaIdx M c)
  have hv := one_sub_cs_sum_le (4 * M) (iotaIdx M q)
  have p1 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hq)
  have p2 := p2R_le_ten_mul_xR_succ (4 * M) _ (iotaIdx_lt hq)
  have p3 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt ha)
  have p4 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hb)
  have p5 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hc)
  have hP0 := p2R_nonneg (4 * M)
  have hP4 : p2R (4 * M) ≤ 4 := by
    have h := (abs_le.mp (abs_cs_le_one (4 * M) 2)).1
    unfold p2R
    linarith
  have bca := abs_cs_le_one (4 * M) (2 * iotaIdx M a + 1)
  have bcq := abs_cs_le_one (4 * M) (2 * iotaIdx M q + 1)
  have bcqP := abs_cs_le_one (4 * M) (2 * iotaIdx M q + 3)
  have bw := abs_cs_le_one (4 * M) (4 * iotaIdx M q + 4)
  have ecs : cs (2 * M) (2 * a + 1) = 2 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 - 1 :=
    cs_matched M hM0 a 1
  have ecq : cs (2 * M) (2 * q + 1) = 2 * cs (4 * M) (2 * iotaIdx M q + 1) ^ 2 - 1 :=
    cs_matched M hM0 q 1
  have ecqP : cs (2 * M) (2 * q + 3) = 2 * cs (4 * M) (2 * iotaIdx M q + 3) ^ 2 - 1 :=
    cs_matched M hM0 q 3
  have ecw := cs_matched_four M hM0 q
  have eP := p2R_half M
  have exa : xR (4 * M) (iotaIdx M a) = 2 - 2 * cs (4 * M) (2 * iotaIdx M a + 1) := rfl
  have exq : xR (4 * M) (iotaIdx M q) = 2 - 2 * cs (4 * M) (2 * iotaIdx M q + 1) := rfl
  have exqP : xR (4 * M) (iotaIdx M q + 1) = 2 - 2 * cs (4 * M) (2 * iotaIdx M q + 3) := by
    have e2 : 2 * (iotaIdx M q + 1) + 1 = 2 * iotaIdx M q + 3 := by ring
    unfold xR
    rw [e2]
  have el : lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = xR (4 * M) (iotaIdx M q) + xR (4 * M) (iotaIdx M a) + xR (4 * M) (iotaIdx M b)
        + xR (4 * M) (iotaIdx M c) := rfl
  have elP : lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = xR (4 * M) (iotaIdx M q + 1) + xR (4 * M) (iotaIdx M a) + xR (4 * M) (iotaIdx M b)
        + xR (4 * M) (iotaIdx M c) := rfl
  have ec2 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by
    push_cast
    ring
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  -- the two summands in the common normalisation
  have t4 : p2R (4 * M) / (4 * ((4 * M : ℕ) : ℝ) ^ 4)
        * redT3Summand (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = p2R (4 * M) / (1024 * (M : ℝ) ^ 4)
        * ((16 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 + 32 * cs (4 * M) (2 * iotaIdx M a + 1)
              + 24 - 8 * cs (4 * M) (4 * iotaIdx M q + 4)
              + 16 * (1 + cs (4 * M) (2 * iotaIdx M a + 1))
                * (cs (4 * M) (2 * iotaIdx M q + 1) + cs (4 * M) (2 * iotaIdx M q + 3)))
            * (1 - cs (4 * M) (4 * iotaIdx M q + 4))
          / (lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
            * lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
                (iotaIdx M c)) ^ 2) := by
    unfold redT3Summand chXiR
    rw [ec4]
    field_simp
    ring
  have t2 : p2R (2 * M) / (4 * ((2 * M : ℕ) : ℝ) ^ 4) * redT3Summand (2 * M) q a b c
      = p2R (4 * M) / (1024 * (M : ℝ) ^ 4)
        * (32 * (4 - p2R (4 * M)) * (2 - (1 - cs (4 * M) (4 * iotaIdx M q + 4)))
            * (16 * (2 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 - 1) ^ 2
              + 32 * (2 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 - 1) + 24
              - 8 * (2 * cs (4 * M) (4 * iotaIdx M q + 4) ^ 2 - 1)
              + 16 * (1 + (2 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 - 1))
                * ((2 * cs (4 * M) (2 * iotaIdx M q + 1) ^ 2 - 1)
                  + (2 * cs (4 * M) (2 * iotaIdx M q + 3) ^ 2 - 1)))
            * (1 - cs (4 * M) (4 * iotaIdx M q + 4))
          / (lamR (2 * M) q a b c * lamR (2 * M) (q + 1) a b c) ^ 2) := by
    unfold redT3Summand chXiR
    rw [ecs, ecq, ecqP, ecw, eP, ec2]
    field_simp
    ring
  have hXd := chXi_matched_sub_le bca bcq bcqP bw
  have hX4 : |16 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 + 32 * cs (4 * M) (2 * iotaIdx M a + 1)
        + 24 - 8 * cs (4 * M) (4 * iotaIdx M q + 4)
        + 16 * (1 + cs (4 * M) (2 * iotaIdx M a + 1))
          * (cs (4 * M) (2 * iotaIdx M q + 1) + cs (4 * M) (2 * iotaIdx M q + 3))| ≤ 144 :=
    abs_chXiR_le (4 * M) (iotaIdx M q) (iotaIdx M a)
  have hw' := abs_le.mp bw
  have hv0 : (0 : ℝ) ≤ 1 - cs (4 * M) (4 * iotaIdx M q + 4) := by linarith
  have hv2 : 1 - cs (4 * M) (4 * iotaIdx M q + 4) ≤ 2 := by linarith
  have key := redT3_term_sub_le hP0 hP4 hv0 hv2 hX4
    (hXd.trans (by linarith)) (by linarith) (by linarith) hlpos hlPpos g1 g2 g3 g4 g5 g6
  have hk : 0 ≤ p2R (4 * M) / (1024 * (M : ℝ) ^ 4) := by positivity
  rw [t4, t2, ← mul_sub, abs_mul, abs_of_nonneg hk, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left key hk

/-- `AH15` (`abs_redT3_doubling_le`). THE THIRD REDUCED TERM UNDER A DOUBLING OF THE SIDE: at
every `M ≥ 2`, `|redT3 (4M) − redT3 (2M)| ≤ 8330 p̂²(4M) (1 + log 4M)⁴`. -/
theorem abs_redT3_doubling_le (M : ℕ) (hM : 2 ≤ M) :
    |redT3 (4 * M) - redT3 (2 * M)|
      ≤ 8330 * p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h4M : 0 < 4 * M := by omega
  have hP0 := p2R_nonneg (4 * M)
  have hS := boxSum_inv_lamR_sq_four_mul_le M (by omega)
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have h := abs_boxSum_doubling_le M hM (redT3Summand (4 * M)) (redT3Summand (2 * M))
    (p2R (4 * M) / (4 * ((4 * M : ℕ) : ℝ) ^ 4)) (p2R (2 * M) / (4 * ((2 * M : ℕ) : ℝ) ^ 4))
    72 (p2R (4 * M) / (1024 * (M : ℝ) ^ 4) * 266400) (by positivity) (by norm_num)
    (by positivity)
    (fun q a b c h2 ↦ abs_redT3Summand_le (4 * M) h4M q a b c h2)
    (fun q a b c hq ha hb hc ↦
      (redT3_matched_sub_le M hM q a b c hq ha hb hc).trans (le_of_eq (by ring)))
  rw [redT3_eq, redT3_eq]
  refine h.trans ?_
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = p2R (4 * M) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    positivity
  rw [← hSdef, ← hLdef] at hS
  rw [← hSdef, ← hLdef, ← hPdef, ec4]
  rw [← hPdef] at hP0
  have hk : 0 ≤ 4 * (P / (4 * (4 * (M : ℝ)) ^ 4)) * 72
      + 2 * (P / (1024 * (M : ℝ) ^ 4) * 266400) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hS hk
  have e : (4 * (P / (4 * (4 * (M : ℝ)) ^ 4)) * 72 + 2 * (P / (1024 * (M : ℝ) ^ 4) * 266400))
        * (16 * (M : ℝ) ^ 4 * L)
      = 16659 / 2 * (P * L) := by
    field_simp
    ring
  have hPL := mul_nonneg hP0 hL0
  linarith


/-! ### The term of the squared difference under a doubling of the side -/

theorem cs_mul_add_sn_mul (K q : ℕ) :
    cs K (2 * q + 1) * cs K (2 * q + 3) + sn K (2 * q + 1) * sn K (2 * q + 3) = cs K 2 := by
  have e : Real.pi * ((2 : ℕ) : ℝ) / (K : ℝ)
      = Real.pi * ((2 * q + 3 : ℕ) : ℝ) / (K : ℝ)
        - Real.pi * ((2 * q + 1 : ℕ) : ℝ) / (K : ℝ) := by
    push_cast
    ring
  unfold cs sn
  rw [e, Real.cos_sub]
  ring

/-- The square of the difference of the sines at two neighbouring momenta. -/
theorem sn_diff_sq (K q : ℕ) :
    (sn K (2 * q + 1) - sn K (2 * q + 3)) ^ 2 = (1 + cs K (4 * q + 4)) * (1 - cs K 2) := by
  have h1 := cs_diff_sq K q
  have h2 := cs_mul_add_sn_mul K q
  have h3 := sn_sq K (2 * q + 1)
  have h4 := sn_sq K (2 * q + 3)
  linear_combination h3 + h4 - 2 * h2 - h1

theorem xR_succ_eq (K q : ℕ) : xR K (q + 1) = 2 - 2 * cs K (2 * q + 3) := by
  have e2 : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
  unfold xR
  rw [e2]

theorem lamR_succ_sub (K q a b c : ℕ) :
    lamR K (q + 1) a b c - lamR K q a b c = 2 * (cs K (2 * q + 1) - cs K (2 * q + 3)) := by
  rw [lamR_eq_xR, lamR_eq_xR, xR_succ_eq]
  unfold xR
  ring

theorem one_sub_cs_sq_le_xR (K n : ℕ) : 1 - cs K (2 * n + 1) ^ 2 ≤ xR K n := by
  unfold xR
  nlinarith [sq_nonneg (1 - cs K (2 * n + 1))]

theorem sn_succ_sq_le_xR (K q : ℕ) : sn K (2 * q + 3) ^ 2 ≤ xR K (q + 1) := by
  rw [sn_sq, xR_succ_eq]
  nlinarith [sq_nonneg (1 - cs K (2 * q + 3))]

/-- The square of a two-point difference of `s/λ²`. -/
theorem two_point_sq_le_gen {s s' l lP : ℝ} (hl : 0 < l) (hlP : 0 < lP) :
    (s / l ^ 2 - s' / lP ^ 2) ^ 2
      ≤ 2 * ((s - s') ^ 2 / l ^ 4)
        + 2 * (s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2 / (l ^ 4 * lP ^ 4)) := by
  have e : s / l ^ 2 - s' / lP ^ 2
      = (s - s') / l ^ 2 + s' * ((lP - l) * (l + lP)) / (l ^ 2 * lP ^ 2) := by
    field_simp
    ring
  have eX : ((s - s') / l ^ 2) ^ 2 = (s - s') ^ 2 / l ^ 4 := by
    rw [div_pow]
    congr 1
    ring
  have eY : (s' * ((lP - l) * (l + lP)) / (l ^ 2 * lP ^ 2)) ^ 2
      = s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2 / (l ^ 4 * lP ^ 4) := by
    rw [div_pow]
    congr 1 <;> ring
  rw [e, ← eX, ← eY]
  nlinarith [sq_nonneg ((s - s') / l ^ 2 - s' * ((lP - l) * (l + lP)) / (l ^ 2 * lP ^ 2))]

/-- The two-point difference where the first propagator's denominator is at least two. -/
theorem far_two_point_le {y s s' l lP P : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hyP : y ≤ lP)
    (hs : (s - s') ^ 2 ≤ P) (hs' : s' ^ 2 ≤ lP) (hd : (lP - l) ^ 2 ≤ 4 * P)
    (hl2 : 2 ≤ l) (hl16 : l ≤ 16) (hlP : 0 < lP) (hlP16 : lP ≤ 16) (hP : 0 ≤ P) :
    y * (s / l ^ 2 - s' / lP ^ 2) ^ 2 ≤ 544 * P / lP ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hl4 : (2 : ℝ) ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ (by norm_num) hl2 4
  norm_num at hl4
  have base := two_point_sq_le_gen (s := s) (s' := s') hl0 hlP
  have t1 : y * (2 * ((s - s') ^ 2 / l ^ 4)) ≤ 32 * P / lP ^ 2 := by
    have a1 : (s - s') ^ 2 / l ^ 4 ≤ P / 16 := div_le_div₀ hP hs (by norm_num) hl4
    have a2 : P / 16 ≤ 16 * P / lP ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h256 : lP ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ hlP.le hlP16 2
      have := mul_le_mul_of_nonneg_left h256 hP
      linarith
    have a3 : 0 ≤ (s - s') ^ 2 / l ^ 4 := by positivity
    have a4 : y * ((s - s') ^ 2 / l ^ 4) ≤ (s - s') ^ 2 / l ^ 4 := mul_le_of_le_one_left a3 hy1
    have e : 32 * P / lP ^ 2 = 2 * (16 * P / lP ^ 2) := by ring
    rw [e]
    linarith
  have t2 : y * (2 * (s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2 / (l ^ 4 * lP ^ 4)))
      ≤ 512 * P / lP ^ 2 := by
    have b1 : (l + lP) ^ 2 ≤ (32 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at b1
    have b2 : s' ^ 2 * (lP - l) ^ 2 ≤ lP * (4 * P) := mul_le_mul hs' hd (sq_nonneg _) hlP.le
    have b3 : s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2 ≤ lP * (4 * P) * 1024 :=
      mul_le_mul b2 b1 (sq_nonneg _) (by positivity)
    have hnum : y * (s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2) ≤ lP * (lP * (4 * P) * 1024) :=
      mul_le_mul hyP b3 (by positivity) hlP.le
    have hden : 16 * lP ^ 4 ≤ l ^ 4 * lP ^ 4 :=
      mul_le_mul_of_nonneg_right hl4 (by positivity)
    have h := div_le_div₀ (by positivity : (0 : ℝ) ≤ lP * (lP * (4 * P) * 1024)) hnum
      (by positivity : (0 : ℝ) < 16 * lP ^ 4) hden
    have e1 : y * (2 * (s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2 / (l ^ 4 * lP ^ 4)))
        = 2 * (y * (s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2) / (l ^ 4 * lP ^ 4)) := by ring
    have e2 : lP * (lP * (4 * P) * 1024) / (16 * lP ^ 4) = 256 * P / lP ^ 2 := by
      field_simp
      ring
    have e3 : 512 * P / lP ^ 2 = 2 * (256 * P / lP ^ 2) := by ring
    rw [e1, e3]
    rw [e2] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left base hy0
  have e : 544 * P / lP ^ 2 = 32 * P / lP ^ 2 + 512 * P / lP ^ 2 := by ring
  rw [e]
  linarith

/-- The summand of `redT4`. -/
noncomputable def redT4Summand (K q a b c : ℕ) : ℝ :=
  (1 - cs K (2 * a + 1) ^ 2)
    * (sn K (2 * q + 1) / lamR K q a b c ^ 2
      - sn K (2 * q + 3) / lamR K (q + 1) a b c ^ 2) ^ 2

theorem redT4_eq (K : ℕ) :
    redT4 K = -(32 / (K : ℝ) ^ 4) * boxSum K (redT4Summand K) := rfl

/-- Where the propagator's denominator is at least two the summand of `redT4` is at most
`544 p̂²/λ′²`. -/
theorem abs_redT4Summand_le (K : ℕ) (hK : 0 < K) (q a b c : ℕ) (h2 : 2 ≤ lamR K q a b c) :
    |redT4Summand K q a b c| ≤ 544 * p2R K / lamR K (q + 1) a b c ^ 2 := by
  have hlP := lamR_pos K hK (q + 1) a b c
  have hx0 : ∀ n, 0 ≤ xR K n := fun n ↦ xR_nonneg _ _
  have hx4 : ∀ n, xR K n ≤ 4 := fun n ↦ xR_le_four _ _
  have el : lamR K q a b c = xR K q + xR K a + xR K b + xR K c := rfl
  have elP : lamR K (q + 1) a b c = xR K (q + 1) + xR K a + xR K b + xR K c := rfl
  have hcd := cs_diff_sq K q
  have hsd := sn_diff_sq K q
  have hsP := sn_succ_sq_le_xR K q
  have hya := one_sub_cs_sq_le_xR K a
  have bw := abs_le.mp (abs_cs_le_one K (4 * q + 4))
  have hP0 := p2R_nonneg K
  have eP2 : 1 - cs K 2 = p2R K / 2 := by
    unfold p2R
    ring
  have hy0 : 0 ≤ 1 - cs K (2 * a + 1) ^ 2 := by linarith [cs_sq_le_one K (2 * a + 1)]
  have hy1 : 1 - cs K (2 * a + 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (cs K (2 * a + 1))]
  have hs' : (sn K (2 * q + 1) - sn K (2 * q + 3)) ^ 2 ≤ p2R K := by
    rw [hsd, eP2]
    have h := mul_le_mul_of_nonneg_right (by linarith : 1 + cs K (4 * q + 4) ≤ 2)
      (by linarith : (0 : ℝ) ≤ p2R K / 2)
    linarith
  have hd' : (lamR K (q + 1) a b c - lamR K q a b c) ^ 2 ≤ 4 * p2R K := by
    rw [lamR_succ_sub, mul_pow, hcd, eP2]
    have h := mul_le_mul_of_nonneg_right (by linarith : 1 - cs K (4 * q + 4) ≤ 2)
      (by linarith : (0 : ℝ) ≤ p2R K / 2)
    linarith
  have n1 := hx0 q
  have n2 := hx0 (q + 1)
  have n3 := hx0 a
  have n4 := hx0 b
  have n5 := hx0 c
  have m1 := hx4 q
  have m2 := hx4 (q + 1)
  have m3 := hx4 a
  have m4 := hx4 b
  have m5 := hx4 c
  have key := far_two_point_le hy0 hy1
    (by linarith : 1 - cs K (2 * a + 1) ^ 2 ≤ lamR K (q + 1) a b c) hs'
    (by linarith : sn K (2 * q + 3) ^ 2 ≤ lamR K (q + 1) a b c) hd' h2 (by linarith) hlP
    (by linarith) hP0
  unfold redT4Summand
  rw [abs_of_nonneg (mul_nonneg hy0 (sq_nonneg _))]
  exact key

/-- Two positive numbers whose squared difference is at most five times each of them times
their sum are within a factor eight of one another. -/
theorem comparable_of_sq_le {l lP : ℝ} (hl : 0 < l) (hlP : 0 < lP)
    (h1 : (lP - l) ^ 2 ≤ 5 * l * (l + lP)) (h2 : (lP - l) ^ 2 ≤ 5 * lP * (l + lP)) :
    lP ≤ 8 * l ∧ l ≤ 8 * lP := by
  constructor
  · by_contra h
    have h' : 8 * l < lP := lt_of_not_ge h
    nlinarith [mul_pos (sub_pos.mpr h') (by linarith : (0 : ℝ) < lP - l),
      mul_pos hl (sub_pos.mpr h'), mul_pos hl hl]
  · by_contra h
    have h' : 8 * lP < l := lt_of_not_ge h
    nlinarith [mul_pos (sub_pos.mpr h') (by linarith : (0 : ℝ) < l - lP),
      mul_pos hlP (sub_pos.mpr h'), mul_pos hlP hlP]

/-- The two-point difference of `s/λ²` at comparable propagators: its square is at most
`2918 P/λ⁴`. -/
theorem two_point_sq_le {s s' l lP P : ℝ} (hl : 0 < l) (hlP : 0 < lP) (hP : 0 ≤ P)
    (hs : (s - s') ^ 2 ≤ P) (hs' : s' ^ 2 ≤ lP) (hd : (lP - l) ^ 2 ≤ 2 * (l + lP) * P)
    (hc : l ≤ 8 * lP) :
    (s / l ^ 2 - s' / lP ^ 2) ^ 2 ≤ 2918 * P / l ^ 4 := by
  have base := two_point_sq_le_gen (s := s) (s' := s') hl hlP
  have a1 : (s - s') ^ 2 / l ^ 4 ≤ P / l ^ 4 := div_le_div_of_nonneg_right hs (by positivity)
  have a2 : s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2 / (l ^ 4 * lP ^ 4) ≤ 1458 * P / l ^ 4 := by
    have b1 : s' ^ 2 * (lP - l) ^ 2 ≤ lP * (2 * (l + lP) * P) :=
      mul_le_mul hs' hd (sq_nonneg _) hlP.le
    have b2 : s' ^ 2 * (lP - l) ^ 2 * (l + lP) ^ 2
        ≤ lP * (2 * (l + lP) * P) * (l + lP) ^ 2 :=
      mul_le_mul_of_nonneg_right b1 (sq_nonneg _)
    have b3 : (l + lP) ^ 3 ≤ 729 * lP ^ 3 := by
      calc (l + lP) ^ 3 ≤ (9 * lP) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ = 729 * lP ^ 3 := by ring
    have b4 : lP * (2 * (l + lP) * P) * (l + lP) ^ 2 ≤ 1458 * P * lP ^ 4 := by
      have h := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ 2 * P * lP)
      calc lP * (2 * (l + lP) * P) * (l + lP) ^ 2 = 2 * P * lP * (l + lP) ^ 3 := by ring
        _ ≤ 2 * P * lP * (729 * lP ^ 3) := h
        _ = 1458 * P * lP ^ 4 := by ring
    have h := div_le_div_of_nonneg_right (b2.trans b4)
      (by positivity : (0 : ℝ) ≤ l ^ 4 * lP ^ 4)
    rw [mul_div_mul_right (1458 * P) (l ^ 4) (pow_ne_zero 4 hlP.ne')] at h
    exact h
  have e : 2918 * P / l ^ 4 = 2 * (P / l ^ 4) + 2 * (1458 * P / l ^ 4) := by ring
  rw [e]
  linarith

/-- The ratios `4λ/λ_N` of the propagators of the two sides at the two neighbouring momenta. -/
theorem tau_facts {l lP lN lNP d : ℝ} (hl : 0 < l) (hlP : 0 < lP)
    (h1 : 2 * l ≤ lN) (h2 : lN ≤ 4 * l) (h3 : 4 * l - lN ≤ l ^ 2)
    (h4 : 2 / 5 * lP ≤ lNP) (h5 : lNP ≤ 4 * lP)
    (hx : |l * lNP - lP * lN| ≤ 2 * |d| * (l * lP)) :
    1 ≤ 4 * l / lN ∧ 4 * l / lN ≤ 2 ∧ 4 * l / lN - 1 ≤ l / 2
      ∧ 1 ≤ 4 * lP / lNP ∧ 4 * lP / lNP ≤ 10
      ∧ |4 * l / lN - 4 * lP / lNP| ≤ 10 * |d| := by
  have hlN : 0 < lN := by linarith
  have hlNP : 0 < lNP := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hlN]
    linarith
  · rw [div_le_iff₀ hlN]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hlN]
    nlinarith [mul_le_mul_of_nonneg_left h1 hl.le]
  · rw [le_div_iff₀ hlNP]
    linarith
  · rw [div_le_iff₀ hlNP]
    linarith
  · have e : 4 * l / lN - 4 * lP / lNP = 4 * (l * lNP - lP * lN) / (lN * lNP) := by
      field_simp
    rw [e, abs_div, abs_mul, abs_of_pos (mul_pos hlN hlNP),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), div_le_iff₀ (mul_pos hlN hlNP)]
    have hprod : 4 / 5 * (l * lP) ≤ lN * lNP := by
      have h := mul_le_mul h1 h4 (by positivity) hlN.le
      linarith
    have h10 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 10 * |d|)
    linarith

/-- The factors `φ = c₂ c₁ (4λ/λ_N)²` at the two neighbouring momenta. -/
theorem phi_facts {ca cq cqP t tP d l : ℝ} (hca0 : 0 ≤ ca) (hca1 : ca ≤ 1)
    (hcq0 : 0 ≤ cq) (hcq1 : cq ≤ 1) (hcqP : |cqP| ≤ 1)
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) (ht3 : t - 1 ≤ l / 2) (htP1 : 1 ≤ tP) (htP2 : tP ≤ 10)
    (htt : |t - tP| ≤ 10 * |d|) (hd : d = cq - cqP) (hl : (1 - ca) + (1 - cq) ≤ l / 2) :
    |ca * cq * t ^ 2 - 1| ≤ 3 / 2 * l ∧ 0 ≤ ca * cq * t ^ 2 ∧ ca * cq * t ^ 2 ≤ 4
      ∧ |ca * cq * t ^ 2 - ca * cqP * tP ^ 2| ≤ 124 * |d| := by
  have hm0 : 0 ≤ ca * cq := mul_nonneg hca0 hcq0
  have hm1 : ca * cq ≤ 1 := by
    have h := mul_le_mul hca1 hcq1 hcq0 (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hm2 : 1 - ca * cq ≤ l / 2 := by
    have h := mul_nonneg (sub_nonneg.mpr hca1) (sub_nonneg.mpr hcq1)
    nlinarith
  have ht0 : 0 ≤ t ^ 2 - 1 := by nlinarith
  have ht4 : t ^ 2 - 1 ≤ 3 / 2 * l := by
    have h := mul_le_mul ht3 (by linarith : t + 1 ≤ 3) (by linarith) (by linarith)
    nlinarith
  have ht5 : t ^ 2 ≤ 4 := by nlinarith
  have hmt0 : 0 ≤ ca * cq * (t ^ 2 - 1) := mul_nonneg hm0 ht0
  have hmt1 : ca * cq * (t ^ 2 - 1) ≤ t ^ 2 - 1 := mul_le_of_le_one_left ht0 hm1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith
  · exact mul_nonneg hm0 (by positivity)
  · calc ca * cq * t ^ 2 ≤ 1 * 4 := mul_le_mul hm1 ht5 (by positivity) (by norm_num)
      _ = 4 := by norm_num
  · have e : ca * cq * t ^ 2 - ca * cqP * tP ^ 2
        = ca * (d * t ^ 2 + cqP * ((t - tP) * (t + tP))) := by
      rw [hd]
      ring
    rw [e, abs_mul, abs_of_nonneg hca0]
    have b1 : |d * t ^ 2| ≤ |d| * 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
      exact mul_le_mul_of_nonneg_left ht5 (abs_nonneg _)
    have b2 : |cqP * ((t - tP) * (t + tP))| ≤ 1 * (10 * |d| * 12) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t + tP)]
      exact mul_le_mul hcqP (mul_le_mul htt (by linarith) (by linarith) (by positivity))
        (mul_nonneg (abs_nonneg _) (by linarith)) (by norm_num)
    have b3 := (abs_add_le (d * t ^ 2) (cqP * ((t - tP) * (t + tP)))).trans
      (add_le_add b1 b2)
    calc ca * |d * t ^ 2 + cqP * ((t - tP) * (t + tP))|
        ≤ 1 * (|d| * 4 + 1 * (10 * |d| * 12)) :=
          mul_le_mul hca1 b3 (abs_nonneg _) (by norm_num)
      _ = 124 * |d| := by ring

/-- The cross term of the propagators of the two sides at the two neighbouring momenta. -/
theorem cross_matched_le {xq xqP xa xb xc d : ℝ} (hq0 : 0 ≤ xq) (hqP0 : 0 ≤ xqP)
    (ha0 : 0 ≤ xa) (hb0 : 0 ≤ xb) (hc0 : 0 ≤ xc) (hd : xqP - xq = 2 * d) :
    |(xq + xa + xb + xc)
          * (xqP * (4 - xqP) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc))
        - (xqP + xa + xb + xc)
          * (xq * (4 - xq) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc))|
      ≤ 2 * |d| * ((xq + xa + xb + xc) * (xqP + xa + xb + xc)) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ,
      T = xq * xqP + (xa + xb + xc) * (xq + xqP) - (xa ^ 2 + xb ^ 2 + xc ^ 2) := ⟨_, rfl⟩
  have e : (xq + xa + xb + xc)
          * (xqP * (4 - xqP) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc))
        - (xqP + xa + xb + xc)
          * (xq * (4 - xq) + xa * (4 - xa) + xb * (4 - xb) + xc * (4 - xc))
      = -(2 * d) * T := by
    rw [hT]
    linear_combination
      (-(xq * xqP + (xa + xb + xc) * (xq + xqP) - (xa ^ 2 + xb ^ 2 + xc ^ 2))) * hd
  have hT1 : |T| ≤ (xq + xa + xb + xc) * (xqP + xa + xb + xc) := by
    rw [hT, abs_le]
    constructor <;>
      nlinarith [mul_nonneg hq0 hqP0, mul_nonneg hq0 ha0, mul_nonneg hq0 hb0,
        mul_nonneg hq0 hc0, mul_nonneg hqP0 ha0, mul_nonneg hqP0 hb0, mul_nonneg hqP0 hc0,
        mul_nonneg ha0 hb0, mul_nonneg ha0 hc0, mul_nonneg hb0 hc0, sq_nonneg xa,
        sq_nonneg xb, sq_nonneg xc]
  rw [e, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hT1 (by positivity)

/-- The difference of two squares `y (φ V + U)² − y V²` with `φ` near one. -/
theorem sq_diff_assembly {y phi V U l Vb E : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hyl : y ≤ l)
    (hl : 0 < l) (hphi1 : |phi - 1| ≤ 3 / 2 * l) (hphi0 : 0 ≤ phi) (hphi4 : phi ≤ 4)
    (hV : V ^ 2 ≤ Vb) (hU : U ^ 2 ≤ E) :
    |y * (phi * V + U) ^ 2 - y * V ^ 2| ≤ 47 / 2 * (l ^ 2 * Vb) + 2 * E := by
  have hVb : 0 ≤ Vb := (sq_nonneg V).trans hV
  have hE : 0 ≤ E := (sq_nonneg U).trans hU
  have e : y * (phi * V + U) ^ 2 - y * V ^ 2
      = y * ((phi - 1) * (phi + 1) * V ^ 2) + 2 * (y * phi * V) * U + y * U ^ 2 := by ring
  have b1 : |y * ((phi - 1) * (phi + 1) * V ^ 2)| ≤ l * (3 / 2 * l * 5 * Vb) := by
    rw [abs_mul, abs_of_nonneg hy0, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg V),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ phi + 1)]
    exact mul_le_mul hyl
      (mul_le_mul (mul_le_mul hphi1 (by linarith) (by linarith) (by positivity)) hV
        (sq_nonneg V) (by positivity))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (sq_nonneg V)) hl.le
  have b2 : |2 * (y * phi * V) * U| ≤ l ^ 2 * (16 * Vb) + E := by
    have h1 : |2 * (y * phi * V) * U| ≤ (y * phi * V) ^ 2 + U ^ 2 := by
      rw [abs_le]
      constructor <;>
        nlinarith [sq_nonneg (y * phi * V - U), sq_nonneg (y * phi * V + U)]
    have h2 : (y * phi * V) ^ 2 ≤ l ^ 2 * (16 * Vb) := by
      have e2 : (y * phi * V) ^ 2 = y ^ 2 * (phi ^ 2 * V ^ 2) := by ring
      rw [e2]
      have hy2 : y ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hy0 hyl 2
      have hp2 : phi ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ hphi0 hphi4 2
      norm_num at hp2
      exact mul_le_mul hy2 (mul_le_mul hp2 hV (sq_nonneg V) (by norm_num))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith
  have b3 : |y * U ^ 2| ≤ E := by
    rw [abs_of_nonneg (mul_nonneg hy0 (sq_nonneg U))]
    calc y * U ^ 2 ≤ 1 * E := mul_le_mul hy1 hU (sq_nonneg U) (by norm_num)
      _ = E := one_mul E
  rw [e]
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have c3 := abs_le.mp b3
  rw [abs_le]
  constructor <;> linarith

/-- The summand of `redT4` at the side `2M` against the summand at the side `4M`, at matched
indices: the difference is at most `138384 P (1/λ² + 1/λ′²)`. -/
theorem redT4_term_sub_le {ca cq cqP sq sqP l lP lN lNP P : ℝ}
    (hca0 : 0 ≤ ca) (hca1 : ca ≤ 1) (hcq0 : 0 ≤ cq) (hcq1 : cq ≤ 1) (hcqP : |cqP| ≤ 1)
    (hsd : (sq - sqP) ^ 2 ≤ P) (hsP : sqP ^ 2 ≤ lP)
    (hd2 : (cq - cqP) ^ 2 ≤ (l + lP) * P / 2) (hdiff : lP - l = 2 * (cq - cqP))
    (hPl : P ≤ 5 / 2 * l) (hPlP : P ≤ 5 / 2 * lP) (hP0 : 0 ≤ P)
    (hcl : (1 - ca) + (1 - cq) ≤ l / 2) (hyl : 1 - ca ^ 2 ≤ l)
    (hl : 0 < l) (hlP : 0 < lP)
    (h1 : 2 * l ≤ lN) (h2 : lN ≤ 4 * l) (h3 : 4 * l - lN ≤ l ^ 2)
    (h4 : 2 / 5 * lP ≤ lNP) (h5 : lNP ≤ 4 * lP)
    (hx : |l * lNP - lP * lN| ≤ 2 * |cq - cqP| * (l * lP)) :
    |(1 - ca ^ 2) * (sq / l ^ 2 - sqP / lP ^ 2) ^ 2
        - 16 * ((1 - (2 * ca ^ 2 - 1) ^ 2)
          * (2 * sq * cq / lN ^ 2 - 2 * sqP * cqP / lNP ^ 2) ^ 2)|
      ≤ 138384 * P * (1 / l ^ 2 + 1 / lP ^ 2) := by
  have hlN : 0 < lN := by linarith
  have hlNP : 0 < lNP := by linarith
  have hca2 : ca ^ 2 ≤ 1 := pow_le_one₀ hca0 hca1
  have hs0 : 0 ≤ l + lP := by linarith
  -- the two propagators are comparable
  have hdd : (lP - l) ^ 2 ≤ 2 * (l + lP) * P := by
    have e : (2 * (cq - cqP)) ^ 2 = 4 * (cq - cqP) ^ 2 := by ring
    rw [hdiff, e]
    linarith
  have hk1 := mul_le_mul_of_nonneg_left hPl (by linarith : (0 : ℝ) ≤ 2 * (l + lP))
  have hk2 := mul_le_mul_of_nonneg_left hPlP (by linarith : (0 : ℝ) ≤ 2 * (l + lP))
  obtain ⟨hc1, hc2⟩ := comparable_of_sq_le hl hlP (by linarith) (by linarith)
  -- the two-point difference at the side `4M`
  have hD4 := two_point_sq_le hl hlP hP0 hsd hsP hdd hc2
  -- the ratios and the factors
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tau_facts hl hlP h1 h2 h3 h4 h5 hx
  obtain ⟨f1, f2, f3, f4⟩ :=
    phi_facts hca0 hca1 hcq0 hcq1 hcqP t1 t2 t3 t4 t5 t6 rfl hcl
  -- the term of the difference of the factors
  have hU : ((ca * cq * (4 * l / lN) ^ 2 - ca * cqP * (4 * lP / lNP) ^ 2)
        * (sqP / lP ^ 2)) ^ 2 ≤ 69192 * P / lP ^ 2 := by
    rw [mul_pow, div_pow sqP (lP ^ 2) 2]
    have q1 : (ca * cq * (4 * l / lN) ^ 2 - ca * cqP * (4 * lP / lNP) ^ 2) ^ 2
        ≤ (124 * |cq - cqP|) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) f4 2
      rwa [sq_abs] at h
    have q2 : (124 * |cq - cqP|) ^ 2 = 15376 * (cq - cqP) ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    have a1 : (ca * cq * (4 * l / lN) ^ 2 - ca * cqP * (4 * lP / lNP) ^ 2) ^ 2
        ≤ 15376 * ((l + lP) * P / 2) := by
      have h := mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 15376)
      linarith
    have a2 : sqP ^ 2 / (lP ^ 2) ^ 2 ≤ lP / (lP ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right hsP (by positivity)
    have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
    refine a3.trans ?_
    have e1 : 15376 * ((l + lP) * P / 2) * (lP / (lP ^ 2) ^ 2)
        = 7688 * ((l + lP) * P * lP) / lP ^ 4 := by ring
    have e2 : 69192 * P / lP ^ 2 = 7688 * (9 * lP * P * lP) / lP ^ 4 := by
      field_simp
      ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h9 : (l + lP) * P * lP ≤ 9 * lP * P * lP :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0) hlP.le
    linarith
  have key := sq_diff_assembly (y := 1 - ca ^ 2) (phi := ca * cq * (4 * l / lN) ^ 2)
    (V := sq / l ^ 2 - sqP / lP ^ 2)
    (U := (ca * cq * (4 * l / lN) ^ 2 - ca * cqP * (4 * lP / lNP) ^ 2) * (sqP / lP ^ 2))
    (l := l) (Vb := 2918 * P / l ^ 4) (E := 69192 * P / lP ^ 2)
    (by linarith) (by linarith [sq_nonneg ca]) hyl hl f1 f2 f3 hD4 hU
  have inner : ca * cq * (4 * l / lN) ^ 2 * (sq / l ^ 2 - sqP / lP ^ 2)
        + (ca * cq * (4 * l / lN) ^ 2 - ca * cqP * (4 * lP / lNP) ^ 2) * (sqP / lP ^ 2)
      = 16 * ca * (sq * cq / lN ^ 2 - sqP * cqP / lNP ^ 2) := by
    field_simp
    ring
  have eg : 16 * ((1 - (2 * ca ^ 2 - 1) ^ 2)
        * (2 * sq * cq / lN ^ 2 - 2 * sqP * cqP / lNP ^ 2) ^ 2)
      = (1 - ca ^ 2) * (16 * ca * (sq * cq / lN ^ 2 - sqP * cqP / lNP ^ 2)) ^ 2 := by ring
  rw [eg, ← inner, abs_sub_comm]
  refine key.trans ?_
  have e3 : 47 / 2 * (l ^ 2 * (2918 * P / l ^ 4)) = 68573 * (P / l ^ 2) := by
    field_simp
    ring
  have hPl2 : 0 ≤ P / l ^ 2 := by positivity
  have e4 : 138384 * P * (1 / l ^ 2 + 1 / lP ^ 2)
      = 138384 * (P / l ^ 2) + 2 * (69192 * P / lP ^ 2) := by ring
  rw [e3, e4]
  linarith

theorem lamR_matched_eq (M : ℕ) (hM : 0 < M) (q a b c : ℕ) :
    lamR (2 * M) q a b c
      = xR (4 * M) (iotaIdx M q) * (4 - xR (4 * M) (iotaIdx M q))
        + xR (4 * M) (iotaIdx M a) * (4 - xR (4 * M) (iotaIdx M a))
        + xR (4 * M) (iotaIdx M b) * (4 - xR (4 * M) (iotaIdx M b))
        + xR (4 * M) (iotaIdx M c) * (4 - xR (4 * M) (iotaIdx M c)) := by
  rw [← xR_matched M hM q, ← xR_matched M hM a, ← xR_matched M hM b, ← xR_matched M hM c]
  rfl

theorem lamR_matched_succ_eq (M : ℕ) (hM : 0 < M) (q a b c : ℕ) :
    lamR (2 * M) (q + 1) a b c
      = xR (4 * M) (iotaIdx M q + 1) * (4 - xR (4 * M) (iotaIdx M q + 1))
        + xR (4 * M) (iotaIdx M a) * (4 - xR (4 * M) (iotaIdx M a))
        + xR (4 * M) (iotaIdx M b) * (4 - xR (4 * M) (iotaIdx M b))
        + xR (4 * M) (iotaIdx M c) * (4 - xR (4 * M) (iotaIdx M c)) := by
  rw [← xR_matched_succ M hM q, ← xR_matched M hM a, ← xR_matched M hM b,
    ← xR_matched M hM c]
  rfl

/-- The summands of `redT4` of the two sides at matched indices. -/
theorem redT4_matched_sub_le (M : ℕ) (hM : 2 ≤ M) (q a b c : ℕ) (hq : q < 2 * M)
    (ha : a < 2 * M) (hb : b < 2 * M) (hc : c < 2 * M) :
    |32 / ((4 * M : ℕ) : ℝ) ^ 4
          * redT4Summand (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
        - 32 / ((2 * M : ℕ) : ℝ) ^ 4 * redT4Summand (2 * M) q a b c|
      ≤ 1 / (8 * (M : ℝ) ^ 4)
        * (138384 * p2R (4 * M)
          * (1 / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
            + 1 / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
                (iotaIdx M c) ^ 2)) := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h4M : 0 < 4 * M := by omega
  obtain ⟨hlpos, hlPpos, g1, g2, g3, g4, g5, g6⟩ := lam_matched M hM q a b c hq ha hb hc
  have hx0 : ∀ n, 0 ≤ xR (4 * M) n := fun n ↦ xR_nonneg _ _
  have n1 := hx0 (iotaIdx M q)
  have n2 := hx0 (iotaIdx M q + 1)
  have n3 := hx0 (iotaIdx M a)
  have n4 := hx0 (iotaIdx M b)
  have n5 := hx0 (iotaIdx M c)
  have hv := one_sub_cs_sum_le (4 * M) (iotaIdx M q)
  have p1 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hq)
  have p2 := p2R_le_ten_mul_xR_succ (4 * M) _ (iotaIdx_lt hq)
  have p3 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt ha)
  have p4 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hb)
  have p5 := p2R_le_ten_mul_xR (4 * M) _ (iotaIdx_lt hc)
  have hP0 := p2R_nonneg (4 * M)
  have exa : xR (4 * M) (iotaIdx M a) = 2 - 2 * cs (4 * M) (2 * iotaIdx M a + 1) := rfl
  have exq : xR (4 * M) (iotaIdx M q) = 2 - 2 * cs (4 * M) (2 * iotaIdx M q + 1) := rfl
  have exqP := xR_succ_eq (4 * M) (iotaIdx M q)
  have el : lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = xR (4 * M) (iotaIdx M q) + xR (4 * M) (iotaIdx M a) + xR (4 * M) (iotaIdx M b)
        + xR (4 * M) (iotaIdx M c) := rfl
  have elP : lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = xR (4 * M) (iotaIdx M q + 1) + xR (4 * M) (iotaIdx M a) + xR (4 * M) (iotaIdx M b)
        + xR (4 * M) (iotaIdx M c) := rfl
  have hcd := cs_diff_sq (4 * M) (iotaIdx M q)
  have hsd := sn_diff_sq (4 * M) (iotaIdx M q)
  have hsP := sn_succ_sq_le_xR (4 * M) (iotaIdx M q)
  have hya := one_sub_cs_sq_le_xR (4 * M) (iotaIdx M a)
  have hca0 := cs_iota_nonneg M a hM0 ha
  have hcq0 := cs_iota_nonneg M q hM0 hq
  have bca := abs_le.mp (abs_cs_le_one (4 * M) (2 * iotaIdx M a + 1))
  have bcq := abs_le.mp (abs_cs_le_one (4 * M) (2 * iotaIdx M q + 1))
  have bcqP := abs_cs_le_one (4 * M) (2 * iotaIdx M q + 3)
  have bw := abs_le.mp (abs_cs_le_one (4 * M) (4 * iotaIdx M q + 4))
  have eP2 : 1 - cs (4 * M) 2 = p2R (4 * M) / 2 := by
    unfold p2R
    ring
  have hsd' : (sn (4 * M) (2 * iotaIdx M q + 1) - sn (4 * M) (2 * iotaIdx M q + 3)) ^ 2
      ≤ p2R (4 * M) := by
    rw [hsd, eP2]
    have h := mul_le_mul_of_nonneg_right
      (by linarith : 1 + cs (4 * M) (4 * iotaIdx M q + 4) ≤ 2)
      (by linarith : (0 : ℝ) ≤ p2R (4 * M) / 2)
    linarith
  have hd2' : (cs (4 * M) (2 * iotaIdx M q + 1) - cs (4 * M) (2 * iotaIdx M q + 3)) ^ 2
      ≤ (lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          + lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
        * p2R (4 * M) / 2 := by
    rw [hcd, eP2]
    have h := mul_le_mul_of_nonneg_right
      (by linarith : 1 - cs (4 * M) (4 * iotaIdx M q + 4)
        ≤ lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          + lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c))
      (by linarith : (0 : ℝ) ≤ p2R (4 * M) / 2)
    linarith
  have hdiff := lamR_succ_sub (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
  have hdx : xR (4 * M) (iotaIdx M q + 1) - xR (4 * M) (iotaIdx M q)
      = 2 * (cs (4 * M) (2 * iotaIdx M q + 1) - cs (4 * M) (2 * iotaIdx M q + 3)) := by
    rw [exqP, exq]
    ring
  have hx : |lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          * lamR (2 * M) (q + 1) a b c
        - lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          * lamR (2 * M) q a b c|
      ≤ 2 * |cs (4 * M) (2 * iotaIdx M q + 1) - cs (4 * M) (2 * iotaIdx M q + 3)|
        * (lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
          * lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)) := by
    rw [lamR_matched_eq M hM0 q a b c, lamR_matched_succ_eq M hM0 q a b c]
    exact cross_matched_le n1 n2 n3 n4 n5 hdx
  have key := redT4_term_sub_le (sq := sn (4 * M) (2 * iotaIdx M q + 1))
    (sqP := sn (4 * M) (2 * iotaIdx M q + 3)) hca0 (by linarith) hcq0 (by linarith) bcqP
    hsd' (by linarith) hd2' hdiff (by linarith) (by linarith) hP0 (by linarith)
    (by linarith) hlpos hlPpos g1 g2 g3 g4 g5 hx
  have ecs : cs (2 * M) (2 * a + 1) = 2 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 - 1 :=
    cs_matched M hM0 a 1
  have esq : sn (2 * M) (2 * q + 1)
      = 2 * sn (4 * M) (2 * iotaIdx M q + 1) * cs (4 * M) (2 * iotaIdx M q + 1) :=
    sn_matched M hM0 q 1
  have esqP : sn (2 * M) (2 * q + 3)
      = 2 * sn (4 * M) (2 * iotaIdx M q + 3) * cs (4 * M) (2 * iotaIdx M q + 3) :=
    sn_matched M hM0 q 3
  have ec2 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by
    push_cast
    ring
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have e4 : 32 / ((4 * M : ℕ) : ℝ) ^ 4
        * redT4Summand (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c)
      = 1 / (8 * (M : ℝ) ^ 4)
        * ((1 - cs (4 * M) (2 * iotaIdx M a + 1) ^ 2)
          * (sn (4 * M) (2 * iotaIdx M q + 1)
                / lamR (4 * M) (iotaIdx M q) (iotaIdx M a) (iotaIdx M b) (iotaIdx M c) ^ 2
              - sn (4 * M) (2 * iotaIdx M q + 3)
                / lamR (4 * M) (iotaIdx M q + 1) (iotaIdx M a) (iotaIdx M b)
                    (iotaIdx M c) ^ 2) ^ 2) := by
    unfold redT4Summand
    rw [ec4]
    ring
  have e2 : 32 / ((2 * M : ℕ) : ℝ) ^ 4 * redT4Summand (2 * M) q a b c
      = 1 / (8 * (M : ℝ) ^ 4)
        * (16 * ((1 - (2 * cs (4 * M) (2 * iotaIdx M a + 1) ^ 2 - 1) ^ 2)
          * (2 * sn (4 * M) (2 * iotaIdx M q + 1) * cs (4 * M) (2 * iotaIdx M q + 1)
                / lamR (2 * M) q a b c ^ 2
              - 2 * sn (4 * M) (2 * iotaIdx M q + 3) * cs (4 * M) (2 * iotaIdx M q + 3)
                / lamR (2 * M) (q + 1) a b c ^ 2) ^ 2)) := by
    unfold redT4Summand
    rw [ecs, esq, esqP, ec2]
    ring
  have hk : 0 ≤ 1 / (8 * (M : ℝ) ^ 4) := by positivity
  rw [e4, e2, ← mul_sub, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left key hk

/-- `AH16` (`abs_redT4_doubling_le`). THE TERM OF THE SQUARED DIFFERENCE UNDER A DOUBLING OF
THE SIDE: at every `M ≥ 2`, `|redT4 (4M) − redT4 (2M)| ≤ 557888 p̂²(4M) (1 + log 4M)⁴`. -/
theorem abs_redT4_doubling_le (M : ℕ) (hM : 2 ≤ M) :
    |redT4 (4 * M) - redT4 (2 * M)|
      ≤ 557888 * p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := by
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have h4M : 0 < 4 * M := by omega
  have hP0 := p2R_nonneg (4 * M)
  have hS := boxSum_inv_lamR_sq_four_mul_le M (by omega)
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have h := abs_boxSum_doubling_le M hM (redT4Summand (4 * M)) (redT4Summand (2 * M))
    (32 / ((4 * M : ℕ) : ℝ) ^ 4) (32 / ((2 * M : ℕ) : ℝ) ^ 4)
    (544 * p2R (4 * M)) (1 / (8 * (M : ℝ) ^ 4) * (138384 * p2R (4 * M))) (by positivity)
    (by positivity) (by positivity)
    (fun q a b c h2 ↦ abs_redT4Summand_le (4 * M) h4M q a b c h2)
    (fun q a b c hq ha hb hc ↦
      (redT4_matched_sub_le M hM q a b c hq ha hb hc).trans (le_of_eq (by ring)))
  have e : redT4 (4 * M) - redT4 (2 * M)
      = -(32 / ((4 * M : ℕ) : ℝ) ^ 4 * boxSum (4 * M) (redT4Summand (4 * M))
        - 32 / ((2 * M : ℕ) : ℝ) ^ 4 * boxSum (2 * M) (redT4Summand (2 * M))) := by
    rw [redT4_eq, redT4_eq]
    ring
  rw [e, abs_neg]
  refine h.trans ?_
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = boxSum (4 * M) (fun q a b c ↦ 1 / lamR (4 * M) q a b c ^ 2) := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = p2R (4 * M) := ⟨_, rfl⟩
  rw [← hSdef, ← hLdef] at hS
  rw [← hSdef, ← hLdef, ← hPdef, ec4]
  rw [← hPdef] at hP0
  have hk : 0 ≤ 4 * (32 / (4 * (M : ℝ)) ^ 4) * (544 * P)
      + 2 * (1 / (8 * (M : ℝ) ^ 4) * (138384 * P)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hS hk
  have e' : (4 * (32 / (4 * (M : ℝ)) ^ 4) * (544 * P)
          + 2 * (1 / (8 * (M : ℝ) ^ 4) * (138384 * P))) * (16 * (M : ℝ) ^ 4 * L)
      = 557888 * P * L := by
    field_simp
    ring
  linarith


/-! ### The Ward term under a doubling of the side: the box of three indices, the roots -/

/-- The sum of a function of three momentum indices over the antiperiodic box. -/
noncomputable def triSum (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N, f q b c

theorem triSum_const_mul (K : ℕ) (k : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    triSum K (fun q b c ↦ k * f q b c) = k * triSum K f := by
  unfold triSum
  simp only [Finset.mul_sum]

theorem triSum_le (K : ℕ) {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ q b c, q < K → b < K → c < K → f q b c ≤ g q b c) : triSum K f ≤ triSum K g := by
  unfold triSum
  exact Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun c hc ↦
    Finset.sum_le_sum fun q hq ↦
      h q b c (Finset.mem_range.mp hq) (Finset.mem_range.mp hb) (Finset.mem_range.mp hc)

theorem abs_triSum_sub_le (K : ℕ) {f g h : ℕ → ℕ → ℕ → ℝ}
    (hpt : ∀ q b c, q < K → b < K → c < K → |f q b c - g q b c| ≤ h q b c) :
    |triSum K f - triSum K g| ≤ triSum K h := by
  unfold triSum
  simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  exact hpt q b c (Finset.mem_range.mp hq) (Finset.mem_range.mp hb) (Finset.mem_range.mp hc)

theorem triSum_const (K : ℕ) (k : ℝ) : triSum K (fun _ _ _ ↦ k) = (K : ℝ) ^ 3 * k := by
  unfold triSum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- THE BOX SPLIT IN THREE INDICES. A function on the box of three indices of the side `4M`,
bounded by `h ≥ 0` wherever one of its indices is in the middle block `[M, 3M)`: its sum over
the box differs from its sum over the image of the box of the side `2M` by at most three times
the sum of `h`. -/
theorem abs_triSum_four_mul_sub_le (M : ℕ) (g h : ℕ → ℕ → ℕ → ℝ)
    (hh : ∀ q b c, 0 ≤ h q b c)
    (hq : ∀ n, n < 2 * M → ∀ b c, |g (M + n) b c| ≤ h (M + n) b c)
    (hb : ∀ n, n < 2 * M → ∀ q c, |g q (M + n) c| ≤ h q (M + n) c)
    (hc : ∀ n, n < 2 * M → ∀ q b, |g q b (M + n)| ≤ h q b (M + n)) :
    |triSum (4 * M) g
        - triSum (2 * M) (fun q b c ↦ g (iotaIdx M q) (iotaIdx M b) (iotaIdx M c))|
      ≤ 3 * triSum (4 * M) h := by
  have hH0 : ∀ b c, 0 ≤ ∑ q ∈ Finset.range (4 * M), h q b c :=
    fun b c ↦ Finset.sum_nonneg fun q _ ↦ hh q b c
  have hH1 : ∀ b, 0 ≤ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), h q b c :=
    fun b ↦ Finset.sum_nonneg fun c _ ↦ hH0 b c
  have d1 : |triSum (4 * M) g
      - ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
          ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) c| ≤ triSum (4 * M) h := by
    unfold triSum
    refine abs_sum_four_mul_sub_iota_le M
      (fun b ↦ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), g q b c)
      (fun b ↦ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), h q b c) hH1
      fun n hn ↦ ?_
    exact abs_sum_le_of_abs_le fun c ↦ abs_sum_le_of_abs_le fun q ↦ hb n hn q c
  have d2 : |(∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
        ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) c)
      - ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
          ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) (iotaIdx M c)|
      ≤ triSum (4 * M) h := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.range (2 * M),
          ((∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) c)
            - ∑ c ∈ Finset.range (2 * M), ∑ q ∈ Finset.range (4 * M),
              g q (iotaIdx M b) (iotaIdx M c))|
        ≤ ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
            ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M b) c :=
          abs_sum_le_of_abs_le fun b ↦ abs_sum_four_mul_sub_iota_le M
            (fun c ↦ ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) c)
            (fun c ↦ ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M b) c)
            (fun c ↦ hH0 (iotaIdx M b) c)
            fun n hn ↦ abs_sum_le_of_abs_le fun q ↦ hc n hn q (iotaIdx M b)
      _ ≤ triSum (4 * M) h := sum_iota_le M _ hH1
  have d3 : |(∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
        ∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) (iotaIdx M c))
      - triSum (2 * M) (fun q b c ↦ g (iotaIdx M q) (iotaIdx M b) (iotaIdx M c))|
      ≤ triSum (4 * M) h := by
    unfold triSum
    simp only [← Finset.sum_sub_distrib]
    calc |∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
          ((∑ q ∈ Finset.range (4 * M), g q (iotaIdx M b) (iotaIdx M c))
            - ∑ q ∈ Finset.range (2 * M), g (iotaIdx M q) (iotaIdx M b) (iotaIdx M c))|
        ≤ ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
            ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M b) (iotaIdx M c) :=
          abs_sum_le_of_abs_le fun b ↦ abs_sum_le_of_abs_le fun c ↦
            abs_sum_four_mul_sub_iota_le M
              (fun q ↦ g q (iotaIdx M b) (iotaIdx M c))
              (fun q ↦ h q (iotaIdx M b) (iotaIdx M c))
              (fun q ↦ hh q (iotaIdx M b) (iotaIdx M c))
              fun n hn ↦ hq n hn (iotaIdx M b) (iotaIdx M c)
      _ ≤ ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M),
            ∑ q ∈ Finset.range (4 * M), h q (iotaIdx M b) c :=
          Finset.sum_le_sum fun b _ ↦ sum_iota_le M _ fun c ↦ hH0 (iotaIdx M b) c
      _ ≤ triSum (4 * M) h := sum_iota_le M _ hH1
  have e1 := abs_le.mp d1
  have e2 := abs_le.mp d2
  have e3 := abs_le.mp d3
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- The sum over the image of the box of three indices of the side `2M` of a nonnegative
function is at most its sum over the box of the side `4M`. -/
theorem triSum_iota_le (M : ℕ) (h : ℕ → ℕ → ℕ → ℝ) (hh : ∀ q b c, 0 ≤ h q b c) :
    triSum (2 * M) (fun q b c ↦ h (iotaIdx M q) (iotaIdx M b) (iotaIdx M c))
      ≤ triSum (4 * M) h := by
  have hH0 : ∀ b c, 0 ≤ ∑ q ∈ Finset.range (4 * M), h q b c :=
    fun b c ↦ Finset.sum_nonneg fun q _ ↦ hh q b c
  have hH1 : ∀ b, 0 ≤ ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M), h q b c :=
    fun b ↦ Finset.sum_nonneg fun c _ ↦ hH0 b c
  unfold triSum
  calc ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M), ∑ q ∈ Finset.range (2 * M),
        h (iotaIdx M q) (iotaIdx M b) (iotaIdx M c)
      ≤ ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M), ∑ q ∈ Finset.range (4 * M),
          h q (iotaIdx M b) (iotaIdx M c) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
          sum_iota_le M _ fun q ↦ hh q (iotaIdx M b) (iotaIdx M c)
    _ ≤ ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
          h q (iotaIdx M b) c :=
        Finset.sum_le_sum fun b _ ↦ sum_iota_le M _ fun c ↦ hH0 (iotaIdx M b) c
    _ ≤ ∑ b ∈ Finset.range (4 * M), ∑ c ∈ Finset.range (4 * M), ∑ q ∈ Finset.range (4 * M),
          h q b c := sum_iota_le M _ hH1

theorem sum3_prod (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, f q * f b * f c = (∑ n ∈ s, f n) ^ 3 := by
  have e : (∑ n ∈ s, f n) ^ 3 = (∑ n ∈ s, f n) * (∑ n ∈ s, f n) * (∑ n ∈ s, f n) := by ring
  rw [e]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- The inequality of the means in three variables. -/
theorem amgm3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hs : 0 ≤ a + b + c := by linarith
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg hs (sq_nonneg (a - b)),
    mul_nonneg hs (sq_nonneg (b - c)), mul_nonneg hs (sq_nonneg (a - c))]

/-- The sum of the inverse squares of the odd integers: `Σ_{n<N} 1/(2n+1)² ≤ 2 − 1/N`. -/
theorem sum_inv_odd_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.sum_range_one]
  | succ N hN ih =>
    rw [Finset.sum_range_succ]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ 2
        ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hN'.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The inverse squared momentum at an antiperiodic index. -/
theorem inv_xR_le (K n : ℕ) (hn : n < K) :
    1 / xR K n ≤ (K : ℝ) ^ 2 / (4 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)
      + (K : ℝ) ^ 2 / (4 * ((2 * (K - 1 - n) + 1 : ℕ) : ℝ) ^ 2) := by
  have hK : 0 < K := Nat.zero_lt_of_lt hn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hpos := sh_pos K n hn
  have key : ∀ m : ℕ, ((2 * m + 1 : ℕ) : ℝ) / K ≤ sh K n →
      1 / xR K n ≤ (K : ℝ) ^ 2 / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m hm
    have hm0 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * m + 1)
    have h1 : (((2 * m + 1 : ℕ) : ℝ) / K) ^ 2 ≤ sh K n ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm 2
    rw [div_pow, div_le_iff₀ (by positivity)] at h1
    rw [xR_eq_sh, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rcases Nat.lt_or_ge (2 * n + 1) (K + 1) with h | h
  · have h1 := key n (sh_ge K n hK (by omega))
    have h2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / (4 * ((2 * (K - 1 - n) + 1 : ℕ) : ℝ) ^ 2) := by
      positivity
    linarith
  · have hs := sh_ge K (K - 1 - n) hK (by omega)
    rw [sh_reflect K n hn] at hs
    have h1 := key (K - 1 - n) hs
    have h2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 / (4 * ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith

/-- The sum over the antiperiodic indices of the inverse squared momentum is at most `K²`. -/
theorem sum_inv_xR_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.range K, 1 / xR K n ≤ (K : ℝ) ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∑ n ∈ Finset.range K, 1 / xR K n ≤ ∑ n ∈ Finset.range K,
      ((K : ℝ) ^ 2 / (4 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)
        + (K : ℝ) ^ 2 / (4 * ((2 * (K - 1 - n) + 1 : ℕ) : ℝ) ^ 2)) :=
    Finset.sum_le_sum fun n hn ↦ inv_xR_le K n (Finset.mem_range.mp hn)
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ n ∈ Finset.range K, (K : ℝ) ^ 2 / (4 * ((2 * (K - 1 - n) + 1 : ℕ) : ℝ) ^ 2)
      = ∑ n ∈ Finset.range K, (K : ℝ) ^ 2 / (4 * ((2 * n + 1 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_range_reflect (fun n ↦ (K : ℝ) ^ 2 / (4 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) K
  have h3 : ∑ n ∈ Finset.range K, (K : ℝ) ^ 2 / (4 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)
      = (K : ℝ) ^ 2 / 4 * ∑ n ∈ Finset.range K, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have h4 := sum_inv_odd_sq_le K hK
  have h5 : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  have h6 : (K : ℝ) ^ 2 / 4 * ∑ n ∈ Finset.range K, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2
      ≤ (K : ℝ) ^ 2 / 4 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [h2, h3] at h1
  linarith

/-- The function `y/(1 + y)²` of the Ward sum's closed form. -/
noncomputable def gW (y : ℝ) : ℝ := y / (1 + y) ^ 2

theorem gW_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gW y := by
  unfold gW
  positivity

theorem gW_le {y : ℝ} (hy : 0 ≤ y) : gW y ≤ y := by
  unfold gW
  exact div_le_self hy (one_le_pow₀ (by linarith))

theorem abs_gW_sub_le {y z : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |gW y - gW z| ≤ |y - z| := by
  have h1y : (1 + y) ≠ 0 := by positivity
  have h1z : (1 + z) ≠ 0 := by positivity
  have e : gW y - gW z = (y - z) * ((1 - y * z) / ((1 + y) ^ 2 * (1 + z) ^ 2)) := by
    unfold gW
    field_simp
    ring
  have hyz : 0 ≤ y * z := mul_nonneg hy0 hz0
  have hyz1 : y * z ≤ 1 := by
    have h := mul_le_mul hy1 hz1 hz0 (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hd1 : (1 : ℝ) ≤ (1 + y) ^ 2 := one_le_pow₀ (by linarith)
  have hd2 : (1 : ℝ) ≤ (1 + z) ^ 2 := one_le_pow₀ (by linarith)
  have hden : (1 : ℝ) ≤ (1 + y) ^ 2 * (1 + z) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hd2)]
  have hfrac : |(1 - y * z) / ((1 + y) ^ 2 * (1 + z) ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
    linarith
  rw [e, abs_mul]
  calc |y - z| * |(1 - y * z) / ((1 + y) ^ 2 * (1 + z) ^ 2)|
      ≤ |y - z| * 1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
    _ = |y - z| := mul_one _

/-- Powers of two numbers within a factor `1 + S` of one another. -/
theorem pow_sub_pow_le_mul {a b S : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hS0 : 0 ≤ S)
    (hS : a - b ≤ S * b) (n : ℕ) : a ^ n - b ^ n ≤ n * S * a ^ n := by
  have ha : 0 ≤ a := hb.trans hab
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : b ^ n ≤ a ^ n := pow_le_pow_left₀ hb hab n
    have h2 : 0 ≤ b ^ n := pow_nonneg hb n
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    have t1 : a * (a ^ n - b ^ n) ≤ a * (n * S * a ^ n) := mul_le_mul_of_nonneg_left ih ha
    have t2 : (a - b) * b ^ n ≤ S * b * b ^ n := mul_le_mul_of_nonneg_right hS h2
    have t3 : S * b * b ^ n ≤ S * a * a ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hab hS0) h1 h2 (mul_nonneg hS0 ha)
    have e2 : a * (n * S * a ^ n) + S * a * a ^ n = ((n + 1 : ℕ) : ℝ) * S * a ^ (n + 1) := by
      push_cast
      ring
    rw [e, ← e2]
    linarith

/-- The root in `(0, 1)` of `ρ + 1/ρ = 2 + S`: `(1 − ρ)² = ρ S`. -/
theorem rho_sq_eq {r S : ℝ} (h0 : 0 < r) (h : r + r⁻¹ = 2 + S) : (1 - r) ^ 2 = r * S := by
  have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  linear_combination r * h - h1

theorem rho_ge {r S : ℝ} (h0 : 0 < r) (h : r + r⁻¹ = 2 + S) (hS : S ≤ 12) : 1 / 14 ≤ r := by
  have hinv : r⁻¹ ≤ 14 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hinv h0.le
  rw [mul_inv_cancel₀ h0.ne'] at h1
  linarith

/-- The `K`-th power of the root: `ρ^K ≤ 1548933120/(K⁸ S⁴)`. -/
theorem rho_pow_le {r S : ℝ} (K : ℕ) (hK : 1 ≤ K) (h0 : 0 < r) (h1 : r < 1)
    (h : r + r⁻¹ = 2 + S) (hS : S ≤ 12) :
    r ^ K ≤ 1548933120 / ((K : ℝ) ^ 8 * S ^ 4) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hsq := rho_sq_eq h0 h
  have hge := rho_ge h0 h hS
  have hp : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  have hS0 : 0 < S := by
    by_contra hneg
    have hle : S ≤ 0 := not_lt.mp hneg
    have h2 := mul_nonneg h0.le (neg_nonneg.mpr hle)
    nlinarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (K : ℝ) * (1 - r) := ⟨_, rfl⟩
  have hy0 : 0 < y := by
    rw [hy]
    exact mul_pos (by linarith) (by linarith)
  have e1 : r ≤ Real.exp (-(1 - r)) := by
    have h2 := Real.add_one_le_exp (-(1 - r))
    linarith
  have e2 : r ^ K ≤ Real.exp (-y) := by
    have h2 := pow_le_pow_left₀ h0.le e1 K
    rw [← Real.exp_nat_mul] at h2
    have e : (K : ℝ) * -(1 - r) = -y := by
      rw [hy]
      ring
    rw [e] at h2
    exact h2
  have e3 := Real.pow_div_factorial_le_exp y hy0.le 8
  have hf : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  have hy8 : 0 < y ^ 8 := pow_pos hy0 8
  have e4 : Real.exp (-y) ≤ 40320 / y ^ 8 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) hy8]
    rw [hf, div_le_iff₀ (by norm_num)] at e3
    linarith
  have hK8 : (0 : ℝ) < (K : ℝ) ^ 8 := pow_pos (by linarith) 8
  have hS4 : 0 < S ^ 4 := pow_pos hS0 4
  have e5 : (K : ℝ) ^ 8 * S ^ 4 / 38416 ≤ y ^ 8 := by
    have ysq : y ^ 2 = (K : ℝ) ^ 2 * (r * S) := by rw [hy, mul_pow, hsq]
    have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
    have h14 : (K : ℝ) ^ 2 * S / 14 ≤ y ^ 2 := by
      rw [ysq]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge hS0.le) hK2
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h14 4
    calc (K : ℝ) ^ 8 * S ^ 4 / 38416 = ((K : ℝ) ^ 2 * S / 14) ^ 4 := by ring
      _ ≤ (y ^ 2) ^ 4 := h4
      _ = y ^ 8 := by ring
  have hden : 0 < (K : ℝ) ^ 8 * S ^ 4 := mul_pos hK8 hS4
  calc r ^ K ≤ Real.exp (-y) := e2
    _ ≤ 40320 / y ^ 8 := e4
    _ ≤ 40320 / ((K : ℝ) ^ 8 * S ^ 4 / 38416) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) e5
    _ = 1548933120 / ((K : ℝ) ^ 8 * S ^ 4) := by
        field_simp
        ring

/-- The root of the side `2M` against the square of the root of the side `4M` at matched
indices: `ρ₄² ≤ ρ₂ ≤ (1 + S) ρ₄²`. -/
theorem rho_doubling {r4 r2 S Q : ℝ} (h40 : 0 < r4) (h41 : r4 < 1)
    (h4 : r4 + r4⁻¹ = 2 + S) (h20 : 0 < r2) (h21 : r2 < 1)
    (h2 : r2 + r2⁻¹ = 2 + (4 * S - Q)) (hQ0 : 0 ≤ Q) (hQS : Q ≤ S ^ 2) (hQ2 : Q ≤ 2 * S)
    (hS0 : 0 < S) :
    r4 ^ 2 ≤ r2 ∧ r2 ≤ (1 + S) * r4 ^ 2 := by
  have hC4 : r4 * r4⁻¹ = 1 := mul_inv_cancel₀ h40.ne'
  have hC2 : r2 * r2⁻¹ = 1 := mul_inv_cancel₀ h20.ne'
  have hsq2 := rho_sq_eq h20 h2
  have hs0 : 0 < r4 ^ 2 := pow_pos h40 2
  have hs1 : r4 ^ 2 < 1 := pow_lt_one₀ h40.le h41 (by norm_num)
  have hrs : r2 * r4 ^ 2 ≤ r4 ^ 2 := mul_le_of_le_one_left hs0.le h21.le
  have hpos1 : 0 < 1 - r2 * r4 ^ 2 := by linarith
  have hlow : 2 * r2 * S ≤ 1 - r2 * r4 ^ 2 := by
    have a0 := mul_nonneg (sub_nonneg.mpr h21.le) h20.le
    have a1 : (1 - r2) ^ 2 ≤ 1 - r2 := by nlinarith
    have a2 : r2 * (2 * S) ≤ r2 * (4 * S - Q) :=
      mul_le_mul_of_nonneg_left (by linarith) h20.le
    have a3 : r2 * r4 ^ 2 ≤ r2 := mul_le_of_le_one_right h20.le hs1.le
    linarith
  have hS2 : S ^ 2 + Q = r4 ^ 2 + r4⁻¹ ^ 2 - r2 - r2⁻¹ := by
    linear_combination h2 - (r4 + r4⁻¹ + 2 + S) * h4 + 2 * hC4
  have E1 : (r2 - r4 ^ 2) * (1 - r2 * r4 ^ 2) = r2 * r4 ^ 2 * (S ^ 2 + Q) := by
    rw [hS2]
    linear_combination (-(r2 * (r4 * r4⁻¹ + 1))) * hC4 + r4 ^ 2 * hC2
  have hr : 0 ≤ r2 * r4 ^ 2 * (S ^ 2 + Q) := by positivity
  constructor
  · by_contra hneg
    have hlt : r2 - r4 ^ 2 < 0 := by linarith [not_le.mp hneg]
    have hp := mul_pos (neg_pos.mpr hlt) hpos1
    nlinarith
  · have hup : (r2 - r4 ^ 2) * (1 - r2 * r4 ^ 2) ≤ S * r4 ^ 2 * (1 - r2 * r4 ^ 2) := by
      rw [E1]
      have b1 : r2 * r4 ^ 2 * (S ^ 2 + Q) ≤ r2 * r4 ^ 2 * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have b2 : S * r4 ^ 2 * (2 * r2 * S) ≤ S * r4 ^ 2 * (1 - r2 * r4 ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      have e : r2 * r4 ^ 2 * (2 * S ^ 2) = S * r4 ^ 2 * (2 * r2 * S) := by ring
      linarith
    have h := le_of_mul_le_mul_right hup hpos1
    linarith


/-! ### The Ward term under a doubling of the side: the comparison -/

/-- The summand of the Ward sum's closed form. -/
noncomputable def wardG (K q b c : ℕ) : ℝ := gW (wardRho K q b c ^ K)

/-- The Ward term as a sum over the box of three indices. -/
theorem wardT_eq (K : ℕ) (hK : 0 < K) :
    wardT K = -(16 * triSum K (wardG K) / ((K : ℝ) ^ 2 * p2R K)) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = triSum K (wardG K) := ⟨_, rfl⟩
  have e : ∑ b ∈ Finset.range K, ∑ c ∈ Finset.range K, ∑ q ∈ Finset.range K,
      wardRho K q b c ^ K / (1 + wardRho K q b c ^ K) ^ 2 = T := by
    rw [hT]
    rfl
  unfold wardT
  rw [wardSum_closed K hK, e, ← hT]
  have e4 : 16 * -((K : ℝ) ^ 2 * T) / ((K : ℝ) ^ 4 * p2R K)
      = (K : ℝ) ^ 2 * (-(16 * T)) / ((K : ℝ) ^ 2 * ((K : ℝ) ^ 2 * p2R K)) := by ring
  rw [e4, mul_div_mul_left _ _ (pow_ne_zero 2 hK'), neg_div]

/-- The root of the Ward sum at a triple of indices, in the squared momenta. -/
theorem wardRho_facts (K : ℕ) (hK : 0 < K) (q b c : ℕ) :
    0 < wardRho K q b c ∧ wardRho K q b c < 1
      ∧ wardRho K q b c + (wardRho K q b c)⁻¹ = 2 + (xR K q + xR K b + xR K c) := by
  obtain ⟨h0, h1, h⟩ := wardRho_spec K hK q b c
  refine ⟨h0, h1, ?_⟩
  rw [h]
  unfold xR
  ring

/-- Where the sum of the three squared momenta is at least two the summand of the Ward sum is
at most `96808320/K⁸`. -/
theorem wardG_far_le (K : ℕ) (hK : 1 ≤ K) (q b c : ℕ)
    (h2 : 2 ≤ xR K q + xR K b + xR K c) :
    |wardG K q b c| ≤ 96808320 / (K : ℝ) ^ 8 := by
  obtain ⟨h0, h1, h⟩ := wardRho_facts K (by omega) q b c
  have hS12 : xR K q + xR K b + xR K c ≤ 12 := by
    linarith [xR_le_four K q, xR_le_four K b, xR_le_four K c]
  have hp := rho_pow_le K hK h0 h1 h hS12
  have hy0 : 0 ≤ wardRho K q b c ^ K := pow_nonneg h0.le K
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK8 : (0 : ℝ) < (K : ℝ) ^ 8 := pow_pos (by linarith) 8
  have hS4 : (2 : ℝ) ^ 4 ≤ (xR K q + xR K b + xR K c) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h2 4
  norm_num at hS4
  have hden : (K : ℝ) ^ 8 * 16 ≤ (K : ℝ) ^ 8 * (xR K q + xR K b + xR K c) ^ 4 :=
    mul_le_mul_of_nonneg_left hS4 hK8.le
  have h3 : 1548933120 / ((K : ℝ) ^ 8 * (xR K q + xR K b + xR K c) ^ 4)
      ≤ 1548933120 / ((K : ℝ) ^ 8 * 16) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hK8 (by norm_num)) hden
  have e : (1548933120 : ℝ) / ((K : ℝ) ^ 8 * 16) = 96808320 / (K : ℝ) ^ 8 := by
    rw [show (1548933120 : ℝ) = 96808320 * 16 by norm_num,
      mul_div_mul_right _ _ (by norm_num : (16 : ℝ) ≠ 0)]
  have hg := gW_le hy0
  unfold wardG
  rw [abs_of_nonneg (gW_nonneg hy0)]
  linarith

/-- The summands of the Ward sum of the two sides at matched indices. -/
theorem wardG_matched_sub_le (M : ℕ) (hM : 1 ≤ M) (q b c : ℕ) (hq : q < 2 * M)
    (hb : b < 2 * M) (hc : c < 2 * M) :
    |wardG (4 * M) (iotaIdx M q) (iotaIdx M b) (iotaIdx M c) - wardG (2 * M) q b c|
      ≤ 1548933120 / (16 * ((2 * M : ℕ) : ℝ) ^ 7)
        * (1 / (27 * (xR (4 * M) (iotaIdx M q) * xR (4 * M) (iotaIdx M b)
            * xR (4 * M) (iotaIdx M c)))) := by
  have hM0 : 0 < M := by omega
  have h4M : 0 < 4 * M := by omega
  obtain ⟨h40, h41, h4⟩ :=
    wardRho_facts (4 * M) h4M (iotaIdx M q) (iotaIdx M b) (iotaIdx M c)
  obtain ⟨h20, h21, h2⟩ := wardRho_facts (2 * M) (by omega) q b c
  have xq0 := xR_pos (4 * M) h4M (iotaIdx M q)
  have xb0 := xR_pos (4 * M) h4M (iotaIdx M b)
  have xc0 := xR_pos (4 * M) h4M (iotaIdx M c)
  have xq2 := xR_iota_le_two M q hM0 hq
  have xb2 := xR_iota_le_two M b hM0 hb
  have xc2 := xR_iota_le_two M c hM0 hc
  rw [xR_matched M hM0 q, xR_matched M hM0 b, xR_matched M hM0 c] at h2
  unfold wardG
  obtain ⟨xq, hxq⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M q) := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M b) := ⟨_, rfl⟩
  obtain ⟨xc, hxc⟩ : ∃ x : ℝ, x = xR (4 * M) (iotaIdx M c) := ⟨_, rfl⟩
  obtain ⟨r4, hr4⟩ : ∃ r : ℝ,
      r = wardRho (4 * M) (iotaIdx M q) (iotaIdx M b) (iotaIdx M c) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : ℝ, r = wardRho (2 * M) q b c := ⟨_, rfl⟩
  rw [← hxq] at xq0 xq2
  rw [← hxb] at xb0 xb2
  rw [← hxc] at xc0 xc2
  rw [← hxq, ← hxb, ← hxc, ← hr4] at h4
  rw [← hxq, ← hxb, ← hxc, ← hr2] at h2
  rw [← hr4] at h40 h41
  rw [← hr2] at h20 h21
  rw [← hxq, ← hxb, ← hxc, ← hr4, ← hr2]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * M := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have e4M : 4 * M = 2 * n := by omega
  rw [← hn, e4M, pow_mul]
  -- the sum of the squared momenta and the sum of their squares
  have hS0 : 0 < xq + xb + xc := by linarith
  have h2' : r2 + r2⁻¹ = 2 + (4 * (xq + xb + xc) - (xq ^ 2 + xb ^ 2 + xc ^ 2)) := by
    rw [h2]
    ring
  have hQ0 : 0 ≤ xq ^ 2 + xb ^ 2 + xc ^ 2 := by positivity
  have hQS : xq ^ 2 + xb ^ 2 + xc ^ 2 ≤ (xq + xb + xc) ^ 2 := by
    nlinarith [mul_pos xq0 xb0, mul_pos xq0 xc0, mul_pos xb0 xc0]
  have hQ2 : xq ^ 2 + xb ^ 2 + xc ^ 2 ≤ 2 * (xq + xb + xc) := by
    nlinarith [mul_nonneg xq0.le (sub_nonneg.mpr xq2), mul_nonneg xb0.le (sub_nonneg.mpr xb2),
      mul_nonneg xc0.le (sub_nonneg.mpr xc2)]
  have hSN12 : 4 * (xq + xb + xc) - (xq ^ 2 + xb ^ 2 + xc ^ 2) ≤ 12 := by
    nlinarith [sq_nonneg (xq - 2), sq_nonneg (xb - 2), sq_nonneg (xc - 2)]
  obtain ⟨hlo, hhi⟩ := rho_doubling h40 h41 h4 h20 h21 h2' hQ0 hQS hQ2 hS0
  -- the powers
  have hs0 : 0 ≤ r4 ^ 2 := sq_nonneg r4
  have hs1 : r4 ^ 2 ≤ 1 := pow_le_one₀ h40.le h41.le
  have hy0 : 0 ≤ (r4 ^ 2) ^ n := pow_nonneg hs0 n
  have hy1 : (r4 ^ 2) ^ n ≤ 1 := pow_le_one₀ hs0 hs1
  have hz0 : 0 ≤ r2 ^ n := pow_nonneg h20.le n
  have hz1 : r2 ^ n ≤ 1 := pow_le_one₀ h20.le h21.le
  have hyz : (r4 ^ 2) ^ n ≤ r2 ^ n := pow_le_pow_left₀ hs0 hlo n
  have hlip := abs_gW_sub_le hy0 hy1 hz0 hz1
  have hdiff := pow_sub_pow_le_mul hs0 hlo hS0.le
    (by linarith : r2 - r4 ^ 2 ≤ (xq + xb + xc) * r4 ^ 2) n
  have hpow := rho_pow_le n hn1 h20 h21 h2' hSN12
  have hSge : (2 * (xq + xb + xc)) ^ 4
      ≤ (4 * (xq + xb + xc) - (xq ^ 2 + xb ^ 2 + xc ^ 2)) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn8 : (0 : ℝ) < (n : ℝ) ^ 8 := pow_pos (by linarith) 8
  have hn7 : (0 : ℝ) < (n : ℝ) ^ 7 := pow_pos (by linarith) 7
  have hS4 : 0 < (xq + xb + xc) ^ 4 := pow_pos hS0 4
  have hS3p : 0 < (xq + xb + xc) ^ 3 := pow_pos hS0 3
  have h16 : (0 : ℝ) < 16 * (xq + xb + xc) ^ 4 := mul_pos (by norm_num) hS4
  have hpow2 : r2 ^ n ≤ 1548933120 / ((n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4)) := by
    refine hpow.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hn8 h16) ?_)
    have e : (2 * (xq + xb + xc)) ^ 4 = 16 * (xq + xb + xc) ^ 4 := by ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hSge hn8.le
  have hS3 : 27 * (xq * xb * xc) ≤ (xq + xb + xc) ^ 3 := amgm3 xq0.le xb0.le xc0.le
  have hprod : 0 < xq * xb * xc := mul_pos (mul_pos xq0 xb0) xc0
  have h1 : |(r4 ^ 2) ^ n - r2 ^ n| ≤ n * (xq + xb + xc) * r2 ^ n := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hdiff
  have hnS : (0 : ℝ) ≤ (n : ℝ) * (xq + xb + xc) := mul_nonneg (by linarith) hS0.le
  have h2b : (n : ℝ) * (xq + xb + xc) * r2 ^ n
      ≤ (n : ℝ) * (xq + xb + xc)
        * (1548933120 / ((n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4))) :=
    mul_le_mul_of_nonneg_left hpow2 hnS
  have e3 : (n : ℝ) * (xq + xb + xc)
        * (1548933120 / ((n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4)))
      = 1548933120 / (16 * (n : ℝ) ^ 7) * (1 / (xq + xb + xc) ^ 3) := by
    have hb' : (n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4) ≠ 0 := (mul_pos hn8 h16).ne'
    have hd' : 16 * (n : ℝ) ^ 7 * (xq + xb + xc) ^ 3 ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hn7) hS3p).ne'
    have a1 : (n : ℝ) * (xq + xb + xc)
          * (1548933120 / ((n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4)))
        = (n : ℝ) * (xq + xb + xc) * 1548933120
          / ((n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4)) := by ring
    have a2 : 1548933120 / (16 * (n : ℝ) ^ 7) * (1 / (xq + xb + xc) ^ 3)
        = 1548933120 / (16 * (n : ℝ) ^ 7 * (xq + xb + xc) ^ 3) := by
      rw [div_mul_div_comm, mul_one]
    rw [a1, a2, div_eq_div_iff hb' hd']
    ring
  have h3 : 1 / (xq + xb + xc) ^ 3 ≤ 1 / (27 * (xq * xb * xc)) :=
    one_div_le_one_div_of_le (mul_pos (by norm_num) hprod) hS3
  have hk : (0 : ℝ) ≤ 1548933120 / (16 * (n : ℝ) ^ 7) :=
    div_nonneg (by norm_num) (mul_pos (by norm_num) hn7).le
  have h4' : 1548933120 / (16 * (n : ℝ) ^ 7) * (1 / (xq + xb + xc) ^ 3)
      ≤ 1548933120 / (16 * (n : ℝ) ^ 7) * (1 / (27 * (xq * xb * xc))) :=
    mul_le_mul_of_nonneg_left h3 hk
  calc |gW ((r4 ^ 2) ^ n) - gW (r2 ^ n)| ≤ |(r4 ^ 2) ^ n - r2 ^ n| := hlip
    _ ≤ n * (xq + xb + xc) * r2 ^ n := h1
    _ ≤ (n : ℝ) * (xq + xb + xc)
        * (1548933120 / ((n : ℝ) ^ 8 * (16 * (xq + xb + xc) ^ 4))) := h2b
    _ = 1548933120 / (16 * (n : ℝ) ^ 7) * (1 / (xq + xb + xc) ^ 3) := e3
    _ ≤ 1548933120 / (16 * (n : ℝ) ^ 7) * (1 / (27 * (xq * xb * xc))) := h4'

/-- The Ward sum's closed form is bounded uniformly in the side. -/
theorem triSum_wardG_le (K : ℕ) (hK : 1 ≤ K) : triSum K (wardG K) ≤ 14341974 := by
  have hK0 : 0 < K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK' : (0 : ℝ) < K := by linarith
  have hK6 : (0 : ℝ) < (K : ℝ) ^ 6 := pow_pos hK' 6
  have hpt : ∀ q b c, q < K → b < K → c < K →
      wardG K q b c ≤ 1548933120 / (108 * (K : ℝ) ^ 6)
        * (1 / xR K q * (1 / xR K b) * (1 / xR K c)) := by
    intro q b c hq _ _
    obtain ⟨h0, h1, h⟩ := wardRho_facts K hK0 q b c
    have xq0 := xR_pos K hK0 q
    have xb0 := xR_pos K hK0 b
    have xc0 := xR_pos K hK0 c
    have hS12 : xR K q + xR K b + xR K c ≤ 12 := by
      linarith [xR_le_four K q, xR_le_four K b, xR_le_four K c]
    have hp := rho_pow_le K hK h0 h1 h hS12
    have hy0 : 0 ≤ wardRho K q b c ^ K := pow_nonneg h0.le K
    have hg := gW_le hy0
    have hsh := one_div_le_sh K q hq
    have hx : 4 ≤ (K : ℝ) ^ 2 * xR K q := by
      rw [xR_eq_sh]
      have h2 : (1 / (K : ℝ)) ^ 2 ≤ sh K q ^ 2 := pow_le_pow_left₀ (by positivity) hsh 2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2 * 4)
      have e : (K : ℝ) ^ 2 * 4 * (1 / (K : ℝ)) ^ 2 = 4 := by
        rw [one_div_pow, mul_one_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hK'.ne')]
      linarith
    have hS3 := amgm3 xq0.le xb0.le xc0.le
    have hprod : 0 < xR K q * xR K b * xR K c := mul_pos (mul_pos xq0 xb0) xc0
    have hS0 : 0 < xR K q + xR K b + xR K c := by linarith
    have hden : 108 * (K : ℝ) ^ 6 * (xR K q * xR K b * xR K c)
        ≤ (K : ℝ) ^ 8 * (xR K q + xR K b + xR K c) ^ 4 := by
      have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
      have h3 : 4 ≤ (K : ℝ) ^ 2 * (xR K q + xR K b + xR K c) := by
        nlinarith [mul_nonneg hK2 xb0.le, mul_nonneg hK2 xc0.le]
      have h4 := mul_le_mul h3 hS3 (mul_pos (by norm_num) hprod).le
        (mul_nonneg hK2 hS0.le)
      have h5 := mul_le_mul_of_nonneg_left h4 hK6.le
      calc 108 * (K : ℝ) ^ 6 * (xR K q * xR K b * xR K c)
          = (K : ℝ) ^ 6 * (4 * (27 * (xR K q * xR K b * xR K c))) := by ring
        _ ≤ (K : ℝ) ^ 6 * ((K : ℝ) ^ 2 * (xR K q + xR K b + xR K c)
              * (xR K q + xR K b + xR K c) ^ 3) := h5
        _ = (K : ℝ) ^ 8 * (xR K q + xR K b + xR K c) ^ 4 := by ring
    have h5 : 1548933120 / ((K : ℝ) ^ 8 * (xR K q + xR K b + xR K c) ^ 4)
        ≤ 1548933120 / (108 * (K : ℝ) ^ 6 * (xR K q * xR K b * xR K c)) :=
      div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (mul_pos (by norm_num) hK6) hprod) hden
    have e6 : 1548933120 / (108 * (K : ℝ) ^ 6 * (xR K q * xR K b * xR K c))
        = 1548933120 / (108 * (K : ℝ) ^ 6) * (1 / xR K q * (1 / xR K b) * (1 / xR K c)) := by
      ring
    unfold wardG
    linarith
  have h1 := triSum_le K hpt
  rw [triSum_const_mul] at h1
  have e : triSum K (fun q b c ↦ 1 / xR K q * (1 / xR K b) * (1 / xR K c))
      = (∑ n ∈ Finset.range K, 1 / xR K n) ^ 3 :=
    sum3_prod (Finset.range K) (fun n ↦ 1 / xR K n)
  rw [e] at h1
  have h2 := sum_inv_xR_le K hK
  have h3 : (∑ n ∈ Finset.range K, 1 / xR K n) ^ 3 ≤ ((K : ℝ) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun n _ ↦ one_div_nonneg.mpr (xR_nonneg K n)) h2 3
  have hk : (0 : ℝ) ≤ 1548933120 / (108 * (K : ℝ) ^ 6) :=
    div_nonneg (by norm_num) (mul_pos (by norm_num) hK6).le
  have h4 := mul_le_mul_of_nonneg_left h3 hk
  have e2 : 1548933120 / (108 * (K : ℝ) ^ 6) * ((K : ℝ) ^ 2) ^ 3 = 1548933120 / 108 := by
    rw [show ((K : ℝ) ^ 2) ^ 3 = (K : ℝ) ^ 6 by ring, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hK6.ne']
  have e3 : (1548933120 : ℝ) / 108 ≤ 14341974 := by norm_num
  linarith

theorem p2R_four_mul (M : ℕ) : p2R (4 * M) = xR (2 * M) 0 := by
  have e : Real.pi * ((2 : ℕ) : ℝ) / ((4 * M : ℕ) : ℝ)
      = Real.pi * ((2 * 0 + 1 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) := by
    push_cast
    ring
  unfold p2R xR cs
  rw [e]

/-- The squared momentum of the background of the side `4M` is at least `1/M²`. -/
theorem one_le_sq_mul_p2R (M : ℕ) (hM : 1 ≤ M) : 1 ≤ (M : ℝ) ^ 2 * p2R (4 * M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := one_div_le_sh (2 * M) 0 (by omega)
  have h2 : (1 / ((2 * M : ℕ) : ℝ)) ^ 2 ≤ sh (2 * M) 0 ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have e : (1 / ((2 * M : ℕ) : ℝ)) ^ 2 = 1 / (4 * (M : ℝ) ^ 2) := by
    push_cast
    ring
  rw [e] at h2
  rw [p2R_four_mul, xR_eq_sh]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 * 4)
  have e2 : (M : ℝ) ^ 2 * 4 * (1 / (4 * (M : ℝ) ^ 2)) = 1 := by
    rw [mul_one_div, mul_comm ((M : ℝ) ^ 2) 4,
      div_self (mul_pos (by norm_num) (pow_pos hM' 2)).ne']
  linarith

theorem p2R_four_mul_le_one (M : ℕ) (hM : 2 ≤ M) : p2R (4 * M) ≤ 1 := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h := p2R_le (4 * M)
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hx : 2 * Real.pi / ((4 * M : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    push_cast
    linarith
  have hx0 : 0 ≤ 2 * Real.pi / ((4 * M : ℕ) : ℝ) := by positivity
  exact h.trans (pow_le_one₀ hx0 hx)

/-- The Ward sums of the two sides. -/
theorem abs_triSum_wardG_doubling_le (M : ℕ) (hM : 1 ≤ M) :
    |triSum (4 * M) (wardG (4 * M)) - triSum (2 * M) (wardG (2 * M))|
      ≤ 187342027 / (M : ℝ) := by
  have hM0 : 0 < M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (0 : ℝ) < M := by linarith
  have hMne : (M : ℝ) ≠ 0 := hM'.ne'
  have ec2 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by
    push_cast
    ring
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have hx0 : ∀ n, 0 ≤ xR (4 * M) n := fun n ↦ xR_nonneg _ _
  -- the middle blocks
  have hfar := abs_triSum_four_mul_sub_le M (wardG (4 * M))
    (fun _ _ _ ↦ 96808320 / ((4 * M : ℕ) : ℝ) ^ 8) (fun _ _ _ ↦ by positivity)
    (fun n hn b c ↦ wardG_far_le (4 * M) (by omega) (M + n) b c (by
      have := two_le_xR_mid M n hM0 hn
      linarith [hx0 b, hx0 c]))
    (fun n hn q c ↦ wardG_far_le (4 * M) (by omega) q (M + n) c (by
      have := two_le_xR_mid M n hM0 hn
      linarith [hx0 q, hx0 c]))
    (fun n hn q b ↦ wardG_far_le (4 * M) (by omega) q b (M + n) (by
      have := two_le_xR_mid M n hM0 hn
      linarith [hx0 q, hx0 b]))
  rw [triSum_const] at hfar
  -- the matched indices
  have hmat := abs_triSum_sub_le (2 * M)
    (f := fun q b c ↦ wardG (4 * M) (iotaIdx M q) (iotaIdx M b) (iotaIdx M c))
    (g := wardG (2 * M))
    (h := fun q b c ↦ 1548933120 / (16 * ((2 * M : ℕ) : ℝ) ^ 7)
      * (1 / (27 * (xR (4 * M) (iotaIdx M q) * xR (4 * M) (iotaIdx M b)
          * xR (4 * M) (iotaIdx M c)))))
    (fun q b c hq hb hc ↦ wardG_matched_sub_le M hM q b c hq hb hc)
  rw [triSum_const_mul] at hmat
  have hH0 : ∀ q b c, 0 ≤ 1 / (27 * (xR (4 * M) q * xR (4 * M) b * xR (4 * M) c)) :=
    fun q b c ↦ one_div_nonneg.mpr
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hx0 q) (hx0 b)) (hx0 c)))
  have h1 := triSum_iota_le M
    (fun q b c ↦ 1 / (27 * (xR (4 * M) q * xR (4 * M) b * xR (4 * M) c))) hH0
  have e1 : triSum (4 * M)
        (fun q b c ↦ 1 / (27 * (xR (4 * M) q * xR (4 * M) b * xR (4 * M) c)))
      = triSum (4 * M) (fun q b c ↦
          1 / 27 * (1 / xR (4 * M) q * (1 / xR (4 * M) b) * (1 / xR (4 * M) c))) := by
    unfold triSum
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun q _ ↦ by ring
  have e2 : triSum (4 * M)
        (fun q b c ↦ 1 / xR (4 * M) q * (1 / xR (4 * M) b) * (1 / xR (4 * M) c))
      = (∑ n ∈ Finset.range (4 * M), 1 / xR (4 * M) n) ^ 3 :=
    sum3_prod (Finset.range (4 * M)) (fun n ↦ 1 / xR (4 * M) n)
  rw [e1, triSum_const_mul, e2] at h1
  have h2 := sum_inv_xR_le (4 * M) (by omega)
  have h3 : (∑ n ∈ Finset.range (4 * M), 1 / xR (4 * M) n) ^ 3
      ≤ (((4 * M : ℕ) : ℝ) ^ 2) ^ 3 :=
    pow_le_pow_left₀
      (Finset.sum_nonneg fun n _ ↦ one_div_nonneg.mpr (xR_nonneg (4 * M) n)) h2 3
  rw [ec4] at h3 hfar
  rw [ec2] at hmat
  -- the numbers
  obtain ⟨T4, hT4⟩ : ∃ T : ℝ, T = triSum (4 * M) (wardG (4 * M)) := ⟨_, rfl⟩
  obtain ⟨Ti, hTi⟩ : ∃ T : ℝ, T = triSum (2 * M) (fun q b c ↦
      wardG (4 * M) (iotaIdx M q) (iotaIdx M b) (iotaIdx M c)) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : ℝ, T = triSum (2 * M) (wardG (2 * M)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ T : ℝ, T = triSum (2 * M) (fun q b c ↦
      1 / (27 * (xR (4 * M) (iotaIdx M q) * xR (4 * M) (iotaIdx M b)
        * xR (4 * M) (iotaIdx M c)))) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ T : ℝ, T = (∑ n ∈ Finset.range (4 * M), 1 / xR (4 * M) n) ^ 3 :=
    ⟨_, rfl⟩
  rw [← hT4, ← hTi] at hfar
  rw [← hTi, ← hT2, ← hH] at hmat
  rw [← hH, ← hX] at h1
  rw [← hX] at h3
  rw [← hT4, ← hT2]
  have hk : (0 : ℝ) ≤ 1548933120 / (16 * (2 * (M : ℝ)) ^ 7) := by positivity
  have c1 : 1548933120 / (16 * (2 * (M : ℝ)) ^ 7) * H
      ≤ 1548933120 / (16 * (2 * (M : ℝ)) ^ 7) * (1 / 27 * ((4 * (M : ℝ)) ^ 2) ^ 3) :=
    mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) hk
  have e3 : 1548933120 / (16 * (2 * (M : ℝ)) ^ 7) * (1 / 27 * ((4 * (M : ℝ)) ^ 2) ^ 3)
      = 114735786 / (M : ℝ) + 2 / 3 / (M : ℝ) := by
    field_simp
    ring
  have c2 : 3 * ((4 * (M : ℝ)) ^ 3 * (96808320 / (4 * (M : ℝ)) ^ 8)) ≤ 72606240 / (M : ℝ) := by
    have e4 : 3 * ((4 * (M : ℝ)) ^ 3 * (96808320 / (4 * (M : ℝ)) ^ 8))
        = 72606240 / (M : ℝ) * (1 / (256 * (M : ℝ) ^ 4)) := by
      field_simp
      ring
    rw [e4]
    have h256 : 1 / (256 * (M : ℝ) ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ hMr
      linarith
    have hpos : (0 : ℝ) ≤ 72606240 / (M : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h256 hpos
    linarith
  have a1 := abs_le.mp hfar
  have a2 := abs_le.mp hmat
  have e5 : 187342027 / (M : ℝ) = 72606240 / (M : ℝ) + (114735786 / (M : ℝ) + 1 / (M : ℝ)) := by
    ring
  have hinv : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have e6 : (2 : ℝ) / 3 / (M : ℝ) = 2 / 3 * (1 / (M : ℝ)) := by ring
  rw [abs_le, e5]
  constructor <;> linarith

/-- `AH17` (`abs_wardT_doubling_le`). THE WARD TERM UNDER A DOUBLING OF THE SIDE: at every
`M ≥ 2`, `|wardT (4M) − wardT (2M)| ≤ 200000000/M`. -/
theorem abs_wardT_doubling_le (M : ℕ) (hM : 2 ≤ M) :
    |wardT (4 * M) - wardT (2 * M)| ≤ 200000000 / (M : ℝ) := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (0 : ℝ) < M := by linarith
  have ec2 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by
    push_cast
    ring
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have hd := abs_triSum_wardG_doubling_le M (by omega)
  have hT2 := triSum_wardG_le (2 * M) (by omega)
  have hA := one_le_sq_mul_p2R M (by omega)
  have hP1 := p2R_four_mul_le_one M hM
  have hP0 := p2R_nonneg (4 * M)
  have hT20 : 0 ≤ triSum (2 * M) (wardG (2 * M)) := by
    unfold triSum
    exact Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦
      Finset.sum_nonneg fun q _ ↦
        gW_nonneg (pow_nonneg (wardRho_facts (2 * M) (by omega) q b c).1.le _)
  rw [wardT_eq (4 * M) (by omega), wardT_eq (2 * M) (by omega), p2R_half M, ec2, ec4]
  obtain ⟨T4, hT4⟩ : ∃ T : ℝ, T = triSum (4 * M) (wardG (4 * M)) := ⟨_, rfl⟩
  obtain ⟨T2, hT2d⟩ : ∃ T : ℝ, T = triSum (2 * M) (wardG (2 * M)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p2R (4 * M) := ⟨_, rfl⟩
  rw [← hT4, ← hT2d] at hd
  rw [← hT2d] at hT2 hT20
  rw [← hP] at hA hP1 hP0
  rw [← hT4, ← hT2d, ← hP]
  have hPpos : 0 < P := by
    by_contra hneg
    have hle : P ≤ 0 := not_lt.mp hneg
    have := mul_nonneg (sq_nonneg (M : ℝ)) (neg_nonneg.mpr hle)
    nlinarith
  have hB : 0 < 4 - P := by linarith
  have hA0 : 0 < (M : ℝ) ^ 2 * P := by linarith
  have e : -(16 * T4 / ((4 * (M : ℝ)) ^ 2 * P))
        - -(16 * T2 / ((2 * (M : ℝ)) ^ 2 * (P * (4 - P))))
      = (T2 - T4) / ((M : ℝ) ^ 2 * P) + T2 / ((M : ℝ) ^ 2 * (4 - P)) := by
    field_simp
    ring
  rw [e]
  have b1 : |(T2 - T4) / ((M : ℝ) ^ 2 * P)| ≤ 187342027 / (M : ℝ) := by
    rw [abs_div, abs_of_pos hA0, abs_sub_comm]
    have h1 : |T4 - T2| / ((M : ℝ) ^ 2 * P) ≤ |T4 - T2| / 1 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hA
    rw [div_one] at h1
    exact h1.trans hd
  have b2 : |T2 / ((M : ℝ) ^ 2 * (4 - P))| ≤ 4780658 / (M : ℝ) := by
    rw [abs_of_nonneg (div_nonneg hT20 (mul_pos (pow_pos hM' 2) hB).le)]
    have h1 : T2 / ((M : ℝ) ^ 2 * (4 - P)) ≤ 14341974 / ((M : ℝ) * 3) := by
      apply div_le_div₀ (by norm_num) hT2 (mul_pos hM' (by norm_num))
      have q1 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 4 - P) (sq_nonneg (M : ℝ))
      have q2 := mul_nonneg hM'.le (by linarith : (0 : ℝ) ≤ (M : ℝ) - 1)
      nlinarith
    have e2 : (14341974 : ℝ) / ((M : ℝ) * 3) = 4780658 / (M : ℝ) := by
      rw [show (14341974 : ℝ) = 4780658 * 3 by norm_num,
        mul_div_mul_right _ _ (by norm_num : (3 : ℝ) ≠ 0)]
    linarith
  have h3 := (abs_add_le ((T2 - T4) / ((M : ℝ) ^ 2 * P)) (T2 / ((M : ℝ) ^ 2 * (4 - P)))).trans
    (add_le_add b1 b2)
  have e3 : 200000000 / (M : ℝ) = 187342027 / (M : ℝ) + 4780658 / (M : ℝ) + 7877315 / (M : ℝ) := by
    ring
  have hrest : (0 : ℝ) ≤ 7877315 / (M : ℝ) := by positivity
  rw [e3]
  linarith


/-! ### The doubling law of the charged part of the one-loop reading -/

theorem one_add_log_pow_four_le {x : ℝ} (hx : 1 ≤ x) : (1 + Real.log x) ^ 4 ≤ 72 * x := by
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h := Real.pow_div_factorial_le_exp (1 + Real.log x) (by linarith) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf, Real.exp_add, Real.exp_log hx0, div_le_iff₀ (by norm_num)] at h
  have he := Real.exp_one_lt_d9
  have h3 : Real.exp 1 * x ≤ 3 * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  linarith

/-- The squared momentum of the background times the fourth power of the logarithm of the side
is at most `720/M`. -/
theorem p2R_mul_log_pow_le (M : ℕ) (hM : 1 ≤ M) :
    p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 ≤ 720 / (M : ℝ) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (0 : ℝ) < M := by linarith
  have ec4 : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by
    push_cast
    ring
  have hP := p2R_le (4 * M)
  have hL := one_add_log_pow_four_le (x := ((4 * M : ℕ) : ℝ)) (by rw [ec4]; linarith)
  have hL0 : 0 ≤ (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := by positivity
  rw [ec4] at hP hL hL0 ⊢
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
  have e : (2 * Real.pi / (4 * (M : ℝ))) ^ 2 = Real.pi ^ 2 / (4 * (M : ℝ) ^ 2) := by ring
  rw [e] at hP
  have hk : (0 : ℝ) ≤ Real.pi ^ 2 / (4 * (M : ℝ) ^ 2) := by positivity
  have h1 := mul_le_mul hP hL hL0 hk
  have e2 : Real.pi ^ 2 / (4 * (M : ℝ) ^ 2) * (72 * (4 * (M : ℝ)))
      = 72 * Real.pi ^ 2 / (M : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos (by norm_num) (pow_pos hM' 2)).ne' hM'.ne']
    ring
  have h2 : 72 * Real.pi ^ 2 / (M : ℝ) ≤ 720 / (M : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hM'.le
  linarith

/-- The second term with the factor `p̂²` under a doubling of the side. -/
theorem abs_redT2_doubling_le (M : ℕ) (hM : 1 ≤ M) :
    |redT2 (4 * M) - redT2 (2 * M)| ≤ 675 / (M : ℝ) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (0 : ℝ) < M := by linarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
  have key : ∀ K : ℕ, 1 ≤ K → |redT2 K| ≤ 900 / (K : ℝ) := by
    intro K hK
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hK' : (0 : ℝ) < K := by linarith
    have h := abs_redT2_le K hK
    have hL := one_add_log_pow_four_le hKr
    have hL0 : 0 ≤ (1 + Real.log (K : ℝ)) ^ 4 := by positivity
    have h1 : 5 * Real.pi ^ 2 / 4 * (1 + Real.log (K : ℝ)) ^ 4 ≤ 5 * 10 / 4 * (72 * (K : ℝ)) :=
      mul_le_mul (by linarith) hL hL0 (by norm_num)
    have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg (K : ℝ))
    have e : 5 * 10 / 4 * (72 * (K : ℝ)) / (K : ℝ) ^ 2 = 900 / (K : ℝ) := by
      rw [div_eq_div_iff (pow_pos hK' 2).ne' hK'.ne']
      ring
    linarith
  have h4 := key (4 * M) (by omega)
  have h2 := key (2 * M) (by omega)
  have e4 : (900 : ℝ) / ((4 * M : ℕ) : ℝ) = 225 / (M : ℝ) := by
    push_cast
    rw [div_eq_div_iff (mul_pos (by norm_num) hM').ne' hM'.ne']
    ring
  have e2 : (900 : ℝ) / ((2 * M : ℕ) : ℝ) = 450 / (M : ℝ) := by
    push_cast
    rw [div_eq_div_iff (mul_pos (by norm_num) hM').ne' hM'.ne']
    ring
  rw [e4] at h4
  rw [e2] at h2
  have a4 := abs_le.mp h4
  have a2 := abs_le.mp h2
  have e : 675 / (M : ℝ) = 225 / (M : ℝ) + 450 / (M : ℝ) := by ring
  rw [abs_le, e]
  constructor <;> linarith

/-- `AH18` (`abs_oneLoopChargedPart_doubling_le`). THE DOUBLING LAW OF THE CHARGED PART OF THE
ONE-LOOP READING: at every `M ≥ 2`,
`|oneLoopChargedPart (4M) − oneLoopChargedPart (2M) + (11/(3π²)) log 2| ≤ 608522355/√M`. -/
theorem abs_oneLoopChargedPart_doubling_le (M : ℕ) (hM : 2 ≤ M) :
    |oneLoopChargedPart (4 * M) - oneLoopChargedPart (2 * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log 2| ≤ 608522355 / Real.sqrt M := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM' : (0 : ℝ) < M := by linarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 0 < Real.sqrt M := by linarith
  have e4 : 4 * M = 2 * (2 * M) := by ring
  have h6 := oneLoopChargedPart_eq_six_terms (2 * M) (by omega)
  rw [← e4] at h6
  have h2 := oneLoopChargedPart_eq_six_terms M hM
  have hf := abs_freeT_doubling_sqrt_le M (by omega)
  rw [← e4] at hf
  have hw := abs_wardT_doubling_le M hM
  have hPL := p2R_mul_log_pow_le M (by omega)
  have h1 := (abs_redT1_doubling_le M hM).trans (le_of_eq
    (by ring : 1051 * p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4
      = 1051 * (p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4)))
  have h3 := (abs_redT3_doubling_le M hM).trans (le_of_eq
    (by ring : 8330 * p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4
      = 8330 * (p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4)))
  have h4 := (abs_redT4_doubling_le M hM).trans (le_of_eq
    (by ring : 557888 * p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4
      = 557888 * (p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4)))
  have h2r := abs_redT2_doubling_le M (by omega)
  obtain ⟨PL, hPLdef⟩ : ∃ x : ℝ,
      x = p2R (4 * M) * (1 + Real.log ((4 * M : ℕ) : ℝ)) ^ 4 := ⟨_, rfl⟩
  rw [← hPLdef] at hPL h1 h3 h4
  have hMs : (M : ℝ) = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM'.le).symm
  have hinv : 1 / (M : ℝ) ≤ 1 / Real.sqrt M := by
    apply one_div_le_one_div_of_le hs0
    have h := mul_le_mul_of_nonneg_left hs1 hs0.le
    linarith
  rw [h6, h2]
  have aw := abs_le.mp hw
  have af := abs_le.mp hf
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2r
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4
  have e1 : 608522355 / Real.sqrt M
      = 88000 / Real.sqrt M + 608434355 * (1 / Real.sqrt M) := by ring
  have eM1 : 200000000 / (M : ℝ) = 200000000 * (1 / (M : ℝ)) := by ring
  have eM2 : 675 / (M : ℝ) = 675 * (1 / (M : ℝ)) := by ring
  have eM3 : 720 / (M : ℝ) = 720 * (1 / (M : ℝ)) := by ring
  rw [eM1] at aw
  rw [eM2] at a2
  rw [eM3] at hPL
  rw [abs_le, e1]
  constructor <;> linarith

/-- `AH18` (`abs_oneLoopChargedPart_dyadic_le`). One doubling along the dyadic sides: the
doubling difference of the charged part between the sides `2^(k+2)` and `2^(k+3)`, corrected by
`(11/(3π²)) log 2`, is at most `608522355 (3/4)^k`. -/
theorem abs_oneLoopChargedPart_dyadic_le (k : ℕ) :
    |oneLoopChargedPart (2 ^ (k + 3)) - oneLoopChargedPart (2 ^ (k + 2))
        + 11 / (3 * Real.pi ^ 2) * Real.log 2| ≤ 608522355 * (3 / 4 : ℝ) ^ k := by
  have hk : 2 ≤ 2 ^ (k + 1) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  have h := abs_oneLoopChargedPart_doubling_le (2 ^ (k + 1)) hk
  have e1 : 4 * 2 ^ (k + 1) = 2 ^ (k + 3) := by ring
  have e2 : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by ring
  rw [e1, e2] at h
  refine h.trans ?_
  have hs : (4 / 3 : ℝ) ^ k ≤ Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    calc ((4 / 3 : ℝ) ^ 2) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ k := by positivity
  calc 608522355 / Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 608522355 / (4 / 3 : ℝ) ^ k :=
        div_le_div_of_nonneg_left (by norm_num) hpos hs
    _ = 608522355 * (3 / 4 : ℝ) ^ k := by
        rw [div_eq_mul_inv, ← inv_pow]
        norm_num

/-- `AH18` (`summable_oneLoopChargedPart_doubling`). Along the dyadic sides the doubling
differences of the charged part of the one-loop reading, corrected by `(11/(3π²)) log 2`, are
absolutely summable. -/
theorem summable_oneLoopChargedPart_doubling :
    Summable fun k : ℕ ↦
      |oneLoopChargedPart (2 ^ (k + 3)) - oneLoopChargedPart (2 ^ (k + 2))
        + 11 / (3 * Real.pi ^ 2) * Real.log 2| := by
  have hgeo : Summable fun k : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 608522355
  exact Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) abs_oneLoopChargedPart_dyadic_le hgeo

/-- `AH18` (`exists_tendsto_oneLoopChargedPart_add_log`). THE LAW OF THE LOGARITHM ALONG THE
DYADIC SIDES: `oneLoopChargedPart (2^(k+2)) + (11/(3π²)) log 2^(k+2)` converges. -/
theorem exists_tendsto_oneLoopChargedPart_add_log :
    ∃ B : ℝ, Filter.Tendsto
      (fun k : ℕ ↦ oneLoopChargedPart (2 ^ (k + 2))
        + 11 / (3 * Real.pi ^ 2) * (((k + 2 : ℕ) : ℝ) * Real.log 2))
      Filter.atTop (nhds B) := by
  have hsum := summable_oneLoopChargedPart_doubling
  have hcauchy : CauchySeq fun k : ℕ ↦ oneLoopChargedPart (2 ^ (k + 2))
      + 11 / (3 * Real.pi ^ 2) * (((k + 2 : ℕ) : ℝ) * Real.log 2) := by
    refine cauchySeq_of_summable_dist (hsum.congr fun k ↦ ?_)
    rw [Real.dist_eq, abs_sub_comm]
    congr 1
    change oneLoopChargedPart (2 ^ (k + 3)) - oneLoopChargedPart (2 ^ (k + 2))
        + 11 / (3 * Real.pi ^ 2) * Real.log 2
      = oneLoopChargedPart (2 ^ (k + 1 + 2))
          + 11 / (3 * Real.pi ^ 2) * (((k + 1 + 2 : ℕ) : ℝ) * Real.log 2)
        - (oneLoopChargedPart (2 ^ (k + 2))
          + 11 / (3 * Real.pi ^ 2) * (((k + 2 : ℕ) : ℝ) * Real.log 2))
    have e : k + 1 + 2 = k + 3 := rfl
    rw [e]
    push_cast
    ring
  exact cauchySeq_tendsto_of_complete hcauchy

/-- `AH18` (`exists_abs_oneLoopChargedPart_add_log_sub_le`). THE LAW OF THE LOGARITHM WITH ITS
RATE: there is a constant `B` with
`|oneLoopChargedPart (2^(k+2)) + (11/(3π²)) log 2^(k+2) − B| ≤ 2434089420 (3/4)^k` at every `k`. -/
theorem exists_abs_oneLoopChargedPart_add_log_sub_le :
    ∃ B : ℝ, Filter.Tendsto
        (fun k : ℕ ↦ oneLoopChargedPart (2 ^ (k + 2))
          + 11 / (3 * Real.pi ^ 2) * (((k + 2 : ℕ) : ℝ) * Real.log 2))
        Filter.atTop (nhds B)
      ∧ ∀ k : ℕ, |oneLoopChargedPart (2 ^ (k + 2))
            + 11 / (3 * Real.pi ^ 2) * (((k + 2 : ℕ) : ℝ) * Real.log 2) - B|
          ≤ 2434089420 * (3 / 4 : ℝ) ^ k := by
  obtain ⟨B, hB⟩ := exists_tendsto_oneLoopChargedPart_add_log
  refine ⟨B, hB, fun k ↦ ?_⟩
  have hgeo : Summable fun j : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 608522355
  have hstep : ∀ n : ℕ, dist
      (oneLoopChargedPart (2 ^ (n + 2))
        + 11 / (3 * Real.pi ^ 2) * (((n + 2 : ℕ) : ℝ) * Real.log 2))
      (oneLoopChargedPart (2 ^ (n + 1 + 2))
        + 11 / (3 * Real.pi ^ 2) * (((n + 1 + 2 : ℕ) : ℝ) * Real.log 2))
      ≤ 608522355 * (3 / 4 : ℝ) ^ n := by
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    have h := abs_oneLoopChargedPart_dyadic_le n
    have e : oneLoopChargedPart (2 ^ (n + 1 + 2))
          + 11 / (3 * Real.pi ^ 2) * (((n + 1 + 2 : ℕ) : ℝ) * Real.log 2)
        - (oneLoopChargedPart (2 ^ (n + 2))
          + 11 / (3 * Real.pi ^ 2) * (((n + 2 : ℕ) : ℝ) * Real.log 2))
        = oneLoopChargedPart (2 ^ (n + 3)) - oneLoopChargedPart (2 ^ (n + 2))
          + 11 / (3 * Real.pi ^ 2) * Real.log 2 := by
      have e3 : n + 1 + 2 = n + 3 := rfl
      rw [e3]
      push_cast
      ring
    rw [e]
    exact h
  have h := dist_le_tsum_of_dist_le_of_tendsto
    (f := fun k : ℕ ↦ oneLoopChargedPart (2 ^ (k + 2))
      + 11 / (3 * Real.pi ^ 2) * (((k + 2 : ℕ) : ℝ) * Real.log 2))
    (fun j : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ j) hstep hgeo hB k
  rw [Real.dist_eq] at h
  refine h.trans (le_of_eq ?_)
  have e1 : (fun m : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ (k + m))
      = fun m : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ m := by
    funext m
    rw [pow_add]
    ring
  rw [e1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring


/-! ### The law of the logarithm along the sides `2^J M`, at every base `M` -/

/-- One doubling of the side `2^(J+2) M` adds `log 2` to the logarithm of the side. -/
theorem log_side_succ_sub (M : ℕ) (hM : 1 ≤ M) (J : ℕ) :
    Real.log ((2 ^ (J + 3) * M : ℕ) : ℝ) - Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ)
      = Real.log 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hp : (0 : ℝ) < (2 : ℝ) ^ (J + 2) * M := by positivity
  have e : ((2 ^ (J + 3) * M : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ (J + 2) * M) := by
    push_cast
    ring
  have e' : ((2 ^ (J + 2) * M : ℕ) : ℝ) = (2 : ℝ) ^ (J + 2) * M := by push_cast; ring
  rw [e, e', Real.log_mul (by norm_num) hp.ne']
  ring

/-- `AH19` (`abs_oneLoopChargedPart_dyadic_base_le`). One doubling along the sides `2^J M`: at
every base `M ≥ 1` the doubling difference of the charged part between the sides `2^(J+2) M`
and `2^(J+3) M`, corrected by `(11/(3π²)) log 2`, is at most `608522355 (3/4)^J`. -/
theorem abs_oneLoopChargedPart_dyadic_base_le (M : ℕ) (hM : 1 ≤ M) (J : ℕ) :
    |oneLoopChargedPart (2 ^ (J + 3) * M) - oneLoopChargedPart (2 ^ (J + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log 2| ≤ 608522355 * (3 / 4 : ℝ) ^ J := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk : 2 ≤ 2 ^ (J + 1) * M := by
    have h1 : 2 ^ 1 ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 = 2 ^ 1 * 1 := by norm_num
      _ ≤ 2 ^ (J + 1) * M := Nat.mul_le_mul h1 hM
  have h := abs_oneLoopChargedPart_doubling_le (2 ^ (J + 1) * M) hk
  have e1 : 4 * (2 ^ (J + 1) * M) = 2 ^ (J + 3) * M := by ring
  have e2 : 2 * (2 ^ (J + 1) * M) = 2 ^ (J + 2) * M := by ring
  rw [e1, e2] at h
  refine h.trans ?_
  have hs : (4 / 3 : ℝ) ^ J ≤ Real.sqrt ((2 ^ (J + 1) * M : ℕ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    rw [← pow_mul, mul_comm J 2, pow_mul]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (J + 1) := by positivity
    calc ((4 / 3 : ℝ) ^ 2) ^ J ≤ 2 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
      _ ≤ 2 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ (J + 1) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (J + 1) * (M : ℝ) := mul_le_mul_of_nonneg_left hMr h2
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ J := by positivity
  calc 608522355 / Real.sqrt ((2 ^ (J + 1) * M : ℕ) : ℝ) ≤ 608522355 / (4 / 3 : ℝ) ^ J :=
        div_le_div_of_nonneg_left (by norm_num) hpos hs
    _ = 608522355 * (3 / 4 : ℝ) ^ J := by
        rw [div_eq_mul_inv, ← inv_pow]
        norm_num

/-- `AH19` (`summable_oneLoopChargedPart_doubling_base`). At every base `M ≥ 1` the doubling
differences of the charged part along the sides `2^J M`, corrected by `(11/(3π²)) log 2`, are
absolutely summable. -/
theorem summable_oneLoopChargedPart_doubling_base (M : ℕ) (hM : 1 ≤ M) :
    Summable fun J : ℕ ↦
      |oneLoopChargedPart (2 ^ (J + 3) * M) - oneLoopChargedPart (2 ^ (J + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log 2| := by
  have hgeo : Summable fun J : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ J :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 608522355
  exact Summable.of_nonneg_of_le (fun J ↦ abs_nonneg _)
    (abs_oneLoopChargedPart_dyadic_base_le M hM) hgeo

/-- `AH19` (`exists_abs_oneLoopChargedPart_base_add_log_sub_le`). THE LAW OF THE LOGARITHM ALONG
THE SIDES `2^J M`, WITH ITS RATE, AT EVERY BASE `M ≥ 1`: there is a constant `B` with
`|oneLoopChargedPart N + (11/(3π²)) log N − B| ≤ 2434089420 (3/4)^J` at every side
`N = 2^(J+2) M`. -/
theorem exists_abs_oneLoopChargedPart_base_add_log_sub_le (M : ℕ) (hM : 1 ≤ M) :
    ∃ B : ℝ, Filter.Tendsto
        (fun J : ℕ ↦ oneLoopChargedPart (2 ^ (J + 2) * M)
          + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ))
        Filter.atTop (nhds B)
      ∧ ∀ J : ℕ, |oneLoopChargedPart (2 ^ (J + 2) * M)
            + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ) - B|
          ≤ 2434089420 * (3 / 4 : ℝ) ^ J := by
  have hgeo : Summable fun j : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 608522355
  have hstep : ∀ n : ℕ, dist
      (oneLoopChargedPart (2 ^ (n + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (n + 2) * M : ℕ) : ℝ))
      (oneLoopChargedPart (2 ^ (n + 1 + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (n + 1 + 2) * M : ℕ) : ℝ))
      ≤ 608522355 * (3 / 4 : ℝ) ^ n := by
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    have h := abs_oneLoopChargedPart_dyadic_base_le M hM n
    have hl := log_side_succ_sub M hM n
    have e3 : n + 1 + 2 = n + 3 := rfl
    rw [e3]
    have e : oneLoopChargedPart (2 ^ (n + 3) * M)
          + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (n + 3) * M : ℕ) : ℝ)
        - (oneLoopChargedPart (2 ^ (n + 2) * M)
          + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (n + 2) * M : ℕ) : ℝ))
        = oneLoopChargedPart (2 ^ (n + 3) * M) - oneLoopChargedPart (2 ^ (n + 2) * M)
          + 11 / (3 * Real.pi ^ 2) * Real.log 2 := by
      rw [← hl]
      ring
    rw [e]
    exact h
  have hsum : Summable fun n : ℕ ↦ dist
      (oneLoopChargedPart (2 ^ (n + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (n + 2) * M : ℕ) : ℝ))
      (oneLoopChargedPart (2 ^ (n + 1 + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (n + 1 + 2) * M : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le (fun n ↦ dist_nonneg) hstep hgeo
  have hcauchy : CauchySeq fun J : ℕ ↦ oneLoopChargedPart (2 ^ (J + 2) * M)
      + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ) :=
    cauchySeq_of_summable_dist hsum
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨B, hB, fun J ↦ ?_⟩
  have h := dist_le_tsum_of_dist_le_of_tendsto
    (f := fun J : ℕ ↦ oneLoopChargedPart (2 ^ (J + 2) * M)
      + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ))
    (fun j : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ j) hstep hgeo hB J
  rw [Real.dist_eq] at h
  refine h.trans (le_of_eq ?_)
  have e1 : (fun m : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ (J + m))
      = fun m : ℕ ↦ 608522355 * (3 / 4 : ℝ) ^ J * (3 / 4 : ℝ) ^ m := by
    funext m
    rw [pow_add]
    ring
  rw [e1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-! ### The law's step in the units of the cold line -/

open Aperanton.Klitys in
/-- `AH20` (`eleven_div_three_pi_sq_mul_log_two_eq`). The step of the law per doubling of the
side is twice the one-loop step `su2OneLoopStep = (log 2)/κ`, `κ = 6π²/11`, of root 121: the
law is in Wilson's coupling `4/g²`, the cold line in the coupling `2/g²` of the kernel. -/
theorem eleven_div_three_pi_sq_mul_log_two_eq :
    11 / (3 * Real.pi ^ 2) * Real.log 2 = 2 * su2OneLoopStep := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [su2OneLoopStep_eq]
  field_simp
  ring

open Aperanton.BalabanUVMultiscale in
/-- `AH20` (`eleven_div_three_pi_sq_eq_eight_mul_beta0Coeff`). The coefficient of the logarithm
is eight times the first coefficient `b₀ = 11/(24π²)` of the beta function of `SU(2)`
(`beta0Coeff 2`): `1/g²` falls by `2 b₀ log 2` per doubling of the side. -/
theorem eleven_div_three_pi_sq_eq_eight_mul_beta0Coeff :
    11 / (3 * Real.pi ^ 2) = 8 * beta0Coeff 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold beta0Coeff
  push_cast
  field_simp
  ring

open Aperanton.Klitys in
/-- `AH20` (`abs_oneLoopChargedPart_doubling_add_two_oneLoopStep_le`). The doubling bound of
`AH18` with the step written in the units of the cold line. -/
theorem abs_oneLoopChargedPart_doubling_add_two_oneLoopStep_le (M : ℕ) (hM : 2 ≤ M) :
    |oneLoopChargedPart (4 * M) - oneLoopChargedPart (2 * M) + 2 * su2OneLoopStep|
      ≤ 608522355 / Real.sqrt M := by
  rw [← eleven_div_three_pi_sq_mul_log_two_eq]
  exact abs_oneLoopChargedPart_doubling_le M hM

open Aperanton.Klitys in
/-- `AH20` (`tendsto_oneLoopChargedPart_doubling_base`). Along the sides `2^J M` of every base
`M ≥ 1` the doubling differences of the charged part tend to minus twice the one-loop step. -/
theorem tendsto_oneLoopChargedPart_doubling_base (M : ℕ) (hM : 1 ≤ M) :
    Filter.Tendsto
      (fun J : ℕ ↦ oneLoopChargedPart (2 ^ (J + 3) * M) - oneLoopChargedPart (2 ^ (J + 2) * M))
      Filter.atTop (nhds (-(2 * su2OneLoopStep))) := by
  have hs := (summable_oneLoopChargedPart_doubling_base M hM).tendsto_atTop_zero
  have h0 : Filter.Tendsto
      (fun J : ℕ ↦ oneLoopChargedPart (2 ^ (J + 3) * M) - oneLoopChargedPart (2 ^ (J + 2) * M)
        + 11 / (3 * Real.pi ^ 2) * Real.log 2) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using hs
  have h1 := h0.sub_const (11 / (3 * Real.pi ^ 2) * Real.log 2)
  rw [eleven_div_three_pi_sq_mul_log_two_eq] at h1
  simpa using h1

/-! ### The line of constant one-loop reading -/

/-- The coupling at which the one-loop reading `β + oneLoopBackgroundShift N` of the box of
side `N` takes the value `b`. -/
noncomputable def oneLoopLine (b : ℝ) (N : ℕ) : ℝ := b - oneLoopBackgroundShift N

/-- `AH21` (`oneLoopLine_add_shift`). On the line the one-loop reading of the box is `b`. -/
theorem oneLoopLine_add_shift (b : ℝ) (N : ℕ) :
    oneLoopLine b N + oneLoopBackgroundShift N = b := by
  unfold oneLoopLine
  ring

/-- `AH21` (`oneLoopLine_even`). At the even sides the line is the charged part's: the neutral
part of the reading is `−1/4` there (root 1247). -/
theorem oneLoopLine_even (b : ℝ) (M : ℕ) (hM : 2 ≤ M) :
    oneLoopLine b (2 * M) = b + 1 / 4 - oneLoopChargedPart (2 * M) := by
  unfold oneLoopLine
  rw [oneLoopBackgroundShift_eq_charged_add_neutral, oneLoopNeutralPart_even M hM]
  ring

/-- `AH21` (`oneLoopLine_dyadic`). The same along the sides `2^k M`, `k ≥ 2`, of a base
`M ≥ 1`. -/
theorem oneLoopLine_dyadic (b : ℝ) (M : ℕ) (hM : 1 ≤ M) (k : ℕ) (hk : 2 ≤ k) :
    oneLoopLine b (2 ^ k * M) = b + 1 / 4 - oneLoopChargedPart (2 ^ k * M) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : 2 ^ (j + 2) * M = 2 * (2 ^ (j + 1) * M) := by ring
  rw [e]
  refine oneLoopLine_even b (2 ^ (j + 1) * M) ?_
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 ≤ 2 ^ (j + 1) := h2
    _ = 2 ^ (j + 1) * 1 := by ring
    _ ≤ 2 ^ (j + 1) * M := Nat.mul_le_mul_left _ hM

open Aperanton.Klitys in
/-- `AH21` (`abs_oneLoopLine_gain_sub_le`). THE GAIN OF THE LINE PER DOUBLING OF THE SIDE:
between the sides `2M` and `4M`, `M ≥ 2`, the line of every level `b` rises by twice the
one-loop step up to `608522355/√M`. -/
theorem abs_oneLoopLine_gain_sub_le (b : ℝ) (M : ℕ) (hM : 2 ≤ M) :
    |oneLoopLine b (4 * M) - oneLoopLine b (2 * M) - 2 * su2OneLoopStep|
      ≤ 608522355 / Real.sqrt M := by
  have h4 : oneLoopLine b (4 * M) = b + 1 / 4 - oneLoopChargedPart (4 * M) := by
    have e : 4 * M = 2 * (2 * M) := by ring
    rw [e]
    exact oneLoopLine_even b (2 * M) (by omega)
  rw [h4, oneLoopLine_even b M hM]
  have h := abs_oneLoopChargedPart_doubling_add_two_oneLoopStep_le M hM
  have e : b + 1 / 4 - oneLoopChargedPart (4 * M) - (b + 1 / 4 - oneLoopChargedPart (2 * M))
      - 2 * su2OneLoopStep
      = -(oneLoopChargedPart (4 * M) - oneLoopChargedPart (2 * M) + 2 * su2OneLoopStep) := by
    ring
  rw [e, abs_neg]
  exact h

open Aperanton.Klitys in
/-- `AH21` (`tendsto_oneLoopLine_gain`). Along the sides `2^J M` of every base `M ≥ 1` the gain
of the line per doubling tends to twice the one-loop step, at every level `b`. -/
theorem tendsto_oneLoopLine_gain (b : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    Filter.Tendsto
      (fun J : ℕ ↦ oneLoopLine b (2 ^ (J + 3) * M) - oneLoopLine b (2 ^ (J + 2) * M))
      Filter.atTop (nhds (2 * su2OneLoopStep)) := by
  have h := (tendsto_oneLoopChargedPart_doubling_base M hM).neg
  have e : (fun J : ℕ ↦ oneLoopLine b (2 ^ (J + 3) * M) - oneLoopLine b (2 ^ (J + 2) * M))
      = fun J : ℕ ↦ -(oneLoopChargedPart (2 ^ (J + 3) * M)
          - oneLoopChargedPart (2 ^ (J + 2) * M)) := by
    funext J
    rw [oneLoopLine_dyadic b M hM (J + 3) (by omega),
      oneLoopLine_dyadic b M hM (J + 2) (by omega)]
    ring
  rw [e]
  simpa using h

/-- `AH21` (`tendsto_oneLoopLine_atTop`). THE LINE OF CONSTANT ONE-LOOP READING DIVERGES: along
the sides `2^J M` of every base `M ≥ 1` the coupling at which the one-loop reading of the box
is `b` tends to infinity, at every level `b`. -/
theorem tendsto_oneLoopLine_atTop (b : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    Filter.Tendsto (fun J : ℕ ↦ oneLoopLine b (2 ^ (J + 2) * M)) Filter.atTop Filter.atTop := by
  obtain ⟨B, hB, -⟩ := exists_abs_oneLoopChargedPart_base_add_log_sub_le M hM
  have hc : (0 : ℝ) < 11 / (3 * Real.pi ^ 2) := by positivity
  have hN : Filter.Tendsto (fun J : ℕ ↦ 2 ^ (J + 2) * M) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun J ↦ ?_) Filter.tendsto_id
    calc J ≤ 2 ^ J := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (J + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (J + 2) * 1 := by ring
      _ ≤ 2 ^ (J + 2) * M := Nat.mul_le_mul_left _ hM
  have hlog : Filter.Tendsto (fun J : ℕ ↦ 11 / (3 * Real.pi ^ 2)
      * Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul_atTop hc
  have hneg : Filter.Tendsto (fun J : ℕ ↦ b + 1 / 4 - (oneLoopChargedPart (2 ^ (J + 2) * M)
      + 11 / (3 * Real.pi ^ 2) * Real.log ((2 ^ (J + 2) * M : ℕ) : ℝ)))
      Filter.atTop (nhds (b + 1 / 4 - B)) := hB.const_sub (b + 1 / 4)
  have h := hneg.add_atTop hlog
  refine h.congr fun J ↦ ?_
  rw [oneLoopLine_dyadic b M hM (J + 2) (by omega)]
  ring

end Aperanton.AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D
