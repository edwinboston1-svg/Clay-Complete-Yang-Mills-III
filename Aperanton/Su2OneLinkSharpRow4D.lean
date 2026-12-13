/-
  Aperanton/Su2OneLinkSharpRow4D.lean -- SU(2)'S ONE-LINK ROW WITH THE CONSTANT 8/(3π), THE COLD
  WINDOW TO π/48, AND THE ONE-LINK ANALYSIS BEHIND THE DECIMATED ROW (THE WINDOW TO 241/2000).

  Serves: step 3 of the operator's plan of 2026-11-20 21:1x, its first two rungs (staked on
  `DOCS/III-EXOTHEN-II-THE-ALPOGE-CLAIMS-OF-2026-11-20-READ-AGAINST-THE-FOUR-ROADS.md`: section
  25 at 0be5319241 for the constant `1`, section 30 at d028a53784 for the constant `8/(3π)`,
  each before its Lean), and its third rung (section 31 of that page, the decimated row: Part 8
  here, the lattice and the closing theorem in `Aperanton/PerfectDecimation`).
  `OneLinkDobrushinColdWindow4D` holds Theorem S' with the tilt lemma's
  row, `2 β` for each common plaquette on SU(2), and stops at `β = 1/36`;
  `OneLinkRowColdWindow4D` takes any row as its hypothesis.  This module PROVES the row of SU(2)
  with the constant `8/(3π)` and applies the gateway.

  HOW THE NUMBER IS OBTAINED.  `π/48` in the kernel's coupling is `π/24 = 3π/72 = 0.1309` where
  the plaquette term is normalised to `[-1, 1]`.  Before this landing its only home was a script,
  `STDLIB/build/pentapylon/g18_mad_lemma.pl` (the Pentapylon page, RESULTS 14): the bound
  `4/(3π)` of the mean absolute deviation of a coordinate under the one-link law of SU(2),
  certified on 5,434 + 9,104 rectangles of interval arithmetic.  The mechanism of that page is
  kept: the path argument of its 14.2 (the one-link law moves in `L¹` by at most the supremum,
  along the segment, of the mean absolute deviation of the tilt: `tilt_l1_le_of_mad`), the
  density of its 14.3 (`f u = exp (κ u) Psi k (1 - u²)` on `[-1, 1]`, `κ` the tilt along the
  coordinate and `k` the tilt across it), the sign `D₁ ≤ 0` of the derivative of the deviation
  in `κ`, and the bound on the axis `κ = 0` by Chebyshev's inequality (the piece (iv) of its
  14.4).  The rectangles, which certified `D₁ ≤ 0` cell by cell, are REPLACED BY A PROOF of it at
  every `(κ, k)`: the density crosses its mirror image about its mean ONCE (`single_crossing`:
  the logarithmic derivative of `Psi k` is antitone and convex on `(0, ∞)`, so its mean over the
  window `[1 - (m + t)², 1 - (m - t)²]`, whose centre falls and whose width grows with `t`, is
  monotone in `t`), and one crossing of two densities with the same first moment orders their
  second moments (`sc_moments`).  The statement on SU(2) is read off the one-variable lemma by
  the law of two coordinates of a Haar member (`pair_law`: uniform on the unit disk).  This
  desk's search of the library by the object on 2026-11-21 found no statement of it (the Weyl
  formula `Ekpyrosis.su2_probHaar_charPlaq_eq_weyl` is for class functions; a grep of
  `SU2HaarBesselEnclosure4D` and of `Hurwitz24CellSphericalDesign` found none): it is proved
  here from the translation invariance of Haar measure, the rotation invariance of the plane
  (`chord_rotation`) and Weierstrass's theorem.
  The former route of the row in this module, the variance (constant `1`, window `1/18`), is
  replaced: `su2_l1_le`, `su2_wilson_interdep_one` and `su2_cold_window_lt_18` are now
  consequences of the sharp statements.

    VR  (Part 1, the second moments).  For the one-link heat-bath law of SU(2),
        `∝ exp (κ cos θ) sin² θ` on `[0, π]`, with `hbJ n κ = ∫ sin^n θ · exp (κ cos θ)`:
        `ibp_a`, `ibp_b` (the two integrations by parts), `hasDerivAt_J` (`d/dκ hbJ n = hbK n`),
        `four_J4_le` (`4 J₄ ≤ 3 J₂`: a transverse coordinate has second moment at most `1/4`),
        `nine_J2_le` (`9 J₂ ≤ 2 √(3κ² + 36) J₄` at `κ ≥ 0`, by a monotone function),
        `variance_le` (the longitudinal variance is at most `1/4` at `κ ≥ 0`).  By formula.
    TV  (Part 2).  `tilt_l1_le_of_mad`, `tilt_l1_le_of_variance`: on a probability space, a tilt
        `exp f → exp (f + h)` whose mean absolute deviation (or whose standard deviation) along
        the whole segment is at most `M` moves the law by at most `M` in `L¹`.
    MC  (Part 3, one variable).  `shc`, `Psi` (the chord weight), `exists_logderiv`;
        `sc_moments`, `single_crossing`, `second_moment_comparison` (`D₁ ≤ 0`);
        `hasDerivAt_tJ`, `tH_quadratic`, `mad_of_axis` (the deviation does not increase along
        the axis); `axis_bound` (the axis); `chord_rotation`, `psi_rotation` (the disk identity);
        `mad_core`: for every `κ`, `k` the law `∝ exp (κ u) Psi k (1 - u²)` has mean absolute
        deviation at most `4/(3π)`, with equality at `κ = k = 0`.
    HR  (Part 4).  `class_variance_le`, `su2_variance_le` (the variance of a pairing is at most
        `qn D`); `pair_law`; `class_mad_le`, `su2_mad_le` (the mean absolute deviation of a
        pairing `Re tr (D g)` under `∝ exp (t Re tr (B g))` is at most `(8/(3π)) √(qn D)`);
        `su2_l1_sharp` (the laws of `A` and `A + D` differ by at most `(8/(3π)) t √(qn D)` in
        `L¹`), and `su2_l1_le`.
    ROW (Parts 5, 6).  `cond_eq` (every group: the one-link conditional law of Wilson's weight
        is `∝ exp (t · stapleEnergy)`), `exists_stapleEnergy_diff` (a change of another link
        enters through the common plaquettes alone), and `su2_wilson_interdep_sharp`: on a box
        with every side at least two, at `t ≥ 0`,
        `Measure.Interdep (probHaar SU2Group) (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t)
        (oneLinkC (8 / (3 * π)) t)`; `su2_wilson_interdep_one`.
    CW  (Part 7).  `su2_cold_window_lt_pi_div_48`: for every `β₁ < π/48` there is a side from
        which every coupling of `[0, β₁]` has `swapDefect4D ≤ 1/80`; `su2_cold_window_lt_18`.
    DEC (Part 8, the one-link analysis of the decimated row; added 2026-11-21).  The window of
        Part 7 is that of the row of Wilson's weight itself.  The LARGER window `β ≤ 241/2000`
        (`0.241` where the plaquette term is normalised to `[-1, 1]`) is the theorem
        `PerfectCoverDecimation4D.su2_cold_window_le_241` of `Aperanton/PerfectDecimation`: one
        link of every plaquette is integrated exactly and the row is taken for the kept links.
        What that row needs of the one-link law is proved here: `turan_lower`, `turan_upper`
        (the two-sided Turán inequality of `hbJ`), `vm_le_mbar`, `vm_sub_le`, `var_gap`,
        `third_cumulant_bound` (the mean and the cumulants), `tilt_log_taylor`,
        `su2_logZ_expansion` and `meanMat_sub_le` (the logarithm of the one-link integral as a
        pairing, and how its matrix moves), `su2_switch` (a bounded tilt enlarges a distance of
        laws by a bounded factor), and the numerical statement
        `alphaD_le : alphaD (241 / 2000) ≤ 9973 / 10000` for the row sum
        `alphaD t = 12 cDir t + 90 cMed t` (twelve direct and ninety mediated neighbours).
        Before this landing the row sum of the decimated weight had one home, the instrument
        `STDLIB/scripts/aperanton_decimation_rowsum.awk` (a crossing of one read near `0.244`);
        `alphaD_le` and the row of `Aperanton/PerfectDecimation` REPLACE that reading by a proof
        up to `0.241`.

  W = 0 for the method (Dobrushin 1968; the mean absolute deviation of a von Mises-Fisher
  coordinate, the Pentapylon page RESULTS 14; one crossing and the order of moments, the cut
  criterion of the theory of stochastic orders, whose attribution to Karlin and Novikoff 1963 is
  written from memory and was not checked against the paper; Chebyshev's sum inequality); the
  build is the earning.
  The proof of `D₁ ≤ 0` by one crossing was found at this desk on 2026-11-21 and read
  numerically on 130 cells before any Lean (`STDLIB/build/aperanton/exothen2/mad/`).

  WHAT THIS IS NOT (LAW 51).  The window of Part 7 ends at `π/48` in the kernel's coupling; with
  Part 8 and `Aperanton/PerfectDecimation` the window of SU(2) ends at `241/2000`.  The rung
  `0.305` of the normalised units has no proof: its home is still a table.  A bounded window is
  not (UNB).  No `sorry`, no added axiom, no `native_decide`.
-/
import Aperanton.OneLinkRowColdWindow4D
import Aperanton.HotDeconfinementAndLinkGap
import Aperanton.Su2SharpEquipartition4D

set_option linter.style.header false
set_option autoImplicit false

open MeasureTheory

namespace Aperanton.Su2OneLinkSharpRow4D

noncomputable section

/-! ## Part 1. The second moments of the one-link heat-bath law of SU(2) -/

section Analytic

open Real Set Filter Topology

/-- `hbJ n κ = ∫_0^π sin^n θ · exp (κ cos θ) dθ`. -/
def hbJ (n : ℕ) (κ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, sin θ ^ n * exp (κ * cos θ)

/-- `hbK n κ = ∫_0^π sin^n θ cos θ · exp (κ cos θ) dθ`. -/
def hbK (n : ℕ) (κ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, sin θ ^ n * cos θ * exp (κ * cos θ)

lemma cont_J (n : ℕ) (κ : ℝ) : Continuous fun θ : ℝ ↦ sin θ ^ n * exp (κ * cos θ) := by
  fun_prop

lemma cont_K (n : ℕ) (κ : ℝ) : Continuous fun θ : ℝ ↦ sin θ ^ n * cos θ * exp (κ * cos θ) := by
  fun_prop

/-- **V0a.** `(n + 1) hbK n = κ hbJ (n + 2)`: integrate `d/dθ [sin^{n+1} θ · e^{κ cos θ}]`. -/
theorem ibp_a (n : ℕ) (κ : ℝ) : ((n : ℝ) + 1) * hbK n κ = κ * hbJ (n + 2) κ := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1) * exp (κ * cos θ))
        (((n : ℝ) + 1) * (sin θ ^ n * cos θ * exp (κ * cos θ)) -
          κ * (sin θ ^ (n + 2) * exp (κ * cos θ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1)) (((n : ℝ) + 1) * sin θ ^ n * cos θ) θ := by
      have h := (hasDerivAt_pow (n + 1) (sin θ)).comp θ (hasDerivAt_sin θ)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun θ : ℝ ↦ exp (κ * cos θ)) (exp (κ * cos θ) * (κ * (-sin θ))) θ :=
      ((hasDerivAt_cos θ).const_mul κ).exp
    have h := h1.mul h2
    convert h using 1
    ring
  have hf : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + 1) * (sin θ ^ n * cos θ * exp (κ * cos θ)))
      volume 0 π := ((cont_K n κ).const_mul _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ : ℝ ↦ κ * (sin θ ^ (n + 2) * exp (κ * cos θ)))
      volume 0 π := ((cont_J (n + 2) κ).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf.sub hg)
  rw [intervalIntegral.integral_sub hf hg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : sin π ^ (n + 1) * exp (κ * cos π) - sin 0 ^ (n + 1) * exp (κ * cos 0) = 0 := by
    simp
  rw [h0] at h
  unfold hbK hbJ
  linarith

/-- **V0b.** `(n + 1) hbJ n - (n + 2) hbJ (n + 2) = κ hbK (n + 2)`: integrate
`d/dθ [sin^{n+1} θ cos θ · e^{κ cos θ}]`. -/
theorem ibp_b (n : ℕ) (κ : ℝ) :
    ((n : ℝ) + 1) * hbJ n κ - ((n : ℝ) + 2) * hbJ (n + 2) κ = κ * hbK (n + 2) κ := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1) * cos θ * exp (κ * cos θ))
        (((n : ℝ) + 1) * (sin θ ^ n * exp (κ * cos θ)) -
          ((n : ℝ) + 2) * (sin θ ^ (n + 2) * exp (κ * cos θ)) -
          κ * (sin θ ^ (n + 2) * cos θ * exp (κ * cos θ))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ ↦ sin θ ^ (n + 1)) (((n : ℝ) + 1) * sin θ ^ n * cos θ) θ := by
      have h := (hasDerivAt_pow (n + 1) (sin θ)).comp θ (hasDerivAt_sin θ)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun θ : ℝ ↦ exp (κ * cos θ)) (exp (κ * cos θ) * (κ * (-sin θ))) θ :=
      ((hasDerivAt_cos θ).const_mul κ).exp
    have h := (h1.mul (hasDerivAt_cos θ)).mul h2
    convert h using 1
    simp only [Pi.mul_apply]
    linear_combination (-(((n : ℝ) + 1) * sin θ ^ n * exp (κ * cos θ))) * sin_sq_add_cos_sq θ
  have hf : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + 1) * (sin θ ^ n * exp (κ * cos θ)))
      volume 0 π := ((cont_J n κ).const_mul _).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun θ : ℝ ↦ ((n : ℝ) + 2) * (sin θ ^ (n + 2) * exp (κ * cos θ)))
      volume 0 π := ((cont_J (n + 2) κ).const_mul _).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun θ : ℝ ↦ κ * (sin θ ^ (n + 2) * cos θ * exp (κ * cos θ)))
      volume 0 π := ((cont_K (n + 2) κ).const_mul _).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hf.sub hg).sub hk)
  rw [intervalIntegral.integral_sub (hf.sub hg) hk, intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have h0 : sin π ^ (n + 1) * cos π * exp (κ * cos π) -
      sin 0 ^ (n + 1) * cos 0 * exp (κ * cos 0) = 0 := by
    simp
  rw [h0] at h
  unfold hbK hbJ
  linarith

/-- **V0'.** `d/dκ hbJ n = hbK n`. -/
theorem hasDerivAt_J (n : ℕ) (κ₀ : ℝ) : HasDerivAt (hbJ n) (hbK n κ₀) κ₀ := by
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) π → ∀ x ∈ Metric.ball κ₀ 1,
      ‖sin t ^ n * cos t * exp (x * cos t)‖ ≤ exp (|κ₀| + 1) := by
    refine Eventually.of_forall fun t _ x hx ↦ ?_
    have hx' : |x - κ₀| < 1 := by
      rwa [Metric.mem_ball, Real.dist_eq] at hx
    have hxabs : |x| ≤ |κ₀| + 1 := by
      have h1 : |x| ≤ |x - κ₀| + |κ₀| := by
        have := abs_add_le (x - κ₀) κ₀
        simpa using this
      linarith
    have hexp : x * cos t ≤ |κ₀| + 1 := by
      have h1 : x * cos t ≤ |x * cos t| := le_abs_self _
      have h2 : |x * cos t| ≤ |x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
    have hs : |sin t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
    have hc : |cos t| ≤ 1 := abs_cos_le_one t
    have he : exp (x * cos t) ≤ exp (|κ₀| + 1) := exp_le_exp.mpr hexp
    calc |sin t| ^ n * |cos t| * exp (x * cos t)
        ≤ 1 * 1 * exp (|κ₀| + 1) :=
          mul_le_mul (mul_le_mul hs hc (abs_nonneg _) zero_le_one) he (exp_pos _).le
            (by norm_num)
      _ = exp (|κ₀| + 1) := by ring
  have hdiff : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) π → ∀ x ∈ Metric.ball κ₀ 1,
      HasDerivAt (fun x : ℝ ↦ sin t ^ n * exp (x * cos t))
        (sin t ^ n * cos t * exp (x * cos t)) x := by
    refine Eventually.of_forall fun t _ x _ ↦ ?_
    have h0 : HasDerivAt (fun y : ℝ ↦ y * cos t) (cos t) x := hasDerivAt_mul_const (cos t)
    have h := (h0.exp).const_mul (sin t ^ n)
    convert h using 1
    ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℝ) (t : ℝ) ↦ sin t ^ n * exp (x * cos t))
    (F' := fun (x : ℝ) (t : ℝ) ↦ sin t ^ n * cos t * exp (x * cos t))
    (x₀ := κ₀) (s := Metric.ball κ₀ 1) (a := 0) (b := π) (bound := fun _ ↦ exp (|κ₀| + 1))
    (μ := volume)
    (Metric.ball_mem_nhds κ₀ one_pos)
    (Eventually.of_forall fun x ↦ (cont_J n x).aestronglyMeasurable)
    ((cont_J n κ₀).intervalIntegrable _ _)
    (cont_K n κ₀).aestronglyMeasurable
    hbound intervalIntegrable_const hdiff
  exact h.2

/-- `hbJ n κ > 0`. -/
theorem J_pos (n : ℕ) (κ : ℝ) : 0 < hbJ n κ := by
  unfold hbJ
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((cont_J n κ).intervalIntegrable _ _)
    (fun θ hθ ↦ ?_) pi_pos
  exact mul_pos (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) n) (exp_pos _)

/-- **V1.** `4 hbJ 4 ≤ 3 hbJ 2`: the second moment of the longitudinal coordinate is at least
`1/4`. -/
theorem four_J4_le (κ : ℝ) : 4 * hbJ 4 κ ≤ 3 * hbJ 2 κ := by
  have h1 := ibp_b 2 κ
  have h2 := ibp_a 4 κ
  norm_num at h1 h2
  have h6 := J_pos 6 κ
  have hk : κ * hbK 4 κ = κ ^ 2 * hbJ 6 κ / 5 := by
    have : hbK 4 κ = κ * hbJ 6 κ / 5 := by linarith
    rw [this]
    ring
  have hnn : 0 ≤ κ ^ 2 * hbJ 6 κ / 5 := by positivity
  linarith

/-- The function whose monotonicity gives V2. -/
def hbPsi (κ : ℝ) : ℝ :=
  κ ^ 4 * exp (sqrt (3 * κ ^ 2 + 36) / 2) *
    (hbJ 4 κ / 3 - 3 * hbJ 2 κ / (2 * sqrt (3 * κ ^ 2 + 36)))

/-- The derivative of `hbPsi`, for every `κ`. -/
theorem hasDerivAt_Psi (κ : ℝ) :
    HasDerivAt hbPsi
      ((4 * κ ^ 3 * exp (sqrt (3 * κ ^ 2 + 36) / 2) +
          κ ^ 4 * (exp (sqrt (3 * κ ^ 2 + 36) / 2) *
            (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36)) / 2))) *
          (hbJ 4 κ / 3 - 3 * hbJ 2 κ / (2 * sqrt (3 * κ ^ 2 + 36))) +
        κ ^ 4 * exp (sqrt (3 * κ ^ 2 + 36) / 2) *
          (hbK 4 κ / 3 -
            (3 * hbK 2 κ * (2 * sqrt (3 * κ ^ 2 + 36)) -
                3 * hbJ 2 κ * (2 * (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36))))) /
              (2 * sqrt (3 * κ ^ 2 + 36)) ^ 2)) κ := by
  have hpos : (0 : ℝ) < 3 * κ ^ 2 + 36 := by positivity
  have hR0 : sqrt (3 * κ ^ 2 + 36) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have h0 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 + 36) (3 * (2 * κ)) κ := by
    have h := ((hasDerivAt_pow 2 κ).const_mul 3).add_const 36
    simpa using h
  have hR : HasDerivAt (fun x : ℝ ↦ sqrt (3 * x ^ 2 + 36))
      (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36))) κ := h0.sqrt hpos.ne'
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * κ ^ 3) κ := by
    have h := hasDerivAt_pow 4 κ
    simpa using h
  have hb : HasDerivAt (fun x : ℝ ↦ exp (sqrt (3 * x ^ 2 + 36) / 2))
      (exp (sqrt (3 * κ ^ 2 + 36) / 2) * (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36)) / 2)) κ :=
    (hR.div_const 2).exp
  have hc : HasDerivAt (fun x : ℝ ↦ hbJ 4 x / 3 - 3 * hbJ 2 x / (2 * sqrt (3 * x ^ 2 + 36)))
      (hbK 4 κ / 3 -
        (3 * hbK 2 κ * (2 * sqrt (3 * κ ^ 2 + 36)) -
            3 * hbJ 2 κ * (2 * (3 * (2 * κ) / (2 * sqrt (3 * κ ^ 2 + 36))))) /
          (2 * sqrt (3 * κ ^ 2 + 36)) ^ 2) κ :=
    ((hasDerivAt_J 4 κ).div_const 3).sub
      (((hasDerivAt_J 2 κ).const_mul 3).div (hR.const_mul 2) (mul_ne_zero two_ne_zero hR0))
  exact (ha.mul hb).mul hc

/-- For `κ > 0` the derivative of `hbPsi` is `κ³ e^{R/2} hbJ 2 · c₂` with
`c₂ = 1 - 6/R - 9κ²/(4R²) + 9κ²/(2R³) = (R - 6)³/(4R³) ≥ 0`. -/
theorem deriv_Psi_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv hbPsi κ := by
  rw [(hasDerivAt_Psi κ).deriv]
  set R : ℝ := sqrt (3 * κ ^ 2 + 36) with hRdef
  have hpos : (0 : ℝ) < 3 * κ ^ 2 + 36 := by positivity
  have hR2 : R ^ 2 = 3 * κ ^ 2 + 36 := sq_sqrt hpos.le
  have hRpos : 0 < R := sqrt_pos.mpr hpos
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hR0 : R ≠ 0 := hRpos.ne'
  have hR6 : 6 ≤ R := by
    by_contra hcon
    have hlt : R < 6 := not_le.mp hcon
    have hprod : 0 < (6 - R) * (6 + R) := mul_pos (by linarith) (by linarith)
    nlinarith [hprod, hR2, sq_nonneg κ]
  have hk2 : hbK 2 κ = κ * hbJ 4 κ / 3 := by
    have h := ibp_a 2 κ
    norm_num at h
    linarith
  have hk4 : hbK 4 κ = (3 * hbJ 2 κ - 4 * hbJ 4 κ) / κ := by
    have h := ibp_b 2 κ
    norm_num at h
    rw [eq_div_iff hκ0]
    linarith
  have hid : (4 * κ ^ 3 * exp (R / 2) + κ ^ 4 * (exp (R / 2) * (3 * (2 * κ) / (2 * R) / 2))) *
        (hbJ 4 κ / 3 - 3 * hbJ 2 κ / (2 * R)) +
      κ ^ 4 * exp (R / 2) *
        (hbK 4 κ / 3 -
          (3 * hbK 2 κ * (2 * R) - 3 * hbJ 2 κ * (2 * (3 * (2 * κ) / (2 * R)))) / (2 * R) ^ 2) =
      κ ^ 3 * exp (R / 2) * hbJ 2 κ *
        (1 - 6 / R - 9 * κ ^ 2 / (4 * R ^ 2) + 9 * κ ^ 2 / (2 * R ^ 3)) := by
    rw [hk2, hk4]
    field_simp
    ring
  rw [hid]
  have hκ2 : κ ^ 2 = (R ^ 2 - 36) / 3 := by rw [hR2]; ring
  have hc2 : 1 - 6 / R - 9 * κ ^ 2 / (4 * R ^ 2) + 9 * κ ^ 2 / (2 * R ^ 3) =
      (R - 6) ^ 3 / (4 * R ^ 3) := by
    rw [hκ2]
    field_simp
    ring
  rw [hc2]
  have hJ2 := J_pos 2 κ
  have h63 : 0 ≤ (R - 6) ^ 3 := pow_nonneg (by linarith) 3
  have hden : 0 < 4 * R ^ 3 := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_pos hκ 3).le (exp_pos _).le) hJ2.le)
    (div_nonneg h63 hden.le)

/-- **V2.** For `κ ≥ 0`: `9 hbJ 2 ≤ 2 √(3κ² + 36) hbJ 4`. -/
theorem nine_J2_le {κ : ℝ} (hκ : 0 ≤ κ) : 9 * hbJ 2 κ ≤ 2 * sqrt (3 * κ ^ 2 + 36) * hbJ 4 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := ibp_b 2 0
    norm_num at h
    have h36 : sqrt (3 * (0 : ℝ) ^ 2 + 36) = 6 := by
      rw [show (3 * (0 : ℝ) ^ 2 + 36) = 6 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h36]
    linarith
  · have hmono : MonotoneOn hbPsi (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hasDerivAt_Psi x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hasDerivAt_Psi x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      exact deriv_Psi_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : hbPsi 0 = 0 := by simp [hbPsi]
    rw [hP0] at hle
    have hRpos : 0 < sqrt (3 * κ ^ 2 + 36) := sqrt_pos.mpr (by positivity)
    have hfac : 0 < κ ^ 4 * exp (sqrt (3 * κ ^ 2 + 36) / 2) := by positivity
    have hinner : 0 ≤ hbJ 4 κ / 3 - 3 * hbJ 2 κ / (2 * sqrt (3 * κ ^ 2 + 36)) := by
      unfold hbPsi at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    have h2 : 3 * hbJ 2 κ / (2 * sqrt (3 * κ ^ 2 + 36)) ≤ hbJ 4 κ / 3 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h2
    linarith

/-- **V3, THE VARIANCE.** For `κ ≥ 0` the longitudinal coordinate of the heat-bath law has variance
at most `1/4`:  `hbJ 2 (hbJ 2 - hbJ 4) - (κ hbJ 4 / 3)² ≤ (hbJ 2)² / 4`. -/
theorem variance_le {κ : ℝ} (hκ : 0 ≤ κ) :
    hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - (κ * hbJ 4 κ / 3) ^ 2 ≤ hbJ 2 κ ^ 2 / 4 := by
  have hpos : (0 : ℝ) < 3 * κ ^ 2 + 36 := by positivity
  have hR2 : sqrt (3 * κ ^ 2 + 36) ^ 2 = 3 * κ ^ 2 + 36 := sq_sqrt hpos.le
  have hRpos : 0 < sqrt (3 * κ ^ 2 + 36) := sqrt_pos.mpr hpos
  have h9 := nine_J2_le hκ
  have h4 := four_J4_le κ
  have hJ2 := J_pos 2 κ
  have hJ4 := J_pos 4 κ
  -- `(9 hbJ 2)² ≤ (2 R hbJ 4)²` and `0 ≤ 36 hbJ 4 (3 hbJ 2 - 4 hbJ 4)`
  have hsq : (9 * hbJ 2 κ) ^ 2 ≤ (2 * sqrt (3 * κ ^ 2 + 36) * hbJ 4 κ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h9 2
  have hexp : (2 * sqrt (3 * κ ^ 2 + 36) * hbJ 4 κ) ^ 2 = 4 * (3 * κ ^ 2 + 36) * hbJ 4 κ ^ 2 := by
    rw [mul_pow, mul_pow, hR2]
    ring
  rw [hexp] at hsq
  have hT : 0 ≤ 36 * hbJ 4 κ * (3 * hbJ 2 κ - 4 * hbJ 4 κ) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [hsq, hT]

end Analytic

open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SwapDefectEnlargement
open Aperanton.OneLinkDobrushinColdWindow4D

/-! ## Part 2. A tilt moves a law by at most its mean absolute deviation -/

section Tilt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma integrable_of_bdd {F : Ω → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ x, |F x| ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

omit [MeasurableSpace Ω] in
private lemma tilt_le {f h : Ω → ℝ} {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf)
    (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) (x : Ω) :
    Real.exp (f x + τ * h x) ≤ Real.exp (Cf + |τ| * Ch) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : f x ≤ Cf := le_trans (le_abs_self _) (hfb x)
  have h2 : τ * h x ≤ |τ| * Ch := by
    calc τ * h x ≤ |τ * h x| := le_abs_self _
      _ = |τ| * |h x| := abs_mul _ _
      _ ≤ |τ| * Ch := mul_le_mul_of_nonneg_left (hhb x) (abs_nonneg _)
  linarith

omit [MeasurableSpace Ω] in
private lemma tilt_ge {f h : Ω → ℝ} {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf)
    (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) (x : Ω) :
    Real.exp (-(Cf + |τ| * Ch)) ≤ Real.exp (f x + τ * h x) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : -Cf ≤ f x := (abs_le.mp (hfb x)).1
  have h3 : |τ * h x| ≤ |τ| * Ch := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hhb x) (abs_nonneg _)
  have h2 : -(|τ| * Ch) ≤ τ * h x := by linarith [neg_abs_le (τ * h x)]
  linarith

private lemma integrable_tilt {f h ψ : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hψ : Measurable ψ) {Cf Ch Cψ : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hψb : ∀ x, |ψ x| ≤ Cψ) (τ : ℝ) :
    Integrable (fun x ↦ ψ x * Real.exp (f x + τ * h x)) μ := by
  refine integrable_of_bdd (hψ.mul (hf.add (hh.const_mul τ)).exp)
    (C := Cψ * Real.exp (Cf + |τ| * Ch)) fun x ↦ ?_
  have hCψ : 0 ≤ Cψ := le_trans (abs_nonneg _) (hψb x)
  change |ψ x * Real.exp (f x + τ * h x)| ≤ _
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (hψb x) (tilt_le hfb hhb τ x) (Real.exp_pos _).le hCψ

private lemma integrable_weight {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) :
    Integrable (fun x ↦ Real.exp (f x + τ * h x)) μ := by
  have h1 := integrable_tilt (μ := μ) hf hh (measurable_const (a := (1 : ℝ))) hfb hhb
    (Cψ := 1) (fun _ ↦ by norm_num) τ
  simpa only [one_mul] using h1

private lemma weight_integral_pos {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) (τ : ℝ) :
    0 < ∫ x, Real.exp (f x + τ * h x) ∂μ := by
  have hmono := integral_mono (integrable_const (μ := μ) (Real.exp (-(Cf + |τ| * Ch))))
    (integrable_weight (μ := μ) hf hh hfb hhb τ) (fun x ↦ tilt_ge hfb hhb τ x)
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

private lemma hasDerivAt_integral_tilt {f h ψ : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hψ : Measurable ψ) {Cf Ch Cψ : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hψb : ∀ x, |ψ x| ≤ Cψ) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x, ψ x * Real.exp (f x + τ * h x) ∂μ)
      (∫ x, ψ x * h x * Real.exp (f x + τ₀ * h x) ∂μ) τ₀ := by
  have hmeasF : ∀ τ : ℝ, Measurable fun x ↦ ψ x * Real.exp (f x + τ * h x) := fun τ ↦
    hψ.mul (hf.add (hh.const_mul τ)).exp
  have hmeasF' : Measurable fun x ↦ ψ x * h x * Real.exp (f x + τ₀ * h x) :=
    (hψ.mul hh).mul (hf.add (hh.const_mul τ₀)).exp
  have hbound : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball τ₀ 1,
      ‖ψ x * h x * Real.exp (f x + τ * h x)‖ ≤
        Cψ * Ch * Real.exp (Cf + (|τ₀| + 1) * Ch) := by
    refine Filter.Eventually.of_forall fun x τ hτ ↦ ?_
    have hCh : 0 ≤ Ch := le_trans (abs_nonneg _) (hhb x)
    have hCψ : 0 ≤ Cψ := le_trans (abs_nonneg _) (hψb x)
    have hτ' : |τ| ≤ |τ₀| + 1 := by
      have h1 : |τ - τ₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hτ
      have h2 : |τ| ≤ |τ - τ₀| + |τ₀| := by
        have h3 := abs_add_le (τ - τ₀) τ₀
        rwa [sub_add_cancel] at h3
      linarith
    have hexp : Real.exp (f x + τ * h x) ≤ Real.exp (Cf + (|τ₀| + 1) * Ch) := by
      refine le_trans (tilt_le hfb hhb τ x) (Real.exp_le_exp.mpr ?_)
      have h4 := mul_le_mul_of_nonneg_right hτ' hCh
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul (hψb x) (hhb x) (abs_nonneg _) hCψ) hexp
      (Real.exp_pos _).le (mul_nonneg hCψ hCh)
  have hdiff : ∀ᵐ x ∂μ, ∀ τ ∈ Metric.ball τ₀ 1,
      HasDerivAt (fun τ : ℝ ↦ ψ x * Real.exp (f x + τ * h x))
        (ψ x * h x * Real.exp (f x + τ * h x)) τ := by
    refine Filter.Eventually.of_forall fun x τ _ ↦ ?_
    have h0 : HasDerivAt (fun y : ℝ ↦ f x + y * h x) (h x) τ :=
      (hasDerivAt_mul_const (h x)).const_add (f x)
    have h1 := (h0.exp).const_mul (ψ x)
    convert h1 using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (τ : ℝ) (x : Ω) ↦ ψ x * Real.exp (f x + τ * h x))
    (F' := fun (τ : ℝ) (x : Ω) ↦ ψ x * h x * Real.exp (f x + τ * h x))
    (x₀ := τ₀) (s := Metric.ball τ₀ 1)
    (bound := fun _ ↦ Cψ * Ch * Real.exp (Cf + (|τ₀| + 1) * Ch)) (μ := μ)
    (Metric.ball_mem_nhds τ₀ one_pos)
    (Filter.Eventually.of_forall fun τ ↦ (hmeasF τ).aestronglyMeasurable)
    (integrable_tilt hf hh hψ hfb hhb hψb τ₀) hmeasF'.aestronglyMeasurable hbound
    (integrable_const _) hdiff).2

/-- The key step: the derivative of a tilted mean of a function bounded by one is at most the
mean absolute deviation of the tilt. In integrals, with no division. -/
private lemma key_mad {f h φ : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    (hφ : Measurable φ) {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch)
    (hφb : ∀ x, |φ x| ≤ 1) {M : ℝ} (τ : ℝ)
    (hmad : ∫ x, |(∫ y, Real.exp (f y + τ * h y) ∂μ) * h x -
          ∫ y, h y * Real.exp (f y + τ * h y) ∂μ| * Real.exp (f x + τ * h x) ∂μ ≤
        M * (∫ y, Real.exp (f y + τ * h y) ∂μ) ^ 2) :
    (∫ x, φ x * h x * Real.exp (f x + τ * h x) ∂μ) * (∫ x, Real.exp (f x + τ * h x) ∂μ) -
        (∫ x, φ x * Real.exp (f x + τ * h x) ∂μ) *
          (∫ x, h x * Real.exp (f x + τ * h x) ∂μ) ≤
      M * (∫ x, Real.exp (f x + τ * h x) ∂μ) ^ 2 := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (f y + τ * h y) ∂μ := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℝ, Z1 = ∫ y, h y * Real.exp (f y + τ * h y) ∂μ := ⟨_, rfl⟩
  rw [← hZ, ← hZ1] at hmad
  rw [← hZ, ← hZ1]
  have hφhb : ∀ x, |φ x * h x| ≤ 1 * Ch := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul (hφb x) (hhb x) (abs_nonneg _) zero_le_one
  have iφh : Integrable (fun x ↦ φ x * h x * Real.exp (f x + τ * h x)) μ :=
    integrable_tilt hf hh (ψ := fun x ↦ φ x * h x) (hφ.mul hh) hfb hhb hφhb τ
  have iφ : Integrable (fun x ↦ φ x * Real.exp (f x + τ * h x)) μ :=
    integrable_tilt hf hh hφ hfb hhb hφb τ
  have hfun : (fun x ↦ φ x * (Z * h x - Z1) * Real.exp (f x + τ * h x)) =
      fun x ↦ Z * (φ x * h x * Real.exp (f x + τ * h x)) -
        Z1 * (φ x * Real.exp (f x + τ * h x)) := by
    funext x
    ring
  have iL : Integrable (fun x ↦ φ x * (Z * h x - Z1) * Real.exp (f x + τ * h x)) μ := by
    rw [hfun]
    exact (iφh.const_mul Z).sub (iφ.const_mul Z1)
  have hlin : ∫ x, φ x * (Z * h x - Z1) * Real.exp (f x + τ * h x) ∂μ =
      (∫ x, φ x * h x * Real.exp (f x + τ * h x) ∂μ) * Z -
        (∫ x, φ x * Real.exp (f x + τ * h x) ∂μ) * Z1 := by
    rw [hfun, integral_sub (iφh.const_mul Z) (iφ.const_mul Z1), integral_const_mul,
      integral_const_mul]
    ring
  have iR : Integrable (fun x ↦ |Z * h x - Z1| * Real.exp (f x + τ * h x)) μ := by
    refine integrable_of_bdd
      ((continuous_abs.measurable.comp ((hh.const_mul Z).sub_const Z1)).mul
        (hf.add (hh.const_mul τ)).exp)
      (C := (|Z| * Ch + |Z1|) * Real.exp (Cf + |τ| * Ch)) fun x ↦ ?_
    rw [abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : |Z * h x - Z1| ≤ |Z| * Ch + |Z1| := by
      calc |Z * h x - Z1| ≤ |Z * h x| + |Z1| := abs_sub _ _
        _ = |Z| * |h x| + |Z1| := by rw [abs_mul]
        _ ≤ |Z| * Ch + |Z1| := by
          have h2 := mul_le_mul_of_nonneg_left (hhb x) (abs_nonneg Z)
          linarith
    exact mul_le_mul h1 (tilt_le hfb hhb τ x) (Real.exp_pos _).le
      (le_trans (abs_nonneg _) h1)
  rw [← hlin]
  refine le_trans (integral_mono iL iR fun x ↦ ?_) hmad
  have h1 : φ x * (Z * h x - Z1) ≤ |Z * h x - Z1| := by
    calc φ x * (Z * h x - Z1) ≤ |φ x * (Z * h x - Z1)| := le_abs_self _
      _ = |φ x| * |Z * h x - Z1| := abs_mul _ _
      _ ≤ 1 * |Z * h x - Z1| := mul_le_mul_of_nonneg_right (hφb x) (abs_nonneg _)
      _ = |Z * h x - Z1| := one_mul _
  have key : φ x * (Z * h x - Z1) * Real.exp (f x + τ * h x) ≤
      |Z * h x - Z1| * Real.exp (f x + τ * h x) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  exact key

/-- **TV1, THE TILT BOUND BY THE MEAN ABSOLUTE DEVIATION.** On a probability space, for bounded
measurable `f`, `h`: if under every tilted law `∝ exp (f + τ h)`, `0 ≤ τ ≤ 1`, the mean absolute
deviation of `h` is at most `M` (written with no division), then the laws `∝ exp f` and
`∝ exp (f + h)` differ by at most `M` in `L¹`. -/
theorem tilt_l1_le_of_mad {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h) {Cf Ch : ℝ}
    (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) {M : ℝ}
    (hmad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∫ x, |(∫ y, Real.exp (f y + τ * h y) ∂μ) * h x -
          ∫ y, h y * Real.exp (f y + τ * h y) ∂μ| * Real.exp (f x + τ * h x) ∂μ ≤
        M * (∫ y, Real.exp (f y + τ * h y) ∂μ) ^ 2) :
    ∫ x, |Real.exp (f x) / (∫ y, Real.exp (f y) ∂μ) -
        Real.exp (f x + h x) / (∫ y, Real.exp (f y + h y) ∂μ)| ∂μ ≤ M := by
  classical
  have hZpos := fun τ : ℝ ↦ weight_integral_pos (μ := μ) hf hh hfb hhb τ
  obtain ⟨φ, hφ⟩ : ∃ φ : Ω → ℝ, φ = fun x ↦
      if Real.exp (f x + 1 * h x) / (∫ y, Real.exp (f y + 1 * h y) ∂μ) ≤
        Real.exp (f x + 0 * h x) / (∫ y, Real.exp (f y + 0 * h y) ∂μ) then (-1 : ℝ) else 1 :=
    ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    exact Measurable.ite (measurableSet_le
      (((hf.add (hh.const_mul 1)).exp).div_const _)
      (((hf.add (hh.const_mul 0)).exp).div_const _)) measurable_const measurable_const
  have hφb : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    rw [hφ]
    change |(if _ then (-1 : ℝ) else 1)| ≤ 1
    split_ifs <;> norm_num
  have habs : ∀ x, |Real.exp (f x + 0 * h x) / (∫ y, Real.exp (f y + 0 * h y) ∂μ) -
        Real.exp (f x + 1 * h x) / (∫ y, Real.exp (f y + 1 * h y) ∂μ)| =
      φ x * (Real.exp (f x + 1 * h x) / (∫ y, Real.exp (f y + 1 * h y) ∂μ)) -
        φ x * (Real.exp (f x + 0 * h x) / (∫ y, Real.exp (f y + 0 * h y) ∂μ)) := fun x ↦ by
    rw [hφ]
    change _ = (if _ then (-1 : ℝ) else 1) * _ - (if _ then (-1 : ℝ) else 1) * _
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))]
      ring
  have hN : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ ↦ ∫ x, φ x * Real.exp (f x + τ * h x) ∂μ)
      (∫ x, φ x * h x * Real.exp (f x + τ₀ * h x) ∂μ) τ₀ := fun τ₀ ↦
    hasDerivAt_integral_tilt hf hh hφm hfb hhb hφb τ₀
  have hZd : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ ↦ ∫ x, Real.exp (f x + τ * h x) ∂μ)
      (∫ x, h x * Real.exp (f x + τ₀ * h x) ∂μ) τ₀ := fun τ₀ ↦ by
    have h1 := hasDerivAt_integral_tilt (μ := μ) hf hh (measurable_const (a := (1 : ℝ)))
      hfb hhb (Cψ := 1) (fun _ ↦ by norm_num) τ₀
    simpa only [one_mul] using h1
  have hΨ : ∀ τ₀ : ℝ, HasDerivAt
      (fun τ : ℝ ↦ (∫ x, φ x * Real.exp (f x + τ * h x) ∂μ) /
        ∫ x, Real.exp (f x + τ * h x) ∂μ)
      (((∫ x, φ x * h x * Real.exp (f x + τ₀ * h x) ∂μ) *
            (∫ x, Real.exp (f x + τ₀ * h x) ∂μ) -
          (∫ x, φ x * Real.exp (f x + τ₀ * h x) ∂μ) *
            (∫ x, h x * Real.exp (f x + τ₀ * h x) ∂μ)) /
        (∫ x, Real.exp (f x + τ₀ * h x) ∂μ) ^ 2) τ₀ := fun τ₀ ↦
    (hN τ₀).div (hZd τ₀) (hZpos τ₀).ne'
  have hderiv : ∀ τ ∈ interior (Set.Icc (0 : ℝ) 1),
      deriv (fun τ : ℝ ↦ (∫ x, φ x * Real.exp (f x + τ * h x) ∂μ) /
        ∫ x, Real.exp (f x + τ * h x) ∂μ) τ ≤ M := fun τ hτ ↦ by
    rw [(hΨ τ).deriv, div_le_iff₀ (pow_pos (hZpos τ) 2)]
    exact key_mad hf hh hφm hfb hhb hφb τ (hmad τ (interior_subset hτ))
  have hmvt := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (f := fun τ : ℝ ↦ (∫ x, φ x * Real.exp (f x + τ * h x) ∂μ) /
      ∫ x, Real.exp (f x + τ * h x) ∂μ)
    (fun τ _ ↦ (hΨ τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hΨ τ).differentiableAt.differentiableWithinAt) hderiv
    0 (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have i1 : ∀ τ : ℝ, Integrable (fun x ↦ φ x * (Real.exp (f x + τ * h x) /
      ∫ y, Real.exp (f y + τ * h y) ∂μ)) μ := fun τ ↦ by
    have h1 := (integrable_tilt (μ := μ) hf hh hφm hfb hhb hφb τ).div_const
      (∫ y, Real.exp (f y + τ * h y) ∂μ)
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    exact mul_div_assoc _ _ _
  have e1 : ∀ τ : ℝ, ∫ x, φ x * (Real.exp (f x + τ * h x) /
        ∫ y, Real.exp (f y + τ * h y) ∂μ) ∂μ =
      (∫ x, φ x * Real.exp (f x + τ * h x) ∂μ) / ∫ x, Real.exp (f x + τ * h x) ∂μ :=
    fun τ ↦ by
      rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      exact (mul_div_assoc _ _ _).symm
  have hfin : ∫ x, |Real.exp (f x + 0 * h x) / (∫ y, Real.exp (f y + 0 * h y) ∂μ) -
      Real.exp (f x + 1 * h x) / (∫ y, Real.exp (f y + 1 * h y) ∂μ)| ∂μ ≤ M := by
    rw [integral_congr_ae (Filter.Eventually.of_forall habs), integral_sub (i1 1) (i1 0),
      e1 1, e1 0]
    linarith [hmvt]
  simpa only [zero_mul, add_zero, one_mul] using hfin

/-- The variance of the tilt bounds its mean absolute deviation. In integrals, with no
division. -/
private lemma mad_of_variance {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) {M : ℝ} (hM : 0 < M) (τ : ℝ)
    (hvar : (∫ y, Real.exp (f y + τ * h y) ∂μ) *
          (∫ y, h y ^ 2 * Real.exp (f y + τ * h y) ∂μ) -
        (∫ y, h y * Real.exp (f y + τ * h y) ∂μ) ^ 2 ≤
      M ^ 2 * (∫ y, Real.exp (f y + τ * h y) ∂μ) ^ 2) :
    ∫ x, |(∫ y, Real.exp (f y + τ * h y) ∂μ) * h x -
          ∫ y, h y * Real.exp (f y + τ * h y) ∂μ| * Real.exp (f x + τ * h x) ∂μ ≤
      M * (∫ y, Real.exp (f y + τ * h y) ∂μ) ^ 2 := by
  have iE := integrable_weight (μ := μ) hf hh hfb hhb τ
  have hZpos := weight_integral_pos (μ := μ) hf hh hfb hhb τ
  have iEh : Integrable (fun x ↦ h x * Real.exp (f x + τ * h x)) μ :=
    integrable_tilt hf hh hh hfb hhb hhb τ
  have iEh2 : Integrable (fun x ↦ h x ^ 2 * Real.exp (f x + τ * h x)) μ :=
    integrable_tilt hf hh (hh.pow_const 2) hfb hhb (Cψ := Ch ^ 2)
      (fun x ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hhb x) 2) τ
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (f y + τ * h y) ∂μ := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℝ, Z1 = ∫ y, h y * Real.exp (f y + τ * h y) ∂μ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∫ y, h y ^ 2 * Real.exp (f y + τ * h y) ∂μ := ⟨_, rfl⟩
  rw [← hZ, ← hZ1, ← hS] at hvar
  rw [← hZ] at hZpos
  rw [← hZ, ← hZ1]
  have iR : Integrable (fun x ↦ |Z * h x - Z1| * Real.exp (f x + τ * h x)) μ := by
    refine integrable_of_bdd
      ((continuous_abs.measurable.comp ((hh.const_mul Z).sub_const Z1)).mul
        (hf.add (hh.const_mul τ)).exp)
      (C := (|Z| * Ch + |Z1|) * Real.exp (Cf + |τ| * Ch)) fun x ↦ ?_
    rw [abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : |Z * h x - Z1| ≤ |Z| * Ch + |Z1| := by
      calc |Z * h x - Z1| ≤ |Z * h x| + |Z1| := abs_sub _ _
        _ = |Z| * |h x| + |Z1| := by rw [abs_mul]
        _ ≤ |Z| * Ch + |Z1| := by
          have h2 := mul_le_mul_of_nonneg_left (hhb x) (abs_nonneg Z)
          linarith
    exact mul_le_mul h1 (tilt_le hfb hhb τ x) (Real.exp_pos _).le
      (le_trans (abs_nonneg _) h1)
  have i1 : Integrable (fun x ↦ (M ^ 2 * Z ^ 2 + Z1 ^ 2) * Real.exp (f x + τ * h x)) μ :=
    iE.const_mul _
  have i2 : Integrable (fun x ↦ 2 * Z * Z1 * (h x * Real.exp (f x + τ * h x))) μ :=
    iEh.const_mul _
  have i3 : Integrable (fun x ↦ Z ^ 2 * (h x ^ 2 * Real.exp (f x + τ * h x))) μ :=
    iEh2.const_mul _
  have i12 : Integrable (fun x ↦ (M ^ 2 * Z ^ 2 + Z1 ^ 2) * Real.exp (f x + τ * h x) -
      2 * Z * Z1 * (h x * Real.exp (f x + τ * h x))) μ := i1.sub i2
  have i123 : Integrable (fun x ↦ (M ^ 2 * Z ^ 2 + Z1 ^ 2) * Real.exp (f x + τ * h x) -
      2 * Z * Z1 * (h x * Real.exp (f x + τ * h x)) +
      Z ^ 2 * (h x ^ 2 * Real.exp (f x + τ * h x))) μ := i12.add i3
  have iL : Integrable (fun x ↦ 2 * M * Z * (|Z * h x - Z1| * Real.exp (f x + τ * h x))) μ :=
    iR.const_mul _
  have hpt : ∀ x, 2 * M * Z * (|Z * h x - Z1| * Real.exp (f x + τ * h x)) ≤
      (M ^ 2 * Z ^ 2 + Z1 ^ 2) * Real.exp (f x + τ * h x) -
        2 * Z * Z1 * (h x * Real.exp (f x + τ * h x)) +
        Z ^ 2 * (h x ^ 2 * Real.exp (f x + τ * h x)) := fun x ↦ by
    have he := Real.exp_pos (f x + τ * h x)
    have h2 : 2 * (M * Z) * |Z * h x - Z1| ≤ (M * Z) ^ 2 + (Z * h x - Z1) ^ 2 := by
      nlinarith [sq_nonneg (M * Z - |Z * h x - Z1|), sq_abs (Z * h x - Z1)]
    have h3 := mul_le_mul_of_nonneg_right h2 he.le
    calc 2 * M * Z * (|Z * h x - Z1| * Real.exp (f x + τ * h x))
        = 2 * (M * Z) * |Z * h x - Z1| * Real.exp (f x + τ * h x) := by ring
      _ ≤ ((M * Z) ^ 2 + (Z * h x - Z1) ^ 2) * Real.exp (f x + τ * h x) := h3
      _ = _ := by ring
  have hint := integral_mono iL i123 hpt
  have hRint : ∫ x, ((M ^ 2 * Z ^ 2 + Z1 ^ 2) * Real.exp (f x + τ * h x) -
      2 * Z * Z1 * (h x * Real.exp (f x + τ * h x)) +
      Z ^ 2 * (h x ^ 2 * Real.exp (f x + τ * h x))) ∂μ =
      (M ^ 2 * Z ^ 2 + Z1 ^ 2) * Z - 2 * Z * Z1 * Z1 + Z ^ 2 * S := by
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, ← hZ, ← hZ1, ← hS]
  rw [integral_const_mul, hRint] at hint
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, |Z * h x - Z1| * Real.exp (f x + τ * h x) ∂μ :=
    ⟨_, rfl⟩
  rw [← hI] at hint
  rw [← hI]
  have h1 : Z * (Z * S - Z1 ^ 2) ≤ Z * (M ^ 2 * Z ^ 2) :=
    mul_le_mul_of_nonneg_left hvar hZpos.le
  have h2 : 2 * M * Z * I ≤ 2 * M * Z * (M * Z ^ 2) := by nlinarith [hint, h1]
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- **TV2, THE TILT BOUND BY THE VARIANCE.** On a probability space, for bounded measurable
`f`, `h` and `M > 0`: if under every tilted law `∝ exp (f + τ h)`, `0 ≤ τ ≤ 1`, the variance of
`h` is at most `M²` (written with no division), then the laws `∝ exp f` and `∝ exp (f + h)`
differ by at most `M` in `L¹`. -/
theorem tilt_l1_le_of_variance {f h : Ω → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Cf Ch : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hhb : ∀ x, |h x| ≤ Ch) {M : ℝ} (hM : 0 < M)
    (hvar : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (∫ y, Real.exp (f y + τ * h y) ∂μ) *
          (∫ y, h y ^ 2 * Real.exp (f y + τ * h y) ∂μ) -
        (∫ y, h y * Real.exp (f y + τ * h y) ∂μ) ^ 2 ≤
      M ^ 2 * (∫ y, Real.exp (f y + τ * h y) ∂μ) ^ 2) :
    ∫ x, |Real.exp (f x) / (∫ y, Real.exp (f y) ∂μ) -
        Real.exp (f x + h x) / (∫ y, Real.exp (f y + h y) ∂μ)| ∂μ ≤ M :=
  tilt_l1_le_of_mad hf hh hfb hhb fun τ hτ ↦
    mad_of_variance hf hh hfb hhb hM τ (hvar τ hτ)

end Tilt

/-! ## Part 3. The sharp one-link lemma in one variable -/

section OneVariable

open Set

/-! ### The chord weight `Psi` and its logarithmic derivative -/

/-- `shc z = ∫₀¹ cosh (z r) dr`. -/
def shc (z : ℝ) : ℝ := ∫ r in (0 : ℝ)..1, Real.cosh (z * r)

lemma shc_ii (z : ℝ) : IntervalIntegrable (fun r : ℝ ↦ Real.cosh (z * r)) volume 0 1 :=
  (by fun_prop : Continuous fun r : ℝ ↦ Real.cosh (z * r)).intervalIntegrable 0 1

lemma shc_zero : shc 0 = 1 := by
  unfold shc
  simp

lemma shc_eq {z : ℝ} (hz : z ≠ 0) : shc z = Real.sinh z / z := by
  unfold shc
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ Real.sinh (z * r) / z) (Real.cosh (z * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ ↦ z * r) z r := by
      simpa using (hasDerivAt_id r).const_mul z
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.sinh (z * r)) (Real.cosh (z * r) * z) r :=
      (Real.hasDerivAt_sinh (z * r)).comp r h1
    have h3 := h2.div_const z
    have e : Real.cosh (z * r) * z / z = Real.cosh (z * r) := by field_simp
    rw [e] at h3
    exact h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (shc_ii z)]
  simp

lemma one_le_shc (z : ℝ) : 1 ≤ shc z := by
  unfold shc
  have h := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := (1 : ℝ))) (shc_ii z)
    (fun r _ ↦ Real.one_le_cosh (z * r))
  simpa using h

lemma shc_pos (z : ℝ) : 0 < shc z := lt_of_lt_of_le one_pos (one_le_shc z)

lemma shc_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : shc a ≤ shc b := by
  unfold shc
  refine intervalIntegral.integral_mono_on zero_le_one (shc_ii a) (shc_ii b) fun r hr ↦ ?_
  rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg ha hr.1),
    abs_of_nonneg (mul_nonneg (le_trans ha hab) hr.1)]
  exact mul_le_mul_of_nonneg_right hab hr.1

lemma continuous_shc : Continuous shc := by
  have h : Continuous (Function.uncurry fun (z r : ℝ) ↦ Real.cosh (z * r)) :=
    Real.continuous_cosh.comp (continuous_fst.mul continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

/-- `Psi k v = 2 √v shc (k √v)`. -/
def Psi (k v : ℝ) : ℝ := 2 * Real.sqrt v * shc (k * Real.sqrt v)

lemma Psi_of_nonpos (k : ℝ) {v : ℝ} (hv : v ≤ 0) : Psi k v = 0 := by
  unfold Psi
  rw [Real.sqrt_eq_zero_of_nonpos hv]
  simp

lemma Psi_pos (k : ℝ) {v : ℝ} (hv : 0 < v) : 0 < Psi k v := by
  unfold Psi
  exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hv)) (shc_pos _)

lemma continuous_Psi (k : ℝ) : Continuous (Psi k) := by
  unfold Psi
  exact (continuous_const.mul Real.continuous_sqrt).mul
    (continuous_shc.comp (continuous_const.mul Real.continuous_sqrt))

/-! ### `k = 0` -/

lemma Psi_zero_eq (v : ℝ) : Psi 0 v = 2 * Real.sqrt v := by
  unfold Psi
  rw [zero_mul, shc_zero, mul_one]

lemma hasDerivAt_Psi_zero {v : ℝ} (hv : 0 < v) :
    HasDerivAt (Psi 0) (1 / (2 * v) * Psi 0 v) v := by
  have hfun : Psi 0 = fun v ↦ 2 * Real.sqrt v := funext Psi_zero_eq
  have h := (Real.hasDerivAt_sqrt hv.ne').const_mul 2
  rw [hfun]
  refine h.congr_deriv ?_
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
  have e1 : 2 * (1 / (2 * Real.sqrt v)) = 2 / (2 * Real.sqrt v) := by ring
  have e2 : 1 / (2 * v) * (2 * Real.sqrt v) = 2 * Real.sqrt v / (2 * v) := by ring
  rw [e1, e2, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-4 : ℝ) * hsq

lemma antitoneOn_inv_two : AntitoneOn (fun v : ℝ ↦ 1 / (2 * v)) (Ioi 0) := by
  intro a ha b _ hab
  exact one_div_le_one_div_of_le (by have := mem_Ioi.mp ha; positivity) (by linarith)

lemma convexOn_inv_two : ConvexOn ℝ (Ioi (0 : ℝ)) (fun v : ℝ ↦ 1 / (2 * v)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hy0 : 0 < y := mem_Ioi.mp hy
  simp only [smul_eq_mul]
  have hs : 0 < a * x + b * y := by
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx0) (mul_nonneg hb hy0.le)
    · have hb1 : b = 1 := by rw [← ha', zero_add] at hab; exact hab
      rw [← ha', hb1, zero_mul, zero_add, one_mul]
      exact hy0
  have hxy : 2 ≤ x / y + y / x := by
    rw [div_add_div _ _ hy0.ne' hx0.ne', le_div_iff₀ (mul_pos hy0 hx0)]
    nlinarith [sq_nonneg (x - y)]
  have hval : (a * (1 / (2 * x)) + b * (1 / (2 * y))) * (2 * (a * x + b * y)) =
      a ^ 2 + b ^ 2 + a * b * (x / y + y / x) := by
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)]
  rw [hval]
  have hab2 : a ^ 2 + b ^ 2 + 2 * (a * b) = 1 := by
    have : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hb)]

/-! ### `k > 0` -/

/-- `y z = cosh z / (z sinh z)`. -/
def yfun (z : ℝ) : ℝ := Real.cosh z / (z * Real.sinh z)

lemma hasDerivAt_yfun {z : ℝ} (hz : 0 < z) :
    HasDerivAt yfun (-(1 / (z * Real.sinh z ^ 2) + Real.cosh z / (z ^ 2 * Real.sinh z))) z := by
  have hs : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hz' : z ≠ 0 := hz.ne'
  have hs' : Real.sinh z ≠ 0 := hs.ne'
  have hden : HasDerivAt (fun z : ℝ ↦ z * Real.sinh z) (1 * Real.sinh z + z * Real.cosh z) z :=
    (hasDerivAt_id z).mul (Real.hasDerivAt_sinh z)
  have h := (Real.hasDerivAt_cosh z).div hden (mul_pos hz hs).ne'
  unfold yfun
  refine h.congr_deriv ?_
  change (Real.sinh z * (z * Real.sinh z) - Real.cosh z * (1 * Real.sinh z + z * Real.cosh z)) /
      (z * Real.sinh z) ^ 2 =
    -(1 / (z * Real.sinh z ^ 2) + Real.cosh z / (z ^ 2 * Real.sinh z))
  have hnum : Real.sinh z * (z * Real.sinh z) - Real.cosh z * (1 * Real.sinh z + z * Real.cosh z) =
      -(z + Real.cosh z * Real.sinh z) := by
    linear_combination (-z) * Real.cosh_sq z
  rw [hnum]
  field_simp

/-- for `k > 0`: `μ_k v = (k²/2) y (k √v)`. -/
def muK (k v : ℝ) : ℝ := k ^ 2 / 2 * yfun (k * Real.sqrt v)

lemma hasDerivAt_Psi_pos {k v : ℝ} (hk : 0 < k) (hv : 0 < v) :
    HasDerivAt (Psi k) (muK k v * Psi k v) v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hz : 0 < k * Real.sqrt v := mul_pos hk hs
  have hsh : 0 < Real.sinh (k * Real.sqrt v) := Real.sinh_pos_iff.mpr hz
  have hk' : k ≠ 0 := hk.ne'
  have hs' : Real.sqrt v ≠ 0 := hs.ne'
  have hsh' : Real.sinh (k * Real.sqrt v) ≠ 0 := hsh.ne'
  have hev : Psi k =ᶠ[nhds v] fun w ↦ 2 / k * Real.sinh (k * Real.sqrt w) := by
    filter_upwards [Ioi_mem_nhds hv] with w hw
    have hw' : 0 < Real.sqrt w := Real.sqrt_pos.mpr (mem_Ioi.mp hw)
    have hw'' : Real.sqrt w ≠ 0 := hw'.ne'
    unfold Psi
    rw [shc_eq (mul_pos hk hw').ne']
    field_simp
  have hin : HasDerivAt (fun w : ℝ ↦ k * Real.sqrt w) (k * (1 / (2 * Real.sqrt v))) v :=
    (Real.hasDerivAt_sqrt hv.ne').const_mul k
  have hsinh : HasDerivAt (fun w : ℝ ↦ Real.sinh (k * Real.sqrt w))
      (Real.cosh (k * Real.sqrt v) * (k * (1 / (2 * Real.sqrt v)))) v := hin.sinh
  have hfull := hsinh.const_mul (2 / k)
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  have hval : Psi k v = 2 / k * Real.sinh (k * Real.sqrt v) := hev.eq_of_nhds
  rw [hval]
  unfold muK yfun
  field_simp

/-- minus the derivative of `μ_k`. -/
def Qk (k v : ℝ) : ℝ :=
  k ^ 3 / (4 * Real.sqrt v) * (1 / (k * Real.sqrt v * Real.sinh (k * Real.sqrt v) ^ 2) +
    Real.cosh (k * Real.sqrt v) / ((k * Real.sqrt v) ^ 2 * Real.sinh (k * Real.sqrt v)))

lemma hasDerivAt_muK {k v : ℝ} (hk : 0 < k) (hv : 0 < v) : HasDerivAt (muK k) (-Qk k v) v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hin : HasDerivAt (fun w : ℝ ↦ k * Real.sqrt w) (k * (1 / (2 * Real.sqrt v))) v :=
    (Real.hasDerivAt_sqrt hv.ne').const_mul k
  have hy : HasDerivAt (fun w : ℝ ↦ yfun (k * Real.sqrt w))
      (-(1 / (k * Real.sqrt v * Real.sinh (k * Real.sqrt v) ^ 2) +
          Real.cosh (k * Real.sqrt v) / ((k * Real.sqrt v) ^ 2 * Real.sinh (k * Real.sqrt v))) *
        (k * (1 / (2 * Real.sqrt v)))) v :=
    HasDerivAt.comp (h₂ := yfun) v (hasDerivAt_yfun (mul_pos hk hs)) hin
  have h := hy.const_mul (k ^ 2 / 2)
  unfold muK
  refine h.congr_deriv ?_
  unfold Qk
  ring

lemma Qk_nonneg {k v : ℝ} (hk : 0 < k) (hv : 0 < v) : 0 ≤ Qk k v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hz : 0 < k * Real.sqrt v := mul_pos hk hs
  have hsh : 0 < Real.sinh (k * Real.sqrt v) := Real.sinh_pos_iff.mpr hz
  have hch : 0 < Real.cosh (k * Real.sqrt v) := Real.cosh_pos _
  unfold Qk
  have h1 : 0 ≤ k ^ 3 / (4 * Real.sqrt v) := by positivity
  have h2 : 0 ≤ 1 / (k * Real.sqrt v * Real.sinh (k * Real.sqrt v) ^ 2) :=
    div_nonneg zero_le_one (mul_pos hz (pow_pos hsh 2)).le
  have h3 : 0 ≤ Real.cosh (k * Real.sqrt v) /
      ((k * Real.sqrt v) ^ 2 * Real.sinh (k * Real.sqrt v)) :=
    div_nonneg hch.le (mul_pos (pow_pos hz 2) hsh).le
  exact mul_nonneg h1 (add_nonneg h2 h3)

lemma Qk_anti {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) : Qk k b ≤ Qk k a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsab : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = k * Real.sqrt a := ⟨_, rfl⟩
  obtain ⟨z', hzdef'⟩ : ∃ z' : ℝ, z' = k * Real.sqrt b := ⟨_, rfl⟩
  have hz : 0 < z := by rw [hzdef]; exact mul_pos hk hsa
  have hzz : z ≤ z' := by rw [hzdef, hzdef']; exact mul_le_mul_of_nonneg_left hsab hk.le
  have hz' : 0 < z' := lt_of_lt_of_le hz hzz
  have hS : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hS' : 0 < Real.sinh z' := Real.sinh_pos_iff.mpr hz'
  have hSS : Real.sinh z ≤ Real.sinh z' := Real.sinh_le_sinh.mpr hzz
  have hC : 0 < Real.cosh z := Real.cosh_pos z
  have hC' : 0 < Real.cosh z' := Real.cosh_pos z'
  unfold Qk
  rw [← hzdef, ← hzdef']
  -- the three antitone pieces
  have hA : k ^ 3 / (4 * Real.sqrt b) ≤ k ^ 3 / (4 * Real.sqrt a) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hB : 1 / (z' * Real.sinh z' ^ 2) ≤ 1 / (z * Real.sinh z ^ 2) := by
    refine one_div_le_one_div_of_le (mul_pos hz (pow_pos hS 2)) ?_
    exact mul_le_mul hzz (pow_le_pow_left₀ hS.le hSS 2) (pow_pos hS 2).le hz'.le
  have hcoth : Real.cosh z' / Real.sinh z' ≤ Real.cosh z / Real.sinh z := by
    rw [div_le_div_iff₀ hS' hS]
    have hsub := Real.sinh_sub z' z
    have hnn : 0 ≤ Real.sinh (z' - z) := Real.sinh_nonneg_iff.mpr (by linarith)
    nlinarith [hsub, hnn]
  have hinv : 1 / z' ^ 2 ≤ 1 / z ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hz 2) (pow_le_pow_left₀ hz.le hzz 2)
  have hCc : Real.cosh z' / (z' ^ 2 * Real.sinh z') ≤ Real.cosh z / (z ^ 2 * Real.sinh z) := by
    have e1 : Real.cosh z' / (z' ^ 2 * Real.sinh z') =
        Real.cosh z' / Real.sinh z' * (1 / z' ^ 2) := by
      field_simp
    have e2 : Real.cosh z / (z ^ 2 * Real.sinh z) = Real.cosh z / Real.sinh z * (1 / z ^ 2) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul hcoth hinv (by positivity) (div_pos hC hS).le
  have hsum0 : 0 ≤ 1 / (z' * Real.sinh z' ^ 2) + Real.cosh z' / (z' ^ 2 * Real.sinh z') := by
    have := div_pos hC' (mul_pos (pow_pos hz' 2) hS')
    have := div_pos one_pos (mul_pos hz' (pow_pos hS' 2))
    linarith
  exact mul_le_mul hA (add_le_add hB hCc) hsum0 (by positivity)

lemma muK_props {k : ℝ} (hk : 0 < k) :
    ContinuousOn (muK k) (Ioi 0) ∧ AntitoneOn (muK k) (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) (muK k) := by
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (muK k) (-Qk k v) v := fun v hv ↦
    hasDerivAt_muK hk (mem_Ioi.mp hv)
  have hcont : ContinuousOn (muK k) (Ioi 0) := fun v hv ↦
    (hd v hv).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (muK k) (interior (Ioi 0)) := by
    rw [interior_Ioi]
    exact fun v hv ↦ (hd v hv).differentiableAt.differentiableWithinAt
  refine ⟨hcont, ?_, ?_⟩
  · refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont hdiff fun v hv ↦ ?_
    rw [interior_Ioi] at hv
    rw [(hd v hv).deriv]
    linarith [Qk_nonneg hk (mem_Ioi.mp hv)]
  · refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hcont hdiff ?_
    rw [interior_Ioi]
    intro a ha b hb hab
    rw [(hd a ha).deriv, (hd b hb).deriv]
    linarith [Qk_anti hk (mem_Ioi.mp ha) hab]

/-- **HY.** The logarithmic derivative of `Psi k` on `(0, ∞)`: continuous, antitone, convex. -/
theorem exists_logderiv {k : ℝ} (hk : 0 ≤ k) : ∃ μ : ℝ → ℝ,
    (∀ v, 0 < v → HasDerivAt (Psi k) (μ v * Psi k v) v) ∧
    ContinuousOn μ (Ioi 0) ∧ AntitoneOn μ (Ioi 0) ∧ ConvexOn ℝ (Ioi 0) μ := by
  rcases hk.lt_or_eq with hpos | h0
  · exact ⟨muK k, fun v hv ↦ hasDerivAt_Psi_pos hpos hv, muK_props hpos⟩
  · rw [← h0]
    refine ⟨fun v ↦ 1 / (2 * v), fun v hv ↦ hasDerivAt_Psi_zero hv, ?_, antitoneOn_inv_two,
      convexOn_inv_two⟩
    exact fun v hv ↦ (ContinuousAt.div continuousAt_const (continuousAt_const.mul continuousAt_id)
      (mul_pos two_pos (mem_Ioi.mp hv)).ne').continuousWithinAt

/-! ### Evenness, and the chord integral -/

lemma shc_neg (z : ℝ) : shc (-z) = shc z := by
  unfold shc
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [neg_mul, Real.cosh_neg]

lemma Psi_neg (k v : ℝ) : Psi (-k) v = Psi k v := by
  unfold Psi
  rw [neg_mul, shc_neg]

/-- `Psi k v` is the integral of `exp (k y)` over the chord `|y| ≤ √v`. -/
lemma Psi_eq_chord (k v : ℝ) :
    Psi k v = ∫ y in (-Real.sqrt v)..Real.sqrt v, Real.exp (k * y) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt v := ⟨_, rfl⟩
  unfold Psi
  rw [← ha]
  have hce : Continuous fun y : ℝ ↦ Real.exp (k * y) := by fun_prop
  have hcn : Continuous fun y : ℝ ↦ Real.exp (k * -y) := by fun_prop
  -- split at `0` and reflect the left half
  have hsplit : (∫ y in (-a)..0, Real.exp (k * y)) + ∫ y in (0 : ℝ)..a, Real.exp (k * y) =
      ∫ y in (-a)..a, Real.exp (k * y) :=
    intervalIntegral.integral_add_adjacent_intervals (hce.intervalIntegrable _ _)
      (hce.intervalIntegrable _ _)
  have hrefl : ∫ y in (-a)..0, Real.exp (k * y) = ∫ y in (0 : ℝ)..a, Real.exp (k * -y) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (fun y : ℝ ↦ Real.exp (k * y))
    rw [neg_zero] at h
    exact h.symm
  have hsum : (∫ y in (0 : ℝ)..a, Real.exp (k * -y)) + ∫ y in (0 : ℝ)..a, Real.exp (k * y) =
      ∫ y in (0 : ℝ)..a, 2 * Real.cosh (k * y) := by
    rw [← intervalIntegral.integral_add (hcn.intervalIntegrable _ _)
      (hce.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    change Real.exp (k * -y) + Real.exp (k * y) = 2 * Real.cosh (k * y)
    rw [Real.cosh_eq, mul_neg]
    ring
  have hscale : a * ∫ r in (0 : ℝ)..1, Real.cosh (k * (a * r)) =
      ∫ y in (0 : ℝ)..a, Real.cosh (k * y) := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun y : ℝ ↦ Real.cosh (k * y)) a
    rw [mul_zero, mul_one, smul_eq_mul] at h
    exact h
  have hfun : (∫ r in (0 : ℝ)..1, Real.cosh (k * a * r)) =
      ∫ r in (0 : ℝ)..1, Real.cosh (k * (a * r)) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      rw [mul_assoc]
  rw [← hsplit, hrefl, hsum, intervalIntegral.integral_const_mul, ← hscale]
  unfold shc
  rw [hfun]
  ring

/-! ### The bound on the axis -/

/-- `∫_{-1}^{1} |u| √(1 - u²) du = 2/3`. -/
lemma integral_abs_mul_sqrt :
    ∫ u in (-1 : ℝ)..1, |u| * Real.sqrt (1 - u ^ 2) = 2 / 3 := by
  -- the primitive `A u = -(1/3) (√(1 - u²))³`
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun u ↦ -(1 / 3) * Real.sqrt (1 - u ^ 2) ^ 3 := ⟨_, rfl⟩
  have hcs : Continuous fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hAc : Continuous A := by
    rw [hA]
    exact continuous_const.mul (hcs.pow 3)
  have hf'c : Continuous fun u : ℝ ↦ u * Real.sqrt (1 - u ^ 2) := continuous_id.mul hcs
  have hAd : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt A (u * Real.sqrt (1 - u ^ 2)) u := by
    intro u hu
    have hv : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hv
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * u)) u := by
      have h := (hasDerivAt_pow 2 u).const_sub 1
      convert h using 1
      norm_num
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (1 / (2 * Real.sqrt (1 - u ^ 2)) * -(2 * u)) u :=
      HasDerivAt.comp (h₂ := Real.sqrt) u (Real.hasDerivAt_sqrt hv.ne') h1
    have h3 := (h2.pow 3).const_mul (-(1 / 3) : ℝ)
    rw [hA]
    refine h3.congr_deriv ?_
    have hs' : Real.sqrt (1 - u ^ 2) ≠ 0 := hs.ne'
    field_simp
    ring
  have hR : ∫ u in (0 : ℝ)..1, u * Real.sqrt (1 - u ^ 2) = A 1 - A 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hAc.continuousOn
      (fun u hu ↦ hAd u ⟨by linarith [hu.1], hu.2⟩) (hf'c.intervalIntegrable _ _)
  have hL : ∫ u in (-1 : ℝ)..0, u * Real.sqrt (1 - u ^ 2) = A 0 - A (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hAc.continuousOn
      (fun u hu ↦ hAd u ⟨hu.1, by linarith [hu.2]⟩) (hf'c.intervalIntegrable _ _)
  have hA1 : A 1 = 0 := by
    rw [hA]
    norm_num
  have hAm1 : A (-1) = 0 := by
    rw [hA]
    norm_num
  have hA0 : A 0 = -(1 / 3) := by
    rw [hA]
    norm_num
  have hcabs : Continuous fun u : ℝ ↦ |u| * Real.sqrt (1 - u ^ 2) := continuous_abs.mul hcs
  have hsplit : (∫ u in (-1 : ℝ)..0, |u| * Real.sqrt (1 - u ^ 2)) +
      ∫ u in (0 : ℝ)..1, |u| * Real.sqrt (1 - u ^ 2) =
      ∫ u in (-1 : ℝ)..1, |u| * Real.sqrt (1 - u ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals (hcabs.intervalIntegrable _ _)
      (hcabs.intervalIntegrable _ _)
  have hneg : ∫ u in (-1 : ℝ)..0, |u| * Real.sqrt (1 - u ^ 2) =
      -∫ u in (-1 : ℝ)..0, u * Real.sqrt (1 - u ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hu
    change |u| * Real.sqrt (1 - u ^ 2) = -(u * Real.sqrt (1 - u ^ 2))
    rw [abs_of_nonpos hu.2]
    ring
  have hpos : ∫ u in (0 : ℝ)..1, |u| * Real.sqrt (1 - u ^ 2) =
      ∫ u in (0 : ℝ)..1, u * Real.sqrt (1 - u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [abs_of_nonneg hu.1]
  rw [← hsplit, hneg, hpos, hL, hR, hA1, hAm1, hA0]
  norm_num

/-- **CLAIM B, THE BOUND ON THE AXIS.** With no tilt along the axis, the mean absolute deviation
of the law `∝ Psi k (1 - u²)` on `[-1, 1]` is at most `4 / (3π)`, at every `k ≥ 0`: the weight
is the semicircle times a function that decreases in `|u|` (Chebyshev). -/
theorem axis_bound {k : ℝ} (hk : 0 ≤ k) :
    ∫ u in (-1 : ℝ)..1, |u| * Psi k (1 - u ^ 2) ≤
      4 / (3 * Real.pi) * ∫ u in (-1 : ℝ)..1, Psi k (1 - u ^ 2) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 / (3 * Real.pi) := ⟨_, rfl⟩
  have hπ := Real.pi_pos
  have ha0 : 0 ≤ a := by
    rw [ha]
    positivity
  obtain ⟨ga, hga⟩ : ∃ ga : ℝ, ga = shc (k * Real.sqrt (1 - a ^ 2)) := ⟨_, rfl⟩
  have hcs : Continuous fun u : ℝ ↦ Real.sqrt (1 - u ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hcg : Continuous fun u : ℝ ↦ shc (k * Real.sqrt (1 - u ^ 2)) :=
    continuous_shc.comp (continuous_const.mul hcs)
  have hcabs : Continuous fun u : ℝ ↦ |u| - a := continuous_abs.sub continuous_const
  -- pointwise: `(|u| - a)` and `shc (k √(1 - u²)) - ga` have opposite signs
  have hpt : ∀ u ∈ Icc (-1 : ℝ) 1,
      (|u| - a) * (Real.sqrt (1 - u ^ 2) * shc (k * Real.sqrt (1 - u ^ 2))) ≤
        ga * ((|u| - a) * Real.sqrt (1 - u ^ 2)) := by
    intro u _
    have hs0 : 0 ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_nonneg _
    have habs : |u| * |u| = u * u := abs_mul_abs_self u
    rcases le_total a |u| with hau | hua
    · have hle : Real.sqrt (1 - u ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [mul_self_le_mul_self ha0 hau, habs]
      have hg : shc (k * Real.sqrt (1 - u ^ 2)) ≤ ga := by
        rw [hga]
        exact shc_mono (mul_nonneg hk hs0) (mul_le_mul_of_nonneg_left hle hk)
      have h1 : 0 ≤ (|u| - a) * Real.sqrt (1 - u ^ 2) := mul_nonneg (by linarith) hs0
      nlinarith [mul_le_mul_of_nonneg_left hg h1]
    · have hle : Real.sqrt (1 - a ^ 2) ≤ Real.sqrt (1 - u ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [mul_self_le_mul_self (abs_nonneg u) hua, habs]
      have hg : ga ≤ shc (k * Real.sqrt (1 - u ^ 2)) := by
        rw [hga]
        exact shc_mono (mul_nonneg hk (Real.sqrt_nonneg _)) (mul_le_mul_of_nonneg_left hle hk)
      have h1 : 0 ≤ (a - |u|) * Real.sqrt (1 - u ^ 2) := mul_nonneg (by linarith) hs0
      nlinarith [mul_le_mul_of_nonneg_left hg h1]
  have hL : Continuous fun u : ℝ ↦
      (|u| - a) * (Real.sqrt (1 - u ^ 2) * shc (k * Real.sqrt (1 - u ^ 2))) :=
    hcabs.mul (hcs.mul hcg)
  have hR : Continuous fun u : ℝ ↦ ga * ((|u| - a) * Real.sqrt (1 - u ^ 2)) :=
    continuous_const.mul (hcabs.mul hcs)
  have hmono : ∫ u in (-1 : ℝ)..1,
        (|u| - a) * (Real.sqrt (1 - u ^ 2) * shc (k * Real.sqrt (1 - u ^ 2))) ≤
      ∫ u in (-1 : ℝ)..1, ga * ((|u| - a) * Real.sqrt (1 - u ^ 2)) :=
    intervalIntegral.integral_mono_on (by norm_num) (hL.intervalIntegrable _ _)
      (hR.intervalIntegrable _ _) hpt
  -- the semicircle: `a` is its mean absolute deviation
  have h23 : a * (Real.pi / 2) = 2 / 3 := by
    rw [ha, div_mul_div_comm, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have hzero : ∫ u in (-1 : ℝ)..1, ga * ((|u| - a) * Real.sqrt (1 - u ^ 2)) = 0 := by
    have hfun : (fun u : ℝ ↦ (|u| - a) * Real.sqrt (1 - u ^ 2)) =
        fun u ↦ |u| * Real.sqrt (1 - u ^ 2) - a * Real.sqrt (1 - u ^ 2) := by
      funext u
      ring
    have i1 : IntervalIntegrable (fun u : ℝ ↦ |u| * Real.sqrt (1 - u ^ 2)) volume (-1) 1 :=
      (continuous_abs.mul hcs).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ ↦ a * Real.sqrt (1 - u ^ 2)) volume (-1) 1 :=
      (continuous_const.mul hcs).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, hfun, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, integral_abs_mul_sqrt, integral_sqrt_one_sub_sq, h23,
      sub_self, mul_zero]
  -- from the weight `Psi` to the semicircle
  have hcΨ : Continuous fun u : ℝ ↦ Psi k (1 - u ^ 2) :=
    (continuous_Psi k).comp (continuous_const.sub (continuous_id.pow 2))
  have e1 : a * ∫ u in (-1 : ℝ)..1, Psi k (1 - u ^ 2) =
      ∫ u in (-1 : ℝ)..1, a * Psi k (1 - u ^ 2) :=
    (intervalIntegral.integral_const_mul a _).symm
  have e2 : (∫ u in (-1 : ℝ)..1, |u| * Psi k (1 - u ^ 2)) -
      ∫ u in (-1 : ℝ)..1, a * Psi k (1 - u ^ 2) =
      ∫ u in (-1 : ℝ)..1, (|u| * Psi k (1 - u ^ 2) - a * Psi k (1 - u ^ 2)) :=
    (intervalIntegral.integral_sub ((continuous_abs.mul hcΨ).intervalIntegrable _ _)
      ((continuous_const.mul hcΨ).intervalIntegrable _ _)).symm
  have e3 : ∫ u in (-1 : ℝ)..1, (|u| * Psi k (1 - u ^ 2) - a * Psi k (1 - u ^ 2)) =
      ∫ u in (-1 : ℝ)..1,
        2 * ((|u| - a) * (Real.sqrt (1 - u ^ 2) * shc (k * Real.sqrt (1 - u ^ 2)))) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      unfold Psi
      ring
  have e4 : ∫ u in (-1 : ℝ)..1,
        2 * ((|u| - a) * (Real.sqrt (1 - u ^ 2) * shc (k * Real.sqrt (1 - u ^ 2)))) =
      2 * ∫ u in (-1 : ℝ)..1,
        (|u| - a) * (Real.sqrt (1 - u ^ 2) * shc (k * Real.sqrt (1 - u ^ 2))) :=
    intervalIntegral.integral_const_mul 2 _
  rw [← ha]
  linarith

/-! ### One crossing gives the comparison of the second moments -/

lemma ii_of_contOn {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ContinuousOn φ (Icc a b)) :
    IntervalIntegrable φ volume a b :=
  h.intervalIntegrable_of_Icc hab

/-- **SC1.** One crossing of two nonnegative densities with equal first moments. -/
theorem sc_moments {g h : ℝ → ℝ} {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hh0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ h t)
    (hcross : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (t - c) * (h t - g t))
    (hmean : ∫ t in (0 : ℝ)..T, t * g t = ∫ t in (0 : ℝ)..T, t * h t) :
    (∫ t in (0 : ℝ)..T, t ^ 2 * g t) * (∫ t in (0 : ℝ)..T, h t) ≤
      (∫ t in (0 : ℝ)..T, t ^ 2 * h t) * (∫ t in (0 : ℝ)..T, g t) := by
  have hid : ContinuousOn (fun t : ℝ ↦ t) (Icc 0 T) := continuousOn_id
  have ig : IntervalIntegrable g volume 0 T := ii_of_contOn hT.le hg
  have ih : IntervalIntegrable h volume 0 T := ii_of_contOn hT.le hh
  have i1g : IntervalIntegrable (fun t : ℝ ↦ t * g t) volume 0 T :=
    ii_of_contOn hT.le (hid.mul hg)
  have i1h : IntervalIntegrable (fun t : ℝ ↦ t * h t) volume 0 T :=
    ii_of_contOn hT.le (hid.mul hh)
  have i2g : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * g t) volume 0 T :=
    ii_of_contOn hT.le ((hid.pow 2).mul hg)
  have i2h : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * h t) volume 0 T :=
    ii_of_contOn hT.le ((hid.pow 2).mul hh)
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, G0 = ∫ t in (0 : ℝ)..T, g t := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℝ, H0 = ∫ t in (0 : ℝ)..T, h t := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℝ, G1 = ∫ t in (0 : ℝ)..T, t * g t := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : ℝ, H1 = ∫ t in (0 : ℝ)..T, t * h t := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ, G2 = ∫ t in (0 : ℝ)..T, t ^ 2 * g t := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : ℝ, H2 = ∫ t in (0 : ℝ)..T, t ^ 2 * h t := ⟨_, rfl⟩
  have hGH1 : G1 = H1 := by rw [hG1, hH1, hmean]
  have hH0nn : 0 ≤ H0 := by
    rw [hH0]
    exact intervalIntegral.integral_nonneg hT.le hh0
  have hH2nn : 0 ≤ H2 := by
    rw [hH2]
    exact intervalIntegral.integral_nonneg hT.le fun t ht ↦ mul_nonneg (sq_nonneg t) (hh0 t ht)
  -- the two integrals of the crossing
  have e1 : ∫ t in (0 : ℝ)..T, t * ((t - c) * (h t - g t)) = (H2 - G2) - c * (H1 - G1) := by
    have hfun : (fun t : ℝ ↦ t * ((t - c) * (h t - g t))) =
        fun t ↦ (t ^ 2 * h t - t ^ 2 * g t) - c * (t * h t - t * g t) := by
      funext t
      ring
    have s2 : ∫ t in (0 : ℝ)..T, (t ^ 2 * h t - t ^ 2 * g t) = H2 - G2 := by
      rw [intervalIntegral.integral_sub i2h i2g, ← hH2, ← hG2]
    have s1 : ∫ t in (0 : ℝ)..T, c * (t * h t - t * g t) = c * (H1 - G1) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1h i1g,
        ← hH1, ← hG1]
    rw [hfun, intervalIntegral.integral_sub (i2h.sub i2g) ((i1h.sub i1g).const_mul c), s2, s1]
  have e2 : ∫ t in (0 : ℝ)..T, (t - c) * (h t - g t) = (H1 - G1) - c * (H0 - G0) := by
    have hfun : (fun t : ℝ ↦ (t - c) * (h t - g t)) =
        fun t ↦ (t * h t - t * g t) - c * (h t - g t) := by
      funext t
      ring
    have s2 : ∫ t in (0 : ℝ)..T, (t * h t - t * g t) = H1 - G1 := by
      rw [intervalIntegral.integral_sub i1h i1g, ← hH1, ← hG1]
    have s1 : ∫ t in (0 : ℝ)..T, c * (h t - g t) = c * (H0 - G0) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ih ig, ← hH0, ← hG0]
    rw [hfun, intervalIntegral.integral_sub (i1h.sub i1g) ((ih.sub ig).const_mul c), s2, s1]
  have p1 : 0 ≤ ∫ t in (0 : ℝ)..T, t * ((t - c) * (h t - g t)) :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ mul_nonneg ht.1 (hcross t ht)
  have p2 : 0 ≤ ∫ t in (0 : ℝ)..T, (t - c) * (h t - g t) :=
    intervalIntegral.integral_nonneg hT.le hcross
  rw [e1, hGH1, sub_self, mul_zero, sub_zero] at p1
  rw [e2, hGH1, sub_self, zero_sub] at p2
  have h21 : G2 ≤ H2 := by linarith
  -- `H0 ≤ G0`, in the two cases of `c`
  have h00 : H0 ≤ G0 := by
    rcases hc.lt_or_eq with hcpos | hc0
    · by_contra hlt
      have hpos : 0 < H0 - G0 := by linarith [not_le.mp hlt]
      nlinarith [mul_pos hcpos hpos]
    · -- `c = 0`: `t (h - g) ≥ 0` with integral zero
      have hcross0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ t * (h t - g t) := fun t ht ↦ by
        have := hcross t ht
        rwa [← hc0, sub_zero] at this
      by_contra hlt
      have hpos : 0 < ∫ t in (0 : ℝ)..T, (h t - g t) := by
        rw [intervalIntegral.integral_sub ih ig, ← hH0, ← hG0]
        linarith [not_le.mp hlt]
      have hI : uIoc (0 : ℝ) T = Ioc 0 T := uIoc_of_le hT.le
      have hd_ae : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) T)] fun t ↦ h t - g t := by
        rw [hI]
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
        have h1 := hcross0 t ⟨ht.1.le, ht.2⟩
        exact nonneg_of_mul_nonneg_right h1 ht.1
      have hφ_ae : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) T)] fun t ↦ t * (h t - g t) := by
        rw [hI]
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
        exact hcross0 t ⟨ht.1.le, ht.2⟩
      have iφ : IntervalIntegrable (fun t : ℝ ↦ t * (h t - g t)) volume 0 T :=
        ii_of_contOn hT.le (hid.mul (hh.sub hg))
      have hsupp := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hd_ae
        (ih.sub ig)).mp hpos
      have hsub : Function.support (fun t ↦ h t - g t) ∩ Ioc 0 T ⊆
          Function.support (fun t ↦ t * (h t - g t)) ∩ Ioc 0 T := by
        rintro t ⟨ht1, ht2⟩
        refine ⟨?_, ht2⟩
        rw [Function.mem_support] at ht1 ⊢
        exact mul_ne_zero ht2.1.ne' ht1
      have hφpos : 0 < ∫ t in (0 : ℝ)..T, t * (h t - g t) :=
        (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hφ_ae iφ).mpr
          ⟨hT, lt_of_lt_of_le hsupp.2 (measure_mono hsub)⟩
      have hφ0 : ∫ t in (0 : ℝ)..T, t * (h t - g t) = 0 := by
        have hfun : (fun t : ℝ ↦ t * (h t - g t)) = fun t ↦ t * h t - t * g t := by
          funext t
          ring
        rw [hfun, intervalIntegral.integral_sub i1h i1g, ← hH1, ← hG1, hGH1, sub_self]
      linarith
  rw [← hG2, ← hH0, ← hH2, ← hG0]
  calc G2 * H0 ≤ H2 * H0 := mul_le_mul_of_nonneg_right h21 hH0nn
    _ ≤ H2 * G0 := mul_le_mul_of_nonneg_left h00 hH2nn

/-! ### One crossing of the density with its mirror image -/

section Crossing

variable {Ψ μ : ℝ → ℝ}

/-- For a convex `μ` on `(0, ∞)`: the symmetric sum grows with the half-width. -/
lemma convex_sym_sum_le (hμx : ConvexOn ℝ (Ioi (0 : ℝ)) μ) {c x x' : ℝ}
    (hx : |x| ≤ |x'|) (hpos : |x'| < c) :
    μ (c + x) + μ (c - x) ≤ μ (c + x') + μ (c - x') := by
  by_cases hx' : x' = 0
  · have hx0 : x = 0 := by
      rw [hx', abs_zero] at hx
      exact abs_eq_zero.mp (le_antisymm hx (abs_nonneg x))
    rw [hx0, hx']
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = x / x' := ⟨_, rfl⟩
    have hxθ : x = θ * x' := by rw [hθ, div_mul_cancel₀ _ hx']
    have hθabs : |θ| ≤ 1 := by
      rw [hθ, abs_div]
      exact div_le_one_of_le₀ hx (abs_nonneg _)
    have hθ1 := (abs_le.mp hθabs).1
    have hθ2 := (abs_le.mp hθabs).2
    have hp1 : (0 : ℝ) < c + x' := by
      have := neg_abs_le x'
      linarith
    have hp2 : (0 : ℝ) < c - x' := by
      have := le_abs_self x'
      linarith
    have h1 := hμx.2 (mem_Ioi.mpr hp1) (mem_Ioi.mpr hp2)
      (by linarith : (0 : ℝ) ≤ (1 + θ) / 2) (by linarith : (0 : ℝ) ≤ (1 - θ) / 2) (by ring)
    have h2 := hμx.2 (mem_Ioi.mpr hp1) (mem_Ioi.mpr hp2)
      (by linarith : (0 : ℝ) ≤ (1 - θ) / 2) (by linarith : (0 : ℝ) ≤ (1 + θ) / 2) (by ring)
    have e1 : ((1 + θ) / 2) • (c + x') + ((1 - θ) / 2) • (c - x') = c + x := by
      simp only [smul_eq_mul]
      rw [hxθ]
      ring
    have e2 : ((1 - θ) / 2) • (c + x') + ((1 + θ) / 2) • (c - x') = c - x := by
      simp only [smul_eq_mul]
      rw [hxθ]
      ring
    rw [e1] at h1
    rw [e2] at h2
    simp only [smul_eq_mul] at h1 h2
    linarith

/-- The mean of `μ` between the two points `1 - (m + t)²` and `1 - (m - t)²`. -/
def avgMu (μ : ℝ → ℝ) (m t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, μ (1 - (m + t) ^ 2 + s * (4 * m * t))

/-- The points of the two symmetric forms are positive. -/
lemma sym_arg_pos {c h s : ℝ} (hh : 0 ≤ h) (hch : h < c) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < c + h * (2 * s - 1) ∧ 0 < c - h * (2 * s - 1) := by
  have h1 : 0 ≤ h * s := mul_nonneg hh hs.1
  have h2 : 0 ≤ h * (1 - s) := mul_nonneg hh (by linarith [hs.2])
  constructor <;> nlinarith

/-- The mean does not decrease in `t`. -/
lemma avgMu_mono (hμc : ContinuousOn μ (Ioi 0)) (hμa : AntitoneOn μ (Ioi 0))
    (hμx : ConvexOn ℝ (Ioi 0) μ) {m t t' : ℝ} (hm0 : 0 ≤ m) (ht : 0 < t) (htt : t ≤ t')
    (ht' : t' < 1 - m) : avgMu μ m t ≤ avgMu μ m t' := by
  -- centres and half-widths
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 - m ^ 2 - t ^ 2 := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = 2 * m * t := ⟨_, rfl⟩
  obtain ⟨c', hcdef'⟩ : ∃ c' : ℝ, c' = 1 - m ^ 2 - t' ^ 2 := ⟨_, rfl⟩
  obtain ⟨h', hhdef'⟩ : ∃ h' : ℝ, h' = 2 * m * t' := ⟨_, rfl⟩
  have ht'0 : 0 < t' := lt_of_lt_of_le ht htt
  have hh0 : 0 ≤ h := by rw [hhdef]; positivity
  have hh'0 : 0 ≤ h' := by rw [hhdef']; positivity
  have hhh : h ≤ h' := by
    rw [hhdef, hhdef']
    exact mul_le_mul_of_nonneg_left htt (by positivity)
  have hcc : c' ≤ c := by
    rw [hcdef, hcdef']
    nlinarith
  have hch' : h' < c' := by
    rw [hhdef', hcdef']
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (m + t'))
      (by linarith : (0 : ℝ) < 1 + (m + t'))]
  have hch : h < c := by
    rw [hhdef, hcdef]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (m + t)) (by linarith : (0 : ℝ) < 1 + (m + t))]
  -- the two integrands in the symmetric form
  have key : ∀ (cc hh : ℝ), 0 ≤ hh → hh < cc →
      (ContinuousOn (fun s : ℝ ↦ μ (cc + hh * (2 * s - 1))) (Icc 0 1) ∧
        ContinuousOn (fun s : ℝ ↦ μ (cc - hh * (2 * s - 1))) (Icc 0 1)) := by
    intro cc hh hh0' hlt
    constructor
    · refine hμc.comp (by fun_prop) fun s hs ↦ ?_
      exact mem_Ioi.mpr (sym_arg_pos hh0' hlt hs).1
    · refine hμc.comp (by fun_prop) fun s hs ↦ ?_
      exact mem_Ioi.mpr (sym_arg_pos hh0' hlt hs).2
  have sym : ∀ (cc hh : ℝ), 0 ≤ hh → hh < cc →
      2 * (∫ s in (0 : ℝ)..1, μ (cc + hh * (2 * s - 1))) =
        ∫ s in (0 : ℝ)..1, (μ (cc + hh * (2 * s - 1)) + μ (cc - hh * (2 * s - 1))) := by
    intro cc hh hh0' hlt
    obtain ⟨k1, k2⟩ := key cc hh hh0' hlt
    have hrefl : ∫ s in (0 : ℝ)..1, μ (cc - hh * (2 * s - 1)) =
        ∫ s in (0 : ℝ)..1, μ (cc + hh * (2 * s - 1)) := by
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun s : ℝ ↦ μ (cc + hh * (2 * s - 1))) (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_self, sub_zero] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have e : cc + hh * (2 * (1 - s) - 1) = cc - hh * (2 * s - 1) := by ring
      change μ (cc - hh * (2 * s - 1)) = μ (cc + hh * (2 * (1 - s) - 1))
      rw [e]
    rw [intervalIntegral.integral_add (ii_of_contOn zero_le_one k1) (ii_of_contOn zero_le_one k2),
      hrefl]
    ring
  have ea : ∀ (tt : ℝ), avgMu μ m tt =
      ∫ s in (0 : ℝ)..1, μ ((1 - m ^ 2 - tt ^ 2) + (2 * m * tt) * (2 * s - 1)) := by
    intro tt
    unfold avgMu
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have e : 1 - (m + tt) ^ 2 + s * (4 * m * tt) =
        (1 - m ^ 2 - tt ^ 2) + (2 * m * tt) * (2 * s - 1) := by ring
    change μ (1 - (m + tt) ^ 2 + s * (4 * m * tt)) =
      μ ((1 - m ^ 2 - tt ^ 2) + (2 * m * tt) * (2 * s - 1))
    rw [e]
  rw [ea t, ea t', ← hcdef, ← hhdef, ← hcdef', ← hhdef']
  have h2 : 2 * (∫ s in (0 : ℝ)..1, μ (c + h * (2 * s - 1))) ≤
      2 * (∫ s in (0 : ℝ)..1, μ (c' + h' * (2 * s - 1))) := by
    rw [sym c h hh0 hch, sym c' h' hh'0 hch']
    obtain ⟨k1, k2⟩ := key c h hh0 hch
    obtain ⟨k1', k2'⟩ := key c' h' hh'0 hch'
    refine intervalIntegral.integral_mono_on zero_le_one
      (ii_of_contOn zero_le_one (k1.add k2)) (ii_of_contOn zero_le_one (k1'.add k2'))
      fun s hs ↦ ?_
    -- pointwise: widen at the centre `c`, then lower the centre to `c'`
    have habs : |h * (2 * s - 1)| ≤ |h' * (2 * s - 1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hh0, abs_of_nonneg hh'0]
      exact mul_le_mul_of_nonneg_right hhh (abs_nonneg _)
    have hs1 : |2 * s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hlt : |h' * (2 * s - 1)| < c := by
      rw [abs_mul, abs_of_nonneg hh'0]
      have : h' * |2 * s - 1| ≤ h' := by
        simpa using mul_le_mul_of_nonneg_left hs1 hh'0
      linarith
    have hstep1 := convex_sym_sum_le hμx habs hlt
    obtain ⟨q1, q2⟩ := sym_arg_pos hh'0 hch' hs
    have hstep2 : μ (c + h' * (2 * s - 1)) ≤ μ (c' + h' * (2 * s - 1)) :=
      hμa (mem_Ioi.mpr q1) (mem_Ioi.mpr (by linarith)) (by linarith)
    have hstep3 : μ (c - h' * (2 * s - 1)) ≤ μ (c' - h' * (2 * s - 1)) :=
      hμa (mem_Ioi.mpr q2) (mem_Ioi.mpr (by linarith)) (by linarith)
    change μ (c + h * (2 * s - 1)) + μ (c - h * (2 * s - 1)) ≤
      μ (c' + h' * (2 * s - 1)) + μ (c' - h' * (2 * s - 1))
    linarith
  linarith

/-- The ratio of `Ψ` at the two points is the exponential of the mean. -/
lemma Psi_ratio (hΨpos : ∀ v, 0 < v → 0 < Ψ v)
    (hΨd : ∀ v, 0 < v → HasDerivAt Ψ (μ v * Ψ v) v) (hμc : ContinuousOn μ (Ioi 0))
    {m t : ℝ} (hm0 : 0 ≤ m) (ht : 0 < t) (ht1 : t < 1 - m) :
    Ψ (1 - (m - t) ^ 2) = Ψ (1 - (m + t) ^ 2) * Real.exp (4 * m * t * avgMu μ m t) := by
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = 1 - (m + t) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 4 * m * t := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [hadef]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (m + t)) (by linarith : (0 : ℝ) < 1 + (m + t))]
  have hb : 0 ≤ b := by rw [hbdef]; positivity
  have hab : a + 1 * b = 1 - (m - t) ^ 2 := by rw [hadef, hbdef]; ring
  have hpos : ∀ s ∈ uIcc (0 : ℝ) 1, 0 < a + s * b := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have := mul_nonneg hs.1 hb
    linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (Ψ (a + s * b))) (μ (a + s * b) * b) s := by
    intro s hs
    have hin : HasDerivAt (fun s : ℝ ↦ a + s * b) b s := by
      simpa using ((hasDerivAt_id s).mul_const b).const_add a
    have hΨc : HasDerivAt (fun s : ℝ ↦ Ψ (a + s * b)) (μ (a + s * b) * Ψ (a + s * b) * b) s :=
      (hΨd _ (hpos s hs)).comp s hin
    have hlog := hΨc.log (hΨpos _ (hpos s hs)).ne'
    have e : μ (a + s * b) * Ψ (a + s * b) * b / Ψ (a + s * b) = μ (a + s * b) * b := by
      field_simp [(hΨpos _ (hpos s hs)).ne']
    rw [e] at hlog
    exact hlog
  have hcont : ContinuousOn (fun s : ℝ ↦ μ (a + s * b) * b) (Icc 0 1) := by
    refine ContinuousOn.mul (hμc.comp (by fun_prop) fun s hs ↦ ?_) continuousOn_const
    exact mem_Ioi.mpr (hpos s (by rwa [uIcc_of_le zero_le_one]))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ii_of_contOn zero_le_one hcont)
  have hint : ∫ s in (0 : ℝ)..1, μ (a + s * b) * b = b * avgMu μ m t := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
    unfold avgMu
    rw [← hadef, ← hbdef]
  rw [hint] at hftc
  simp only [zero_mul, add_zero] at hftc
  rw [hab] at hftc
  have hΨa := hΨpos a ha
  have hΨb : 0 < Ψ (1 - (m - t) ^ 2) := by
    rw [← hab]
    exact hΨpos _ (hpos 1 (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩))
  have hlogeq : Real.log (Ψ (1 - (m - t) ^ 2)) = Real.log (Ψ a) + b * avgMu μ m t := by linarith
  rw [← hadef, ← hbdef, ← Real.exp_log hΨb, hlogeq, Real.exp_add, Real.exp_log hΨa]

/-- **SC2, ONE CROSSING.** For `0 ≤ κ` and `m ∈ [0, 1)` there is `c ≥ 0` such that the mirror
image `f (m - t)` is below `f (m + t)` for `t < c` and above it for `t > c`, on `[0, 2]`, where
`f u = exp (κ u) Ψ (1 - u²)`. -/
theorem single_crossing (hΨ0 : ∀ v, v ≤ 0 → Ψ v = 0) (hΨpos : ∀ v, 0 < v → 0 < Ψ v)
    (hΨd : ∀ v, 0 < v → HasDerivAt Ψ (μ v * Ψ v) v) (hμc : ContinuousOn μ (Ioi 0))
    (hμa : AntitoneOn μ (Ioi 0)) (hμx : ConvexOn ℝ (Ioi 0) μ)
    {κ m : ℝ} (hm0 : 0 ≤ m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Icc (0 : ℝ) 2,
      0 ≤ (t - c) * (Real.exp (κ * (m - t)) * Ψ (1 - (m - t) ^ 2) -
        Real.exp (κ * (m + t)) * Ψ (1 - (m + t) ^ 2)) := by
  classical
  -- the set of `t` where the upper side is the larger
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {t | 0 < t ∧ t < 1 - m ∧ 2 * m * avgMu μ m t ≤ κ} :=
    ⟨_, rfl⟩
  have hSdown : ∀ {t t' : ℝ}, t' ∈ S → 0 < t → t ≤ t' → t ∈ S := by
    intro t t' ht' ht htt
    rw [hSdef] at ht' ⊢
    obtain ⟨h1, h2, h3⟩ := ht'
    refine ⟨ht, lt_of_le_of_lt htt h2, ?_⟩
    have hmono := avgMu_mono hμc hμa hμx hm0 ht htt h2
    nlinarith [mul_le_mul_of_nonneg_left hmono (by linarith : (0 : ℝ) ≤ 2 * m)]
  have hSbdd : BddAbove S := ⟨1 - m, fun t ht ↦ by rw [hSdef] at ht; exact ht.2.1.le⟩
  -- the sign of the difference at an interior `t`
  have hsign : ∀ {t : ℝ}, 0 < t → t < 1 - m →
      (2 * m * avgMu μ m t ≤ κ →
        Real.exp (κ * (m - t)) * Ψ (1 - (m - t) ^ 2) -
          Real.exp (κ * (m + t)) * Ψ (1 - (m + t) ^ 2) ≤ 0) ∧
      (κ ≤ 2 * m * avgMu μ m t →
        0 ≤ Real.exp (κ * (m - t)) * Ψ (1 - (m - t) ^ 2) -
          Real.exp (κ * (m + t)) * Ψ (1 - (m + t) ^ 2)) := by
    intro t ht ht1
    have hratio := Psi_ratio hΨpos hΨd hμc hm0 ht ht1
    have hΨp : 0 < Ψ (1 - (m + t) ^ 2) := by
      refine hΨpos _ ?_
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (m + t))
        (by linarith : (0 : ℝ) < 1 + (m + t))]
    have hfac : Real.exp (κ * (m - t)) * Ψ (1 - (m - t) ^ 2) -
        Real.exp (κ * (m + t)) * Ψ (1 - (m + t) ^ 2) =
        Ψ (1 - (m + t) ^ 2) * (Real.exp (κ * (m - t) + 4 * m * t * avgMu μ m t) -
          Real.exp (κ * (m + t))) := by
      rw [hratio, Real.exp_add]
      ring
    rw [hfac]
    constructor
    · intro hle
      have hexp : Real.exp (κ * (m - t) + 4 * m * t * avgMu μ m t) ≤ Real.exp (κ * (m + t)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * t)]
      exact mul_nonpos_of_nonneg_of_nonpos hΨp.le (by linarith)
    · intro hle
      have hexp : Real.exp (κ * (m + t)) ≤ Real.exp (κ * (m - t) + 4 * m * t * avgMu μ m t) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * t)]
      exact mul_nonneg hΨp.le (by linarith)
  -- the value beyond `1 - m`
  have hfar : ∀ {t : ℝ}, 1 - m ≤ t → t ≤ 2 →
      0 ≤ Real.exp (κ * (m - t)) * Ψ (1 - (m - t) ^ 2) -
        Real.exp (κ * (m + t)) * Ψ (1 - (m + t) ^ 2) := by
    intro t ht _
    have hz : Ψ (1 - (m + t) ^ 2) = 0 := by
      refine hΨ0 _ ?_
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (m + t) - 1)
        (by linarith : (0 : ℝ) ≤ (m + t) + 1)]
    rw [hz, mul_zero, sub_zero]
    have hΨnn : 0 ≤ Ψ (1 - (m - t) ^ 2) := by
      by_cases hv : 0 < 1 - (m - t) ^ 2
      · exact (hΨpos _ hv).le
      · exact le_of_eq (hΨ0 _ (not_lt.mp hv)).symm
    exact mul_nonneg (Real.exp_pos _).le hΨnn
  by_cases hSne : S.Nonempty
  · refine ⟨sSup S, ?_, fun t ht ↦ ?_⟩
    · obtain ⟨t₀, ht₀⟩ := hSne
      have h0 : 0 < t₀ := by rw [hSdef] at ht₀; exact ht₀.1
      exact le_trans h0.le (le_csSup hSbdd ht₀)
    · have hcle : sSup S ≤ 1 - m := csSup_le hSne fun t ht ↦ by rw [hSdef] at ht; exact ht.2.1.le
      rcases lt_trichotomy t (sSup S) with hlt | heq | hgt
      · -- below the crossing
        rcases ht.1.lt_or_eq with htpos | ht0
        · obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup hSne hlt
          have htS : t ∈ S := hSdown ht'S htpos htt'.le
          have htS' := htS
          rw [hSdef] at htS'
          have := (hsign htpos htS'.2.1).1 htS'.2.2
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) this
        · rw [← ht0]
          simp
      · rw [heq, sub_self, zero_mul]
      · -- above the crossing
        by_cases ht1 : t < 1 - m
        · have htpos : 0 < t := lt_of_le_of_lt (le_trans (by
              obtain ⟨t₀, ht₀⟩ := hSne
              have h0 : 0 < t₀ := by rw [hSdef] at ht₀; exact ht₀.1
              exact le_trans h0.le (le_csSup hSbdd ht₀) : (0 : ℝ) ≤ sSup S) le_rfl) hgt
          have hnotS : t ∉ S := fun hmem ↦ absurd (le_csSup hSbdd hmem) (not_le.mpr hgt)
          have hgtκ : κ ≤ 2 * m * avgMu μ m t := by
            by_contra hcon
            exact hnotS (by rw [hSdef]; exact ⟨htpos, ht1, (not_le.mp hcon).le⟩)
          exact mul_nonneg (by linarith) ((hsign htpos ht1).2 hgtκ)
        · exact mul_nonneg (by linarith) (hfar (not_lt.mp ht1) ht.2)
  · -- the set is empty: the mirror image is the larger at every `t > 0`
    refine ⟨0, le_rfl, fun t ht ↦ ?_⟩
    rw [sub_zero]
    rcases ht.1.lt_or_eq with htpos | ht0
    · by_cases ht1 : t < 1 - m
      · have hgtκ : κ ≤ 2 * m * avgMu μ m t := by
          by_contra hcon
          exact hSne ⟨t, by rw [hSdef]; exact ⟨htpos, ht1, (not_le.mp hcon).le⟩⟩
        exact mul_nonneg htpos.le ((hsign htpos ht1).2 hgtκ)
      · exact mul_nonneg htpos.le (hfar (not_lt.mp ht1) ht.2)
    · rw [← ht0, zero_mul]

/-! ### The comparison of the second moments about the mean -/

/-- **SC3.** For the density `f u = exp (κ u) Ψ (1 - u²)` with mean `m ∈ [0, 1]`: the second
moment about `m` on the right of `m`, times the mass on the left, is at most the second moment on
the left times the mass on the right. -/
theorem second_moment_comparison (hΨc : Continuous Ψ) (hΨ0 : ∀ v, v ≤ 0 → Ψ v = 0)
    (hΨpos : ∀ v, 0 < v → 0 < Ψ v) (hΨd : ∀ v, 0 < v → HasDerivAt Ψ (μ v * Ψ v) v)
    (hμc : ContinuousOn μ (Ioi 0)) (hμa : AntitoneOn μ (Ioi 0)) (hμx : ConvexOn ℝ (Ioi 0) μ)
    {κ m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hmean : ∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (κ * u) * Ψ (1 - u ^ 2)) = 0) :
    (∫ u in m..1, (u - m) ^ 2 * (Real.exp (κ * u) * Ψ (1 - u ^ 2))) *
        (∫ u in (-1 : ℝ)..m, Real.exp (κ * u) * Ψ (1 - u ^ 2)) ≤
      (∫ u in (-1 : ℝ)..m, (u - m) ^ 2 * (Real.exp (κ * u) * Ψ (1 - u ^ 2))) *
        (∫ u in m..1, Real.exp (κ * u) * Ψ (1 - u ^ 2)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u ↦ Real.exp (κ * u) * Ψ (1 - u ^ 2) := ⟨_, rfl⟩
  have hfu : ∀ u, f u = Real.exp (κ * u) * Ψ (1 - u ^ 2) := fun u ↦ by rw [hf]
  have hfc : Continuous f := by
    rw [hf]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hΨc.comp (continuous_const.sub (continuous_id.pow 2)))
  have hf_hi : ∀ u, 1 ≤ u → f u = 0 := fun u hu ↦ by
    rw [hfu, hΨ0 (1 - u ^ 2) (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : (0 : ℝ) ≤ u + 1)]), mul_zero]
  have hf_lo : ∀ u, u ≤ -1 → f u = 0 := fun u hu ↦ by
    rw [hfu, hΨ0 (1 - u ^ 2) (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - u) (by linarith : (0 : ℝ) ≤ 1 - u)]),
      mul_zero]
  have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ by
    rw [hfu]
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hv : 0 < 1 - u ^ 2
    · exact (hΨpos _ hv).le
    · exact le_of_eq (hΨ0 _ (not_lt.mp hv)).symm
  -- the moments in the variable `t`, on both sides of `m`
  have key : ∀ j : ℕ,
      (∫ t in (0 : ℝ)..2, t ^ j * f (m + t)) = ∫ u in m..1, (u - m) ^ j * f u ∧
      (∫ t in (0 : ℝ)..2, t ^ j * f (m - t)) = ∫ u in (-1 : ℝ)..m, (m - u) ^ j * f u := by
    intro j
    constructor
    · have hc : Continuous fun u : ℝ ↦ (u - m) ^ j * f u :=
        ((continuous_id.sub continuous_const).pow j).mul hfc
      have h1 : (∫ t in (0 : ℝ)..2, (m + t - m) ^ j * f (m + t)) =
          ∫ u in m + 0..m + 2, (u - m) ^ j * f u :=
        intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ (u - m) ^ j * f u) m
      have h2 : (∫ t in (0 : ℝ)..2, t ^ j * f (m + t)) =
          ∫ t in (0 : ℝ)..2, (m + t - m) ^ j * f (m + t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [add_sub_cancel_left]
      have hz : ∫ u in (1 : ℝ)..m + 2, (u - m) ^ j * f u = 0 := by
        have h0 : ∀ u ∈ uIcc (1 : ℝ) (m + 2), (u - m) ^ j * f u = (0 : ℝ) := fun u hu ↦ by
          rw [uIcc_of_le (by linarith)] at hu
          rw [hf_hi u hu.1, mul_zero]
        calc ∫ u in (1 : ℝ)..m + 2, (u - m) ^ j * f u = ∫ _u in (1 : ℝ)..m + 2, (0 : ℝ) :=
              intervalIntegral.integral_congr h0
          _ = 0 := intervalIntegral.integral_zero
      rw [h2, h1, add_zero, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable m 1) (hc.intervalIntegrable 1 (m + 2)), hz, add_zero]
    · have hc : Continuous fun u : ℝ ↦ (m - u) ^ j * f u :=
        ((continuous_const.sub continuous_id).pow j).mul hfc
      have h1 : (∫ t in (0 : ℝ)..2, (m - (m - t)) ^ j * f (m - t)) =
          ∫ u in m - 2..m - 0, (m - u) ^ j * f u :=
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (m - u) ^ j * f u) m
      have h2 : (∫ t in (0 : ℝ)..2, t ^ j * f (m - t)) =
          ∫ t in (0 : ℝ)..2, (m - (m - t)) ^ j * f (m - t) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [sub_sub_cancel]
      have hz : ∫ u in m - 2..(-1 : ℝ), (m - u) ^ j * f u = 0 := by
        have h0 : ∀ u ∈ uIcc (m - 2) (-1 : ℝ), (m - u) ^ j * f u = (0 : ℝ) := fun u hu ↦ by
          rw [uIcc_of_le (by linarith)] at hu
          rw [hf_lo u hu.2, mul_zero]
        calc ∫ u in m - 2..(-1 : ℝ), (m - u) ^ j * f u = ∫ _u in m - 2..(-1 : ℝ), (0 : ℝ) :=
              intervalIntegral.integral_congr h0
          _ = 0 := intervalIntegral.integral_zero
      rw [h2, h1, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (m - 2) (-1)) (hc.intervalIntegrable (-1) m), hz, zero_add]
  -- the mean, in the variable `t`
  have hcm : Continuous fun u : ℝ ↦ (u - m) * f u := (continuous_id.sub continuous_const).mul hfc
  have hmean' : ∫ u in (-1 : ℝ)..1, (u - m) * f u = 0 := by
    rw [hf]
    exact hmean
  have hsplit : (∫ u in (-1 : ℝ)..m, (u - m) * f u) + ∫ u in m..1, (u - m) * f u =
      ∫ u in (-1 : ℝ)..1, (u - m) * f u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcm.intervalIntegrable (-1) m) (hcm.intervalIntegrable m 1)
  have hneg : ∫ u in (-1 : ℝ)..m, (m - u) * f u = -∫ u in (-1 : ℝ)..m, (u - m) * f u := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      change (m - u) * f u = -((u - m) * f u)
      ring
  have k1 := key 1
  simp only [pow_one] at k1
  have hmeanT : ∫ t in (0 : ℝ)..2, t * f (m + t) = ∫ t in (0 : ℝ)..2, t * f (m - t) := by
    rw [k1.1, k1.2, hneg]
    linarith
  -- one crossing, and the comparison of the moments
  obtain ⟨c, hc0, hcross⟩ := single_crossing (κ := κ) hΨ0 hΨpos hΨd hμc hμa hμx hm0
  have hcross' : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ (t - c) * (f (m - t) - f (m + t)) := fun t ht ↦ by
    rw [hfu (m - t), hfu (m + t)]
    exact hcross t ht
  have hsc : (∫ t in (0 : ℝ)..2, t ^ 2 * f (m + t)) * (∫ t in (0 : ℝ)..2, f (m - t)) ≤
      (∫ t in (0 : ℝ)..2, t ^ 2 * f (m - t)) * (∫ t in (0 : ℝ)..2, f (m + t)) :=
    sc_moments (g := fun t ↦ f (m + t)) (h := fun t ↦ f (m - t)) two_pos hc0
      (hfc.comp (continuous_const.add continuous_id)).continuousOn
      (hfc.comp (continuous_const.sub continuous_id)).continuousOn
      (fun t _ ↦ hf_nn _) hcross' hmeanT
  have k0 := key 0
  simp only [pow_zero, one_mul] at k0
  have k2 := key 2
  rw [k2.1, k2.2, k0.1, k0.2] at hsc
  have hsq : ∫ u in (-1 : ℝ)..m, (m - u) ^ 2 * f u = ∫ u in (-1 : ℝ)..m, (u - m) ^ 2 * f u :=
    intervalIntegral.integral_congr fun u _ ↦ by
      ring
  rw [hsq] at hsc
  subst hf
  exact hsc

end Crossing

/-! ### Along the axis the mean absolute deviation does not increase -/

section Mono

variable {w : ℝ → ℝ}

/-- The tilted moment of order `j` on `[a, b]`. -/
def tJ (w : ℝ → ℝ) (j : ℕ) (a b κ : ℝ) : ℝ :=
  ∫ u in a..b, u ^ j * (Real.exp (κ * u) * w u)

lemma tE_cont (hw : Continuous w) (κ : ℝ) : Continuous fun u : ℝ ↦ Real.exp (κ * u) * w u :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw

lemma tJ_cont (hw : Continuous w) (j : ℕ) (κ : ℝ) :
    Continuous fun u : ℝ ↦ u ^ j * (Real.exp (κ * u) * w u) :=
  (continuous_id.pow j).mul (tE_cont hw κ)

/-- The derivative of a tilted moment in the tilt is the next moment. -/
lemma hasDerivAt_tJ (hw : Continuous w) (j : ℕ) (a b κ₀ : ℝ) :
    HasDerivAt (fun κ : ℝ ↦ tJ w j a b κ) (tJ w (j + 1) a b κ₀) κ₀ := by
  have hcb : Continuous fun u : ℝ ↦ |u| ^ (j + 1) * (Real.exp ((|κ₀| + 1) * |u|) * |w u|) :=
    (continuous_abs.pow (j + 1)).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (continuous_abs.comp hw))
  have hbound : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ uIoc a b → ∀ x ∈ Metric.ball κ₀ 1,
      ‖u ^ (j + 1) * (Real.exp (x * u) * w u)‖ ≤
        |u| ^ (j + 1) * (Real.exp ((|κ₀| + 1) * |u|) * |w u|) := by
    refine Filter.Eventually.of_forall fun u _ x hx ↦ ?_
    have hx' : |x - κ₀| < 1 := by
      rwa [Metric.mem_ball, Real.dist_eq] at hx
    have hxabs : |x| ≤ |κ₀| + 1 := by
      have h1 : |x| ≤ |x - κ₀| + |κ₀| := by
        have := abs_add_le (x - κ₀) κ₀
        simpa using this
      linarith
    have hexp : x * u ≤ (|κ₀| + 1) * |u| := by
      have h1 : x * u ≤ |x * u| := le_abs_self _
      have h2 : |x * u| = |x| * |u| := abs_mul x u
      have h3 : |x| * |u| ≤ (|κ₀| + 1) * |u| := mul_le_mul_of_nonneg_right hxabs (abs_nonneg u)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (x * u) ≤ Real.exp ((|κ₀| + 1) * |u|) := Real.exp_le_exp.mpr hexp
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (pow_nonneg (abs_nonneg u) _)
  have hdiff : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ uIoc a b → ∀ x ∈ Metric.ball κ₀ 1,
      HasDerivAt (fun x : ℝ ↦ u ^ j * (Real.exp (x * u) * w u))
        (u ^ (j + 1) * (Real.exp (x * u) * w u)) x := by
    refine Filter.Eventually.of_forall fun u _ x _ ↦ ?_
    have h0 : HasDerivAt (fun y : ℝ ↦ y * u) u x := hasDerivAt_mul_const u
    have h := ((h0.exp).mul_const (w u)).const_mul (u ^ j)
    convert h using 1
    ring
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℝ) (u : ℝ) ↦ u ^ j * (Real.exp (x * u) * w u))
    (F' := fun (x : ℝ) (u : ℝ) ↦ u ^ (j + 1) * (Real.exp (x * u) * w u))
    (x₀ := κ₀) (s := Metric.ball κ₀ 1) (a := a) (b := b)
    (bound := fun u ↦ |u| ^ (j + 1) * (Real.exp ((|κ₀| + 1) * |u|) * |w u|))
    (μ := volume)
    (Metric.ball_mem_nhds κ₀ one_pos)
    (Filter.Eventually.of_forall fun x ↦ (tJ_cont hw j x).aestronglyMeasurable)
    ((tJ_cont hw j κ₀).intervalIntegrable _ _)
    (tJ_cont hw (j + 1) κ₀).aestronglyMeasurable
    hbound (hcb.intervalIntegrable _ _) hdiff
  exact h.2

lemma hasDerivAt_tJ0 (hw : Continuous w) (a b κ : ℝ) :
    HasDerivAt (fun κ : ℝ ↦ tJ w 0 a b κ) (tJ w 1 a b κ) κ := hasDerivAt_tJ hw 0 a b κ

lemma hasDerivAt_tJ1 (hw : Continuous w) (a b κ : ℝ) :
    HasDerivAt (fun κ : ℝ ↦ tJ w 1 a b κ) (tJ w 2 a b κ) κ := hasDerivAt_tJ hw 1 a b κ

/-- A quadratic polynomial against the tilted weight. -/
lemma tJ_quad (hw : Continuous w) (a b κ a2 a1 a0 : ℝ) :
    ∫ u in a..b, (a2 * u ^ 2 + a1 * u + a0) * (Real.exp (κ * u) * w u) =
      a2 * tJ w 2 a b κ + a1 * tJ w 1 a b κ + a0 * tJ w 0 a b κ := by
  have i2 : IntervalIntegrable (fun u : ℝ ↦ a2 * (u ^ 2 * (Real.exp (κ * u) * w u))) volume a b :=
    ((tJ_cont hw 2 κ).intervalIntegrable a b).const_mul a2
  have i1 : IntervalIntegrable (fun u : ℝ ↦ a1 * (u ^ 1 * (Real.exp (κ * u) * w u))) volume a b :=
    ((tJ_cont hw 1 κ).intervalIntegrable a b).const_mul a1
  have i0 : IntervalIntegrable (fun u : ℝ ↦ a0 * (u ^ 0 * (Real.exp (κ * u) * w u))) volume a b :=
    ((tJ_cont hw 0 κ).intervalIntegrable a b).const_mul a0
  have e2 : a2 * tJ w 2 a b κ = ∫ u in a..b, a2 * (u ^ 2 * (Real.exp (κ * u) * w u)) :=
    (intervalIntegral.integral_const_mul a2 _).symm
  have e1 : a1 * tJ w 1 a b κ = ∫ u in a..b, a1 * (u ^ 1 * (Real.exp (κ * u) * w u)) :=
    (intervalIntegral.integral_const_mul a1 _).symm
  have e0 : a0 * tJ w 0 a b κ = ∫ u in a..b, a0 * (u ^ 0 * (Real.exp (κ * u) * w u)) :=
    (intervalIntegral.integral_const_mul a0 _).symm
  rw [e2, e1, e0, ← intervalIntegral.integral_add i2 i1,
    ← intervalIntegral.integral_add (i2.add i1) i0]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring

/-- The first moment about `m`, on `[a, b]`. -/
lemma tJ_lin (hw : Continuous w) (a b κ m : ℝ) :
    tJ w 1 a b κ - m * tJ w 0 a b κ = ∫ u in a..b, (u - m) * (Real.exp (κ * u) * w u) := by
  have hq := tJ_quad hw a b κ 0 1 (-m)
  rw [show tJ w 1 a b κ - m * tJ w 0 a b κ =
    0 * tJ w 2 a b κ + 1 * tJ w 1 a b κ + -m * tJ w 0 a b κ by ring, ← hq]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring

/-- The second moment about `m`, on `[a, b]`. -/
lemma tJ_sq (hw : Continuous w) (a b κ m : ℝ) :
    tJ w 2 a b κ - 2 * m * tJ w 1 a b κ + m ^ 2 * tJ w 0 a b κ =
      ∫ u in a..b, (u - m) ^ 2 * (Real.exp (κ * u) * w u) := by
  have hq := tJ_quad hw a b κ 1 (-(2 * m)) (m ^ 2)
  rw [show tJ w 2 a b κ - 2 * m * tJ w 1 a b κ + m ^ 2 * tJ w 0 a b κ =
    1 * tJ w 2 a b κ + -(2 * m) * tJ w 1 a b κ + m ^ 2 * tJ w 0 a b κ by ring, ← hq]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring

/-- The mass on `[a, b]`, without the power. -/
lemma tJ_zero (a b κ : ℝ) : tJ w 0 a b κ = ∫ u in a..b, Real.exp (κ * u) * w u := by
  unfold tJ
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [pow_zero, one_mul]

/-- Mass, first moment, second moment, mean and variance of the tilted law on `[-1, 1]`. -/
def tZ (w : ℝ → ℝ) (κ : ℝ) : ℝ := tJ w 0 (-1) 1 κ

def tN (w : ℝ → ℝ) (κ : ℝ) : ℝ := tJ w 1 (-1) 1 κ

def tM (w : ℝ → ℝ) (κ : ℝ) : ℝ := tJ w 2 (-1) 1 κ

def tm (w : ℝ → ℝ) (κ : ℝ) : ℝ := tN w κ / tZ w κ

def tV (w : ℝ → ℝ) (κ : ℝ) : ℝ := tM w κ / tZ w κ - tm w κ ^ 2

/-- `E [(u - m) ; u > c]`. -/
def tPhi (w : ℝ → ℝ) (c κ : ℝ) : ℝ :=
  (tJ w 1 c 1 κ - tm w κ * tJ w 0 c 1 κ) / tZ w κ

/-- `E [((u - m)² - V) ; u > c]`. -/
def tD (w : ℝ → ℝ) (c κ : ℝ) : ℝ :=
  (∫ u in c..1, ((u - tm w κ) ^ 2 - tV w κ) * (Real.exp (κ * u) * w u)) / tZ w κ

/-- `E (u - m)₊`. -/
def tH (w : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, max (u - tm w κ) 0 * (Real.exp (κ * u) * w u)) / tZ w κ

lemma tE_nonneg (hw0 : ∀ u, 0 ≤ w u) (κ u : ℝ) : 0 ≤ Real.exp (κ * u) * w u :=
  mul_nonneg (Real.exp_pos _).le (hw0 u)

lemma tZ_pos (hw : Continuous w) (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) :
    0 < tZ w κ := by
  unfold tZ
  rw [tJ_zero]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ((tE_cont hw κ).intervalIntegrable _ _)
    (fun u hu ↦ mul_pos (Real.exp_pos _) (hwpos u hu)) (by norm_num)

lemma hasDerivAt_tZ (hw : Continuous w) (κ : ℝ) : HasDerivAt (tZ w) (tN w κ) κ :=
  hasDerivAt_tJ0 hw (-1) 1 κ

lemma hasDerivAt_tN (hw : Continuous w) (κ : ℝ) : HasDerivAt (tN w) (tM w κ) κ :=
  hasDerivAt_tJ1 hw (-1) 1 κ

lemma tN_eq (hw : Continuous w) (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) :
    tN w κ = tm w κ * tZ w κ := by
  unfold tm
  rw [div_mul_cancel₀ _ (tZ_pos hw hwpos κ).ne']

lemma tN_le_tZ (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u) (κ : ℝ) : tN w κ ≤ tZ w κ := by
  unfold tN tZ tJ
  refine intervalIntegral.integral_mono_on (by norm_num) ((tJ_cont hw 1 κ).intervalIntegrable _ _)
    ((tJ_cont hw 0 κ).intervalIntegrable _ _) fun u hu ↦ ?_
  rw [pow_one, pow_zero]
  exact mul_le_mul_of_nonneg_right hu.2 (tE_nonneg hw0 κ u)

lemma tM_le_tZ (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u) (κ : ℝ) : tM w κ ≤ tZ w κ := by
  unfold tM tZ tJ
  refine intervalIntegral.integral_mono_on (by norm_num) ((tJ_cont hw 2 κ).intervalIntegrable _ _)
    ((tJ_cont hw 0 κ).intervalIntegrable _ _) fun u hu ↦ ?_
  rw [pow_zero]
  have h1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  exact mul_le_mul_of_nonneg_right h1 (tE_nonneg hw0 κ u)

lemma tm_le_one (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) : tm w κ ≤ 1 := by
  unfold tm
  rw [div_le_one (tZ_pos hw hwpos κ)]
  exact tN_le_tZ hw hw0 κ

/-- `V Z` is the second moment about the mean. -/
lemma tV_mul_tZ (hw : Continuous w) (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) :
    tV w κ * tZ w κ =
      ∫ u in (-1 : ℝ)..1, (u - tm w κ) ^ 2 * (Real.exp (κ * u) * w u) := by
  have hZ := tZ_pos hw hwpos κ
  have hsq := tJ_sq hw (-1) 1 κ (tm w κ)
  have hN := tN_eq hw hwpos κ
  have hM : tJ w 2 (-1) 1 κ = tM w κ := rfl
  have hN' : tJ w 1 (-1) 1 κ = tN w κ := rfl
  have hZ' : tJ w 0 (-1) 1 κ = tZ w κ := rfl
  rw [← hsq, hM, hN', hZ', hN]
  unfold tV
  rw [sub_mul, div_mul_cancel₀ _ hZ.ne']
  ring

lemma tV_nonneg (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) : 0 ≤ tV w κ := by
  have hZ := tZ_pos hw hwpos κ
  have h := tV_mul_tZ hw hwpos κ
  have hnn : 0 ≤ ∫ u in (-1 : ℝ)..1, (u - tm w κ) ^ 2 * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦
      mul_nonneg (sq_nonneg _) (tE_nonneg hw0 κ u)
  rw [← h] at hnn
  exact le_of_mul_le_mul_right (by rw [zero_mul]; exact hnn) hZ

lemma tV_le_one (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) : tV w κ ≤ 1 := by
  have hZ := tZ_pos hw hwpos κ
  have h1 : tM w κ / tZ w κ ≤ 1 := by
    rw [div_le_one hZ]
    exact tM_le_tZ hw hw0 κ
  unfold tV
  nlinarith [sq_nonneg (tm w κ)]

lemma hasDerivAt_tm (hw : Continuous w) (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (κ : ℝ) :
    HasDerivAt (tm w) (tV w κ) κ := by
  have hZ := tZ_pos hw hwpos κ
  have hZne : tZ w κ ≠ 0 := hZ.ne'
  have h := (hasDerivAt_tN hw κ).div (hasDerivAt_tZ hw κ) hZne
  have h' : HasDerivAt (tm w) ((tM w κ * tZ w κ - tN w κ * tN w κ) / tZ w κ ^ 2) κ := h
  refine h'.congr_deriv ?_
  unfold tV tm
  rw [div_pow, div_sub_div _ _ hZne (pow_ne_zero 2 hZne),
    div_eq_div_iff (pow_ne_zero 2 hZne) (mul_ne_zero hZne (pow_ne_zero 2 hZne))]
  ring

lemma tm_differentiable (hw : Continuous w) (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) :
    Differentiable ℝ (tm w) := fun κ ↦ (hasDerivAt_tm hw hwpos κ).differentiableAt

lemma tm_mono (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) : Monotone (tm w) :=
  monotone_of_deriv_nonneg (tm_differentiable hw hwpos) fun κ ↦ by
    rw [(hasDerivAt_tm hw hwpos κ).deriv]
    exact tV_nonneg hw hw0 hwpos κ

lemma tm_sub_le (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) {a b : ℝ} (hab : a ≤ b) :
    tm w b - tm w a ≤ b - a := by
  have h := image_sub_le_mul_sub_of_deriv_le (tm_differentiable hw hwpos) (C := 1)
    (fun κ ↦ by
      rw [(hasDerivAt_tm hw hwpos κ).deriv]
      exact tV_le_one hw hw0 hwpos κ) hab
  linarith

/-- The derivative of `tPhi c` in the tilt. -/
lemma hasDerivAt_tPhi (hw : Continuous w) (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) (c κ : ℝ) :
    HasDerivAt (tPhi w c) (tD w c κ) κ := by
  have hZ := tZ_pos hw hwpos κ
  have hZne : tZ w κ ≠ 0 := hZ.ne'
  have h1 := (hasDerivAt_tJ1 hw c 1 κ).sub
    ((hasDerivAt_tm hw hwpos κ).mul (hasDerivAt_tJ0 hw c 1 κ))
  have h2 := h1.div (hasDerivAt_tZ hw κ) hZne
  have h3 : HasDerivAt (tPhi w c)
      (((tJ w 2 c 1 κ - (tV w κ * tJ w 0 c 1 κ + tm w κ * tJ w 1 c 1 κ)) * tZ w κ -
        (tJ w 1 c 1 κ - tm w κ * tJ w 0 c 1 κ) * tN w κ) / tZ w κ ^ 2) κ := h2
  refine h3.congr_deriv ?_
  have hq := tJ_quad hw c 1 κ 1 (-(2 * tm w κ)) (tm w κ ^ 2 - tV w κ)
  have hint : ∫ u in c..1, ((u - tm w κ) ^ 2 - tV w κ) * (Real.exp (κ * u) * w u) =
      1 * tJ w 2 c 1 κ + -(2 * tm w κ) * tJ w 1 c 1 κ + (tm w κ ^ 2 - tV w κ) * tJ w 0 c 1 κ := by
    rw [← hq]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  unfold tD
  rw [hint, tN_eq hw hwpos κ, div_eq_div_iff (pow_ne_zero 2 hZne) hZne]
  ring

/-- `tPhi c ≤ tH` for a cut in `[-1, 1]`. -/
lemma tPhi_le_tH (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (κ : ℝ) :
    tPhi w c κ ≤ tH w κ := by
  have hZ := tZ_pos hw hwpos κ
  unfold tPhi tH
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [tJ_lin hw c 1 κ (tm w κ)]
  have hcL : Continuous fun u : ℝ ↦ (u - tm w κ) * (Real.exp (κ * u) * w u) :=
    (continuous_id.sub continuous_const).mul (tE_cont hw κ)
  have hcR : Continuous fun u : ℝ ↦ max (u - tm w κ) 0 * (Real.exp (κ * u) * w u) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul (tE_cont hw κ)
  have h2 : ∫ u in c..1, (u - tm w κ) * (Real.exp (κ * u) * w u) ≤
      ∫ u in c..1, max (u - tm w κ) 0 * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_mono_on hc.2 (hcL.intervalIntegrable _ _)
      (hcR.intervalIntegrable _ _) fun u _ ↦
        mul_le_mul_of_nonneg_right (le_max_left _ _) (tE_nonneg hw0 κ u)
  have h3 : (∫ u in (-1 : ℝ)..c, max (u - tm w κ) 0 * (Real.exp (κ * u) * w u)) +
      ∫ u in c..1, max (u - tm w κ) 0 * (Real.exp (κ * u) * w u) =
      ∫ u in (-1 : ℝ)..1, max (u - tm w κ) 0 * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcR.intervalIntegrable (-1) c) (hcR.intervalIntegrable c 1)
  have h4 : 0 ≤ ∫ u in (-1 : ℝ)..c, max (u - tm w κ) 0 * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_nonneg hc.1 fun u _ ↦
      mul_nonneg (le_max_right _ _) (tE_nonneg hw0 κ u)
  linarith

/-- `tPhi` at the mean is `tH`. -/
lemma tPhi_tm (hw : Continuous w) {κ : ℝ} (hm : tm w κ ∈ Icc (-1 : ℝ) 1) :
    tPhi w (tm w κ) κ = tH w κ := by
  unfold tPhi tH
  rw [tJ_lin hw (tm w κ) 1 κ (tm w κ)]
  congr 1
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = tm w κ := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hcR : Continuous fun u : ℝ ↦ max (u - m) 0 * (Real.exp (κ * u) * w u) :=
    ((continuous_id.sub continuous_const).max continuous_const).mul (tE_cont hw κ)
  have hsplit : (∫ u in (-1 : ℝ)..m, max (u - m) 0 * (Real.exp (κ * u) * w u)) +
      ∫ u in m..1, max (u - m) 0 * (Real.exp (κ * u) * w u) =
      ∫ u in (-1 : ℝ)..1, max (u - m) 0 * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcR.intervalIntegrable (-1) m) (hcR.intervalIntegrable m 1)
  have hleft : ∫ u in (-1 : ℝ)..m, max (u - m) 0 * (Real.exp (κ * u) * w u) = 0 := by
    have h0 : ∀ u ∈ uIcc (-1 : ℝ) m, max (u - m) 0 * (Real.exp (κ * u) * w u) = (0 : ℝ) :=
      fun u hu ↦ by
        rw [uIcc_of_le hm.1] at hu
        rw [max_eq_right (by linarith [hu.2]), zero_mul]
    calc ∫ u in (-1 : ℝ)..m, max (u - m) 0 * (Real.exp (κ * u) * w u)
        = ∫ _u in (-1 : ℝ)..m, (0 : ℝ) := intervalIntegral.integral_congr h0
      _ = 0 := intervalIntegral.integral_zero
  have hright : ∫ u in m..1, max (u - m) 0 * (Real.exp (κ * u) * w u) =
      ∫ u in m..1, (u - m) * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hm.2] at hu
      rw [max_eq_left (by linarith [hu.1])]
  rw [← hsplit, hleft, hright, zero_add]

/-- **The derivative at a cut to the right of the mean.** Under the comparison of the second
moments, `tD c κ ≤ exp κ · W · (c - m) / Z` for `m ≤ c ≤ 1`, at a tilt `κ ≥ 0` with mean
`m ≥ 0`. -/
lemma tD_le (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) {W : ℝ} (hW : ∀ u ∈ Icc (-1 : ℝ) 1, w u ≤ W)
    (HD : ∀ κ m : ℝ, 0 ≤ κ → 0 ≤ m → m ≤ 1 →
      (∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (κ * u) * w u)) = 0 →
      (∫ u in m..1, (u - m) ^ 2 * (Real.exp (κ * u) * w u)) *
          (∫ u in (-1 : ℝ)..m, Real.exp (κ * u) * w u) ≤
        (∫ u in (-1 : ℝ)..m, (u - m) ^ 2 * (Real.exp (κ * u) * w u)) *
          (∫ u in m..1, Real.exp (κ * u) * w u))
    {κ : ℝ} (hκ : 0 ≤ κ) (hm0 : 0 ≤ tm w κ) {c : ℝ} (hmc : tm w κ ≤ c) (hc1 : c ≤ 1) :
    tD w c κ ≤ Real.exp κ * W * (c - tm w κ) / tZ w κ := by
  have hZ := tZ_pos hw hwpos κ
  have hV0 := tV_nonneg hw hw0 hwpos κ
  have hV1 := tV_le_one hw hw0 hwpos κ
  have hm1 := tm_le_one hw hw0 hwpos κ
  have hVZ := tV_mul_tZ hw hwpos κ
  have hNeq := tN_eq hw hwpos κ
  unfold tD
  generalize tm w κ = m at *
  generalize tV w κ = V at *
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have hcE := tE_cont hw κ
  have hcS : Continuous fun u : ℝ ↦ (u - m) ^ 2 * (Real.exp (κ * u) * w u) :=
    ((continuous_id.sub continuous_const).pow 2).mul hcE
  have hcδ : Continuous fun u : ℝ ↦ ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u) :=
    (((continuous_id.sub continuous_const).pow 2).sub continuous_const).mul hcE
  -- the four pieces of the comparison
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ, G2 = ∫ u in m..1, (u - m) ^ 2 * (Real.exp (κ * u) * w u) :=
    ⟨_, rfl⟩
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, G0 = ∫ u in m..1, Real.exp (κ * u) * w u := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : ℝ,
      H2 = ∫ u in (-1 : ℝ)..m, (u - m) ^ 2 * (Real.exp (κ * u) * w u) := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℝ, H0 = ∫ u in (-1 : ℝ)..m, Real.exp (κ * u) * w u := ⟨_, rfl⟩
  have hmean : (∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (κ * u) * w u)) = 0 := by
    rw [← tJ_lin hw (-1) 1 κ m]
    have hN' : tJ w 1 (-1) 1 κ = tN w κ := rfl
    have hZ' : tJ w 0 (-1) 1 κ = tZ w κ := rfl
    rw [hN', hZ', hNeq]
    ring
  have hcmp : G2 * H0 ≤ H2 * G0 := by
    rw [hG2, hH0, hH2, hG0]
    exact HD κ m hκ hm0 hm1 hmean
  have hZsplit : H0 + G0 = tZ w κ := by
    rw [hH0, hG0, intervalIntegral.integral_add_adjacent_intervals
      (hcE.intervalIntegrable (-1) m) (hcE.intervalIntegrable m 1)]
    unfold tZ
    rw [tJ_zero]
  have hVsplit : H2 + G2 = V * tZ w κ := by
    rw [hH2, hG2, intervalIntegral.integral_add_adjacent_intervals
      (hcS.intervalIntegrable (-1) m) (hcS.intervalIntegrable m 1), hVZ]
  -- the integral from the mean
  have hfromm : ∫ u in m..1, ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u) = G2 - V * G0 := by
    have hfun : (fun u : ℝ ↦ ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u)) =
        fun u ↦ (u - m) ^ 2 * (Real.exp (κ * u) * w u) - V * (Real.exp (κ * u) * w u) := by
      funext u
      ring
    rw [hfun, intervalIntegral.integral_sub (hcS.intervalIntegrable m 1)
      ((hcE.intervalIntegrable m 1).const_mul V), intervalIntegral.integral_const_mul,
      ← hG2, ← hG0]
  have hneg : G2 - V * G0 ≤ 0 := by
    have h1 : (G2 - V * G0) * tZ w κ = G2 * H0 - H2 * G0 := by
      rw [← hZsplit]
      have h2 : V * (H0 + G0) = H2 + G2 := by rw [hZsplit, hVsplit]
      linear_combination (-G0) * h2
    have h3 : (G2 - V * G0) * tZ w κ ≤ 0 := by rw [h1]; linarith
    by_contra hpos
    exact absurd h3 (not_le.mpr (mul_pos (not_le.mp hpos) hZ))
  -- the integral over `[m, c]`
  have hpiece : -(Real.exp κ * W * (c - m)) ≤
      ∫ u in m..c, ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u) := by
    have hconst : ∫ _u in m..c, -(Real.exp κ * W) = -(Real.exp κ * W * (c - m)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hmc intervalIntegrable_const
      (hcδ.intervalIntegrable _ _) fun u hu ↦ ?_
    have hu1 : u ≤ 1 := le_trans hu.2 hc1
    have hum1 : -1 ≤ u := by linarith [hu.1]
    have hE0 := tE_nonneg hw0 κ u
    have hEle : Real.exp (κ * u) * w u ≤ Real.exp κ * W := by
      have he : Real.exp (κ * u) ≤ Real.exp κ :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hκ (sub_nonneg.mpr hu1)])
      calc Real.exp (κ * u) * w u ≤ Real.exp κ * w u :=
            mul_le_mul_of_nonneg_right he (hw0 u)
        _ ≤ Real.exp κ * W := mul_le_mul_of_nonneg_left (hW u ⟨hum1, hu1⟩) (Real.exp_pos _).le
    have hsq : 0 ≤ (u - m) ^ 2 * (Real.exp (κ * u) * w u) := mul_nonneg (sq_nonneg _) hE0
    have hVE : V * (Real.exp (κ * u) * w u) ≤ Real.exp κ * W := by
      calc V * (Real.exp (κ * u) * w u) ≤ 1 * (Real.exp (κ * u) * w u) :=
            mul_le_mul_of_nonneg_right hV1 hE0
        _ = Real.exp (κ * u) * w u := one_mul _
        _ ≤ Real.exp κ * W := hEle
    nlinarith
  have hadd : (∫ u in m..c, ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u)) +
      ∫ u in c..1, ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u) =
      ∫ u in m..1, ((u - m) ^ 2 - V) * (Real.exp (κ * u) * w u) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcδ.intervalIntegrable m c) (hcδ.intervalIntegrable c 1)
  rw [hfromm] at hadd
  linarith

/-- A lower bound of the mass on `[0, K]`. -/
lemma tZ_lower (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u) {K ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξK : ξ ≤ K) :
    (∫ u in (-1 : ℝ)..1, w u) ≤ Real.exp K * tZ w ξ := by
  unfold tZ
  rw [tJ_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) (hw.intervalIntegrable _ _)
    (((tE_cont hw ξ).intervalIntegrable _ _).const_mul _) fun u hu ↦ ?_
  have h1 : (1 : ℝ) ≤ Real.exp K * Real.exp (ξ * u) := by
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith [mul_nonneg hξ0 (by linarith [hu.1] : (0 : ℝ) ≤ u + 1)]
  calc w u = 1 * w u := (one_mul _).symm
    _ ≤ Real.exp K * Real.exp (ξ * u) * w u := mul_le_mul_of_nonneg_right h1 (hw0 u)
    _ = Real.exp K * (Real.exp (ξ * u) * w u) := by ring

/-- **The quadratic bound.** -/
lemma tH_quadratic (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u) {W : ℝ} (hW : ∀ u ∈ Icc (-1 : ℝ) 1, w u ≤ W)
    (hN0 : tm w 0 = 0)
    (HD : ∀ κ m : ℝ, 0 ≤ κ → 0 ≤ m → m ≤ 1 →
      (∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (κ * u) * w u)) = 0 →
      (∫ u in m..1, (u - m) ^ 2 * (Real.exp (κ * u) * w u)) *
          (∫ u in (-1 : ℝ)..m, Real.exp (κ * u) * w u) ≤
        (∫ u in (-1 : ℝ)..m, (u - m) ^ 2 * (Real.exp (κ * u) * w u)) *
          (∫ u in m..1, Real.exp (κ * u) * w u))
    {K a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbK : b ≤ K) :
    tH w b - tH w a ≤
      Real.exp K * W * Real.exp K / (∫ u in (-1 : ℝ)..1, w u) * (b - a) ^ 2 := by
  have hmono := tm_mono hw hw0 hwpos
  have hmnn : ∀ ξ : ℝ, 0 ≤ ξ → 0 ≤ tm w ξ := fun ξ hξ ↦ by
    have := hmono hξ
    rwa [hN0] at this
  have hW0 : 0 ≤ W := le_trans (hw0 0) (hW 0 ⟨by norm_num, by norm_num⟩)
  have hZ0 : 0 < ∫ u in (-1 : ℝ)..1, w u :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hw.intervalIntegrable _ _) hwpos
      (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = tm w b := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; exact hmnn b (le_trans ha hab)
  have hc1 : c ≤ 1 := by rw [hcdef]; exact tm_le_one hw hw0 hwpos b
  have hcI : c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
  have hb_eq : tH w b = tPhi w c b := by
    rw [hcdef]
    exact (tPhi_tm hw (by rw [← hcdef]; exact hcI)).symm
  have ha_le : tPhi w c a ≤ tH w a := tPhi_le_tH hw hw0 hwpos hcI a
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ,
      L = Real.exp K * W * Real.exp K / (∫ u in (-1 : ℝ)..1, w u) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hderiv : ∀ ξ ∈ interior (Icc a b), deriv (tPhi w c) ξ ≤ L * (b - a) := by
    intro ξ hξ
    rw [interior_Icc] at hξ
    rw [(hasDerivAt_tPhi hw hwpos c ξ).deriv]
    have hξ0 : 0 ≤ ξ := le_trans ha hξ.1.le
    have hξK : ξ ≤ K := le_trans hξ.2.le hbK
    have hmc : tm w ξ ≤ c := by rw [hcdef]; exact hmono hξ.2.le
    have h1 := tD_le hw hw0 hwpos hW HD hξ0 (hmnn ξ hξ0) hmc hc1
    have hZξ := tZ_pos hw hwpos ξ
    have hlow := tZ_lower hw hw0 hξ0 hξK
    have hcm : c - tm w ξ ≤ b - a := by
      have := tm_sub_le hw hw0 hwpos hξ.2.le
      rw [← hcdef] at this
      linarith [hξ.1]
    have hcm0 : 0 ≤ c - tm w ξ := by linarith
    have hexp : Real.exp ξ ≤ Real.exp K := Real.exp_le_exp.mpr hξK
    have hnum : Real.exp ξ * W * (c - tm w ξ) ≤ Real.exp K * W * (b - a) := by
      have h2 : Real.exp ξ * W ≤ Real.exp K * W := mul_le_mul_of_nonneg_right hexp hW0
      have h3 : 0 ≤ Real.exp K * W := mul_nonneg (Real.exp_pos _).le hW0
      calc Real.exp ξ * W * (c - tm w ξ) ≤ Real.exp K * W * (c - tm w ξ) :=
            mul_le_mul_of_nonneg_right h2 hcm0
        _ ≤ Real.exp K * W * (b - a) := mul_le_mul_of_nonneg_left hcm h3
    have hba : 0 ≤ b - a := by linarith
    have hY0 : 0 ≤ Real.exp K * W * (b - a) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le hW0) hba
    have h4 : Real.exp ξ * W * (c - tm w ξ) / tZ w ξ ≤ Real.exp K * W * (b - a) / tZ w ξ :=
      div_le_div_of_nonneg_right hnum hZξ.le
    have h5 : Real.exp K * W * (b - a) / tZ w ξ ≤ L * (b - a) := by
      rw [hLdef, div_le_iff₀ hZξ]
      have h6 : Real.exp K * W * Real.exp K / (∫ u in (-1 : ℝ)..1, w u) * (b - a) * tZ w ξ =
          Real.exp K * W * (b - a) * (Real.exp K * tZ w ξ) / (∫ u in (-1 : ℝ)..1, w u) := by
        ring
      rw [h6, le_div_iff₀ hZ0]
      exact mul_le_mul_of_nonneg_left hlow hY0
    linarith
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (tPhi w c) x := fun x ↦
    (hasDerivAt_tPhi hw hwpos c x).differentiableAt
  have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b)
    (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hdiff x).differentiableWithinAt) hderiv a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  rw [← hLdef]
  have hsq : L * (b - a) * (b - a) = L * (b - a) ^ 2 := by ring
  linarith

/-- A function on `[0, K]` whose increments are at most quadratic is antitone. -/
lemma antitone_of_quadratic {H : ℝ → ℝ} {K L : ℝ}
    (hq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ K → H b - H a ≤ L * (b - a) ^ 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ K) : H b ≤ H a := by
  have hd0 : 0 ≤ b - a := by linarith
  -- with a step `D` and `s D = b - a`: after `i ≤ s` steps the increment is at most `i L D²`
  have key : ∀ (s D : ℝ), 0 ≤ D → s * D = b - a → ∀ i : ℕ, (i : ℝ) ≤ s →
      H (a + i * D) - H a ≤ i * (L * D ^ 2) := by
    intro s D hD hsD i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi
      have hi' : ((i : ℝ) + 1) ≤ s := by
        have h := hi
        push_cast at h
        exact h
      have h1 := ih (by linarith)
      have hle : ((i : ℝ) + 1) * D ≤ b - a := by
        rw [← hsD]
        exact mul_le_mul_of_nonneg_right hi' hD
      have hx0 : 0 ≤ a + (i : ℝ) * D := add_nonneg ha (mul_nonneg (Nat.cast_nonneg i) hD)
      have hstep := hq (a + (i : ℝ) * D) (a + ((i : ℝ) + 1) * D) hx0 (by linarith)
        (by linarith)
      have hwid : a + ((i : ℝ) + 1) * D - (a + (i : ℝ) * D) = D := by ring
      rw [hwid] at hstep
      push_cast
      linarith
  by_contra hlt
  have hpos : 0 < H b - H a := by linarith [not_le.mp hlt]
  obtain ⟨n, hn⟩ := exists_nat_gt (L * (b - a) ^ 2 / (H b - H a))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (b - a) / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; exact div_nonneg hd0 hn1.le
  have hsD : ((n : ℝ) + 1) * D = b - a := by
    rw [hDdef, ← mul_div_assoc, mul_div_cancel_left₀ _ hn1.ne']
  have hk := key ((n : ℝ) + 1) D hD0 hsD (n + 1) (by exact_mod_cast le_refl (n + 1))
  push_cast at hk
  rw [hsD, show a + (b - a) = b by ring] at hk
  -- `hk : H b - H a ≤ (n + 1) (L D²)`
  have h2 : (H b - H a) * ((n : ℝ) + 1) ≤ L * (b - a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hk hn1.le
    have h4 : ((n : ℝ) + 1) * (L * D ^ 2) * ((n : ℝ) + 1) = L * (((n : ℝ) + 1) * D) ^ 2 := by
      ring
    rw [h4, hsD] at h3
    exact h3
  have h1 : L * (b - a) ^ 2 < (n : ℝ) * (H b - H a) := (div_lt_iff₀ hpos).mp hn
  nlinarith

/-- **MONOTONE ALONG THE AXIS.** Under the comparison of the second moments, with mean zero at
the tilt zero: if the deviation at the tilt zero is at most `A` times the mass, then at every
tilt `κ ≥ 0` the mean absolute deviation is at most `A`; written with no division. -/
theorem mad_of_axis (hw : Continuous w) (hw0 : ∀ u, 0 ≤ w u)
    (hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < w u)
    (hodd : ∫ u in (-1 : ℝ)..1, u * w u = 0)
    (HD : ∀ κ m : ℝ, 0 ≤ κ → 0 ≤ m → m ≤ 1 →
      (∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (κ * u) * w u)) = 0 →
      (∫ u in m..1, (u - m) ^ 2 * (Real.exp (κ * u) * w u)) *
          (∫ u in (-1 : ℝ)..m, Real.exp (κ * u) * w u) ≤
        (∫ u in (-1 : ℝ)..m, (u - m) ^ 2 * (Real.exp (κ * u) * w u)) *
          (∫ u in m..1, Real.exp (κ * u) * w u))
    {A : ℝ} (hA : ∫ u in (-1 : ℝ)..1, |u| * w u ≤ A * ∫ u in (-1 : ℝ)..1, w u)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ u in (-1 : ℝ)..1,
        |(∫ v in (-1 : ℝ)..1, Real.exp (κ * v) * w v) * u -
          ∫ v in (-1 : ℝ)..1, v * (Real.exp (κ * v) * w v)| * (Real.exp (κ * u) * w u) ≤
      A * (∫ v in (-1 : ℝ)..1, Real.exp (κ * v) * w v) ^ 2 := by
  -- a bound of the weight
  obtain ⟨W, hW⟩ : ∃ W : ℝ, ∀ u ∈ Icc (-1 : ℝ) 1, w u ≤ W := by
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc (-1 : ℝ) 1))
    exact ⟨C, fun u hu ↦ le_trans (le_abs_self _) (by simpa using hC u hu)⟩
  -- the names
  have hZeq : ∀ ξ : ℝ, (∫ v in (-1 : ℝ)..1, Real.exp (ξ * v) * w v) = tZ w ξ := fun ξ ↦ by
    unfold tZ
    rw [tJ_zero]
  have hNeq : ∀ ξ : ℝ, (∫ v in (-1 : ℝ)..1, v * (Real.exp (ξ * v) * w v)) = tN w ξ := fun ξ ↦ by
    unfold tN tJ
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [pow_one]
  have hZ0eq : tZ w 0 = ∫ u in (-1 : ℝ)..1, w u := by
    rw [← hZeq 0]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [zero_mul, Real.exp_zero, one_mul]
  have hN0 : tN w 0 = 0 := by
    have h : ∫ v in (-1 : ℝ)..1, v * (Real.exp (0 * v) * w v) = ∫ u in (-1 : ℝ)..1, u * w u :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [zero_mul, Real.exp_zero, one_mul]
    rw [← hNeq 0, h, hodd]
  have hm0 : tm w 0 = 0 := by
    unfold tm
    rw [hN0, zero_div]
  have hZ := tZ_pos hw hwpos κ
  have hZ0 := tZ_pos hw hwpos 0
  -- antitone
  have hanti : tH w κ ≤ tH w 0 :=
    antitone_of_quadratic (H := tH w) (K := κ)
      (fun a b ha hab hb ↦ tH_quadratic hw hw0 hwpos hW hm0 HD ha hab hb) le_rfl hκ le_rfl
  -- the deviation as twice `tH`, at every tilt
  have hF : ∀ ξ : ℝ, ∫ u in (-1 : ℝ)..1, |tZ w ξ * u - tN w ξ| * (Real.exp (ξ * u) * w u) =
      2 * tZ w ξ ^ 2 * tH w ξ := by
    intro ξ
    have hZξ := tZ_pos hw hwpos ξ
    have hNξ := tN_eq hw hwpos ξ
    obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = tm w ξ := ⟨_, rfl⟩
    have hcE := tE_cont hw ξ
    have hcR : Continuous fun u : ℝ ↦ max (u - m) 0 * (Real.exp (ξ * u) * w u) :=
      ((continuous_id.sub continuous_const).max continuous_const).mul hcE
    have hcL : Continuous fun u : ℝ ↦ (u - m) * (Real.exp (ξ * u) * w u) :=
      (continuous_id.sub continuous_const).mul hcE
    have hmean : (∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (ξ * u) * w u)) = 0 := by
      rw [← tJ_lin hw (-1) 1 ξ m]
      have hN' : tJ w 1 (-1) 1 ξ = tN w ξ := rfl
      have hZ' : tJ w 0 (-1) 1 ξ = tZ w ξ := rfl
      rw [hN', hZ', hNξ, hmdef]
      ring
    have hpt : ∀ u : ℝ, |tZ w ξ * u - tN w ξ| * (Real.exp (ξ * u) * w u) =
        tZ w ξ * (2 * (max (u - m) 0 * (Real.exp (ξ * u) * w u)) -
          (u - m) * (Real.exp (ξ * u) * w u)) := by
      intro u
      have h1 : tZ w ξ * u - tN w ξ = tZ w ξ * (u - m) := by
        rw [hNξ, hmdef]
        ring
      have h2 : |u - m| = 2 * max (u - m) 0 - (u - m) := by
        rcases le_total 0 (u - m) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]
          ring
        · rw [abs_of_nonpos h, max_eq_right h]
          ring
      rw [h1, abs_mul, abs_of_pos hZξ, h2]
      ring
    have hI1 : ∫ u in (-1 : ℝ)..1, |tZ w ξ * u - tN w ξ| * (Real.exp (ξ * u) * w u) =
        ∫ u in (-1 : ℝ)..1, tZ w ξ * (2 * (max (u - m) 0 * (Real.exp (ξ * u) * w u)) -
          (u - m) * (Real.exp (ξ * u) * w u)) :=
      intervalIntegral.integral_congr fun u _ ↦ hpt u
    have hI2 : ∫ u in (-1 : ℝ)..1, (2 * (max (u - m) 0 * (Real.exp (ξ * u) * w u)) -
          (u - m) * (Real.exp (ξ * u) * w u)) =
        2 * (∫ u in (-1 : ℝ)..1, max (u - m) 0 * (Real.exp (ξ * u) * w u)) -
          ∫ u in (-1 : ℝ)..1, (u - m) * (Real.exp (ξ * u) * w u) := by
      rw [intervalIntegral.integral_sub ((hcR.intervalIntegrable _ _).const_mul 2)
        (hcL.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    rw [hI1, intervalIntegral.integral_const_mul, hI2, hmean, sub_zero]
    unfold tH
    rw [← hmdef, ← mul_div_assoc, eq_div_iff hZξ.ne']
    ring
  -- the two ends
  rw [hZeq κ, hNeq κ, hF κ]
  have hF0 := hF 0
  rw [hN0] at hF0
  have habs0 : ∫ u in (-1 : ℝ)..1, |tZ w 0 * u - 0| * (Real.exp (0 * u) * w u) =
      tZ w 0 * ∫ u in (-1 : ℝ)..1, |u| * w u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change |tZ w 0 * u - 0| * (Real.exp (0 * u) * w u) = tZ w 0 * (|u| * w u)
    rw [sub_zero, abs_mul, abs_of_pos hZ0, zero_mul, Real.exp_zero, one_mul]
    ring
  rw [habs0] at hF0
  -- `2 Z₀² tH 0 = Z₀ ∫ |u| w ≤ Z₀ · A · Z₀`
  rw [← hZ0eq] at hA
  have h1 : 2 * tZ w 0 * tH w 0 ≤ A * tZ w 0 := by
    have h2 : tZ w 0 * (2 * tZ w 0 * tH w 0) ≤ tZ w 0 * (A * tZ w 0) := by
      calc tZ w 0 * (2 * tZ w 0 * tH w 0) = 2 * tZ w 0 ^ 2 * tH w 0 := by ring
        _ = tZ w 0 * ∫ u in (-1 : ℝ)..1, |u| * w u := hF0.symm
        _ ≤ tZ w 0 * (A * tZ w 0) := mul_le_mul_of_nonneg_left hA hZ0.le
    exact le_of_mul_le_mul_left h2 hZ0
  have h3 : 2 * tH w 0 ≤ A := by
    have h4 : tZ w 0 * (2 * tH w 0) ≤ tZ w 0 * A := by linarith
    exact le_of_mul_le_mul_left h4 hZ0
  have hZ2 : 0 ≤ tZ w κ ^ 2 := sq_nonneg _
  have h5 : 2 * tH w κ ≤ A := by linarith
  calc 2 * tZ w κ ^ 2 * tH w κ = tZ w κ ^ 2 * (2 * tH w κ) := by ring
    _ ≤ tZ w κ ^ 2 * A := mul_le_mul_of_nonneg_left h5 hZ2
    _ = A * tZ w κ ^ 2 := by ring

end Mono

/-! ### The disk identity -/

/-- The integral of `exp (k y)` over the chord `|y| ≤ √v`. -/
def chordI (k v : ℝ) : ℝ :=
  ∫ y in (-Real.sqrt v)..Real.sqrt v, Real.exp (k * y)

/-- The integral of `exp (α x + β y)` over the closed unit disk of `ℂ`. -/
def diskI (α β : ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, Real.exp (α * z.re + β * z.im)

lemma continuous_diskF (α β : ℝ) : Continuous fun z : ℂ ↦ Real.exp (α * z.re + β * z.im) :=
  Real.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_re).add (continuous_const.mul Complex.continuous_im))

/-- A rotation of the plane keeps the disk integral. -/
lemma diskI_rot (θ α β : ℝ) :
    diskI (α * Real.cos θ + β * Real.sin θ) (-(α * Real.sin θ) + β * Real.cos θ) = diskI α β := by
  unfold diskI
  have hmp : MeasurePreserving (rotation (Circle.exp θ)) (volume : Measure ℂ) volume :=
    (rotation (Circle.exp θ)).measurePreserving
  have hemb : MeasurableEmbedding (rotation (Circle.exp θ)) :=
    (rotation (Circle.exp θ)).toHomeomorph.measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb (fun z : ℂ ↦ Real.exp (α * z.re + β * z.im))
    (Metric.closedBall (0 : ℂ) 1)
  have hpre : (rotation (Circle.exp θ)) ⁻¹' Metric.closedBall (0 : ℂ) 1 =
      Metric.closedBall (0 : ℂ) 1 := by
    ext z
    rw [Set.mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff,
      LinearIsometryEquiv.norm_map]
  rw [hpre] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
  rw [rotation_apply, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  congr 1
  ring

/-- The disk integral depends on the length of the tilt only. -/
lemma diskI_align (α β : ℝ) : diskI α β = diskI (Real.sqrt (α ^ 2 + β ^ 2)) 0 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (α ^ 2 + β ^ 2) := ⟨_, rfl⟩
  rw [← hρ]
  have hsq : ρ * ρ = α ^ 2 + β ^ 2 := by
    rw [hρ]
    exact Real.mul_self_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact Real.sqrt_nonneg _
  rcases hρ0.eq_or_lt with h0 | hρpos
  · -- `ρ = 0`: both tilts vanish
    have hz : α ^ 2 + β ^ 2 = 0 := by rw [← hsq, ← h0, mul_zero]
    have hα2 : α ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ2 : β ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hα : α = 0 := (pow_eq_zero_iff two_ne_zero).mp hα2
    have hβ : β = 0 := (pow_eq_zero_iff two_ne_zero).mp hβ2
    rw [hα, hβ, ← h0]
  · obtain ⟨x, hx⟩ : ∃ x : ℂ, x = ⟨α, β⟩ := ⟨_, rfl⟩
    have hre : x.re = α := by rw [hx]
    have him : x.im = β := by rw [hx]
    have hnorm : ‖x‖ = ρ := by
      rw [Complex.norm_def, Complex.normSq_apply, hre, him, hρ]
      congr 1
      ring
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact hρpos.ne hnorm
    have hcos : Real.cos (Complex.arg x) = α / ρ := by
      rw [Complex.cos_arg hx0, hnorm, hre]
    have hsin : Real.sin (Complex.arg x) = β / ρ := by
      rw [Complex.sin_arg, hnorm, him]
    have h := diskI_rot (Complex.arg x) α β
    rw [hcos, hsin] at h
    have e1 : α * (α / ρ) + β * (β / ρ) = ρ := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hρpos.ne']
      nlinarith [hsq]
    have e2 : -(α * (β / ρ)) + β * (α / ρ) = 0 := by ring
    rw [e1, e2] at h
    exact h.symm

/-- **Fubini on the disk.** -/
lemma diskI_eq (α β : ℝ) :
    diskI α β = ∫ x in (-1 : ℝ)..1, Real.exp (α * x) * chordI β (1 - x ^ 2) := by
  unfold diskI
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℝ), S = {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun p ↦ Real.exp (α * p.1 + β * p.2) := ⟨_, rfl⟩
  have hFc := continuous_diskF α β
  -- the disk of `ℂ` is the set `S` of the plane
  have hmemC : ∀ z : ℂ,
      z ∈ Metric.closedBall (0 : ℂ) 1 ↔ Complex.measurableEquivRealProd z ∈ S := by
    intro z
    have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [mem_closedBall_zero_iff, hS]
    change ‖z‖ ≤ 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1
    rw [← hn]
    constructor
    · intro h
      exact pow_le_one₀ (norm_nonneg z) h
    · intro h
      by_contra hc
      have hc' : 1 < ‖z‖ := not_le.mp hc
      nlinarith [mul_pos (sub_pos.mpr hc') (by linarith [norm_nonneg z] : (0 : ℝ) < ‖z‖ + 1)]
  have hind : ∀ z : ℂ,
      (Metric.closedBall (0 : ℂ) 1).indicator (fun z : ℂ ↦ Real.exp (α * z.re + β * z.im)) z =
        S.indicator G (Complex.measurableEquivRealProd z) := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hmemC z).mp hz)]
      simp only [hG, Complex.measurableEquivRealProd_apply]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h ↦ hz ((hmemC z).mpr h))]
  -- to the plane
  have hB : ∫ z in Metric.closedBall (0 : ℂ) 1, Real.exp (α * z.re + β * z.im) =
      ∫ p : ℝ × ℝ, S.indicator G p := by
    rw [← integral_indicator measurableSet_closedBall,
      ← Complex.volume_preserving_equiv_real_prod.integral_comp' (S.indicator G)]
    exact integral_congr_ae (Filter.Eventually.of_forall hind)
  -- Fubini
  have hintg : Integrable (S.indicator G) (volume : Measure (ℝ × ℝ)) := by
    have h2 : ((S.indicator G) ∘ Complex.measurableEquivRealProd) =
        (Metric.closedBall (0 : ℂ) 1).indicator
          (fun z : ℂ ↦ Real.exp (α * z.re + β * z.im)) := by
      funext z
      exact (hind z).symm
    have h1 : Integrable ((S.indicator G) ∘ Complex.measurableEquivRealProd)
        (volume : Measure ℂ) := by
      rw [h2, integrable_indicator_iff measurableSet_closedBall]
      exact hFc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)
    exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mp h1
  have hC : ∫ p : ℝ × ℝ, S.indicator G p = ∫ x : ℝ, ∫ y : ℝ, S.indicator G (x, y) :=
    integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (S.indicator G) hintg
  -- the inner integral
  have hD : ∀ x : ℝ, ∫ y : ℝ, S.indicator G (x, y) =
      Real.exp (α * x) * chordI β (1 - x ^ 2) := by
    intro x
    by_cases hx : x ^ 2 ≤ 1
    · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (1 - x ^ 2) := ⟨_, rfl⟩
      have hs0 : 0 ≤ s := by
        rw [hs]
        exact Real.sqrt_nonneg _
      have hsec : ∀ y : ℝ, S.indicator G (x, y) =
          (Icc (-s) s).indicator (fun y ↦ Real.exp (α * x + β * y)) y := by
        intro y
        have hmem : (x, y) ∈ S ↔ y ∈ Icc (-s) s := by
          rw [hS, hs]
          change x ^ 2 + y ^ 2 ≤ 1 ↔ -Real.sqrt (1 - x ^ 2) ≤ y ∧ y ≤ Real.sqrt (1 - x ^ 2)
          rw [← Real.sq_le (by linarith : (0 : ℝ) ≤ 1 - x ^ 2)]
          constructor <;> intro h <;> linarith
        by_cases hy : y ∈ Icc (-s) s
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mpr hy)]
          simp only [hG]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h ↦ hy (hmem.mp h))]
      rw [integral_congr_ae (Filter.Eventually.of_forall hsec),
        integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      unfold chordI
      rw [← hs, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      change Real.exp (α * x + β * y) = Real.exp (α * x) * Real.exp (β * y)
      rw [Real.exp_add]
    · have hsec : ∀ y : ℝ, S.indicator G (x, y) = 0 := by
        intro y
        refine Set.indicator_of_notMem (fun h ↦ hx ?_) _
        rw [hS] at h
        have h' : x ^ 2 + y ^ 2 ≤ 1 := h
        nlinarith [sq_nonneg y]
      have hs00 : Real.sqrt (1 - x ^ 2) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by linarith [not_le.mp hx])
      rw [integral_congr_ae (Filter.Eventually.of_forall hsec), integral_zero]
      unfold chordI
      rw [hs00, neg_zero, intervalIntegral.integral_same, mul_zero]
  -- the outer integral lives on `[-1, 1]`
  have hE : ∫ x : ℝ, Real.exp (α * x) * chordI β (1 - x ^ 2) =
      ∫ x in (-1 : ℝ)..1, Real.exp (α * x) * chordI β (1 - x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hx2 : 1 - x ^ 2 ≤ 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · nlinarith [mul_pos (by linarith : (0 : ℝ) < -1 - x) (by linarith : (0 : ℝ) < 1 - x)]
      · nlinarith [mul_pos (by linarith : (0 : ℝ) < x - 1) (by linarith : (0 : ℝ) < x + 1)]
    unfold chordI
    rw [Real.sqrt_eq_zero_of_nonpos hx2, neg_zero, intervalIntegral.integral_same, mul_zero]
  rw [hB, hC, integral_congr_ae (Filter.Eventually.of_forall hD), hE]

/-- **THE DISK IDENTITY.** The transform of the chord weight depends on `α² + β²` only. -/
theorem chord_rotation (α β : ℝ) :
    ∫ x in (-1 : ℝ)..1, Real.exp (α * x) * chordI β (1 - x ^ 2) =
      ∫ x in (-1 : ℝ)..1, Real.exp (Real.sqrt (α ^ 2 + β ^ 2) * x) * chordI 0 (1 - x ^ 2) := by
  rw [← diskI_eq, ← diskI_eq, diskI_align]

/-! ### The sharp one-link lemma in one variable, and the disk identity for `Psi` -/

lemma Psi_nonneg (k v : ℝ) : 0 ≤ Psi k v := by
  rcases le_or_gt v 0 with hv | hv
  · rw [Psi_of_nonpos k hv]
  · exact (Psi_pos k hv).le

lemma chordI_eq (k v : ℝ) : chordI k v = Psi k v := (Psi_eq_chord k v).symm

/-- **The disk identity, for the weight `Psi`.** -/
theorem psi_rotation (α β : ℝ) :
    ∫ u in (-1 : ℝ)..1, Real.exp (α * u) * Psi β (1 - u ^ 2) =
      ∫ u in (-1 : ℝ)..1, Real.exp (Real.sqrt (α ^ 2 + β ^ 2) * u) * Psi 0 (1 - u ^ 2) := by
  have h := chord_rotation α β
  simp only [chordI_eq] at h
  exact h

/-- The reflection of an integral over `[-1, 1]`. -/
lemma integral_reflect (φ : ℝ → ℝ) :
    ∫ u in (-1 : ℝ)..1, φ (-u) = ∫ u in (-1 : ℝ)..1, φ u := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) φ
  rw [neg_neg] at h
  exact h

/-- The lemma at a tilt `κ ≥ 0` and a transverse tilt `k ≥ 0`. -/
theorem mad_core_nonneg {k κ : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ) :
    ∫ u in (-1 : ℝ)..1,
        |(∫ v in (-1 : ℝ)..1, Real.exp (κ * v) * Psi k (1 - v ^ 2)) * u -
          ∫ v in (-1 : ℝ)..1, v * (Real.exp (κ * v) * Psi k (1 - v ^ 2))| *
        (Real.exp (κ * u) * Psi k (1 - u ^ 2)) ≤
      4 / (3 * Real.pi) * (∫ v in (-1 : ℝ)..1, Real.exp (κ * v) * Psi k (1 - v ^ 2)) ^ 2 := by
  obtain ⟨μ, hμd, hμc, hμa, hμx⟩ := exists_logderiv hk
  have hw : Continuous fun u : ℝ ↦ Psi k (1 - u ^ 2) :=
    (continuous_Psi k).comp (continuous_const.sub (continuous_id.pow 2))
  have hw0 : ∀ u : ℝ, 0 ≤ Psi k (1 - u ^ 2) := fun u ↦ Psi_nonneg k _
  have hwpos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < Psi k (1 - u ^ 2) := fun u hu ↦
    Psi_pos k (by nlinarith [hu.1, hu.2])
  have hodd : ∫ u in (-1 : ℝ)..1, u * Psi k (1 - u ^ 2) = 0 := by
    have h : ∫ u in (-1 : ℝ)..1, -u * Psi k (1 - (-u) ^ 2) =
        ∫ u in (-1 : ℝ)..1, u * Psi k (1 - u ^ 2) :=
      integral_reflect (fun u : ℝ ↦ u * Psi k (1 - u ^ 2))
    have h2 : ∫ u in (-1 : ℝ)..1, -u * Psi k (1 - (-u) ^ 2) =
        -∫ u in (-1 : ℝ)..1, u * Psi k (1 - u ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      change -u * Psi k (1 - (-u) ^ 2) = -(u * Psi k (1 - u ^ 2))
      rw [neg_sq]
      ring
    linarith
  exact mad_of_axis (w := fun u : ℝ ↦ Psi k (1 - u ^ 2)) hw hw0 hwpos hodd
    (fun _ m _ hm0 hm1 hmean ↦ second_moment_comparison (Ψ := Psi k) (μ := μ)
      (continuous_Psi k) (fun v hv ↦ Psi_of_nonpos k hv) (fun v hv ↦ Psi_pos k hv)
      hμd hμc hμa hμx hm0 hm1 hmean)
    (axis_bound hk) hκ

/-- **MC, THE SHARP ONE-LINK LEMMA IN ONE VARIABLE.** For every tilt `κ` along the axis and
every transverse tilt `k`, the law `∝ exp (κ u) Psi k (1 - u²)` on `[-1, 1]` has mean absolute
deviation at most `4 / (3π)`; written with no division. Equality at `κ = k = 0`. -/
theorem mad_core (k κ : ℝ) :
    ∫ u in (-1 : ℝ)..1,
        |(∫ v in (-1 : ℝ)..1, Real.exp (κ * v) * Psi k (1 - v ^ 2)) * u -
          ∫ v in (-1 : ℝ)..1, v * (Real.exp (κ * v) * Psi k (1 - v ^ 2))| *
        (Real.exp (κ * u) * Psi k (1 - u ^ 2)) ≤
      4 / (3 * Real.pi) * (∫ v in (-1 : ℝ)..1, Real.exp (κ * v) * Psi k (1 - v ^ 2)) ^ 2 := by
  have hkk : ∀ k' : ℝ, 0 ≤ k' → ∀ κ' : ℝ,
      ∫ u in (-1 : ℝ)..1,
          |(∫ v in (-1 : ℝ)..1, Real.exp (κ' * v) * Psi k' (1 - v ^ 2)) * u -
            ∫ v in (-1 : ℝ)..1, v * (Real.exp (κ' * v) * Psi k' (1 - v ^ 2))| *
          (Real.exp (κ' * u) * Psi k' (1 - u ^ 2)) ≤
        4 / (3 * Real.pi) *
          (∫ v in (-1 : ℝ)..1, Real.exp (κ' * v) * Psi k' (1 - v ^ 2)) ^ 2 := by
    intro k' hk' κ'
    rcases le_or_gt 0 κ' with hκ | hκ
    · exact mad_core_nonneg hk' hκ
    · -- reflect `u ↦ -u`: the tilt `κ'` becomes `-κ' > 0`
      have h := mad_core_nonneg hk' (by linarith : (0 : ℝ) ≤ -κ')
      have hZ : ∫ v in (-1 : ℝ)..1, Real.exp (κ' * v) * Psi k' (1 - v ^ 2) =
          ∫ v in (-1 : ℝ)..1, Real.exp (-κ' * v) * Psi k' (1 - v ^ 2) := by
        rw [← integral_reflect (fun v : ℝ ↦ Real.exp (κ' * v) * Psi k' (1 - v ^ 2))]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        simp only [neg_sq, mul_neg, neg_mul]
      have hN : ∫ v in (-1 : ℝ)..1, v * (Real.exp (κ' * v) * Psi k' (1 - v ^ 2)) =
          -∫ v in (-1 : ℝ)..1, v * (Real.exp (-κ' * v) * Psi k' (1 - v ^ 2)) := by
        rw [← integral_reflect (fun v : ℝ ↦ v * (Real.exp (κ' * v) * Psi k' (1 - v ^ 2))),
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        change -v * (Real.exp (κ' * -v) * Psi k' (1 - (-v) ^ 2)) =
          -(v * (Real.exp (-κ' * v) * Psi k' (1 - v ^ 2)))
        simp only [neg_sq, mul_neg, neg_mul]
      rw [hZ, hN]
      obtain ⟨Z, hZd⟩ : ∃ Z : ℝ,
          Z = ∫ v in (-1 : ℝ)..1, Real.exp (-κ' * v) * Psi k' (1 - v ^ 2) := ⟨_, rfl⟩
      obtain ⟨Nn, hNd⟩ : ∃ Nn : ℝ,
          Nn = ∫ v in (-1 : ℝ)..1, v * (Real.exp (-κ' * v) * Psi k' (1 - v ^ 2)) := ⟨_, rfl⟩
      rw [← hZd, ← hNd] at h ⊢
      have hL : ∫ u in (-1 : ℝ)..1, |Z * u - -Nn| * (Real.exp (κ' * u) * Psi k' (1 - u ^ 2)) =
          ∫ u in (-1 : ℝ)..1, |Z * u - Nn| * (Real.exp (-κ' * u) * Psi k' (1 - u ^ 2)) := by
        rw [← integral_reflect
          (fun u : ℝ ↦ |Z * u - -Nn| * (Real.exp (κ' * u) * Psi k' (1 - u ^ 2)))]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have habs : |Z * -u - -Nn| = |Z * u - Nn| := by
          rw [show Z * -u - -Nn = -(Z * u - Nn) by ring, abs_neg]
        rw [habs]
        simp only [neg_sq, mul_neg, neg_mul]
      rw [hL]
      exact h
  rcases le_or_gt 0 k with h0 | h0
  · exact hkk k h0 κ
  · have h := hkk (-k) (by linarith) κ
    simp only [Psi_neg] at h
    exact h

end OneVariable

/-! ## Part 4. SU(2): pairings with a member, their shape, the variance and the mean absolute
deviation of a pairing -/

section Haar

open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)

local notation "χ" => charPlaq SU2Group su2FundRep

/-- The pairing of a `2 × 2` matrix with a member of SU(2): `Re tr (M g)`. -/
def pr (M : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : ℝ :=
  (Matrix.trace (M * su2FundRep.ρ g)).re

/-- The squared norm of the first column of a `2 × 2` matrix. -/
def qn (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq (M 0 0) + Complex.normSq (M 1 0)

lemma pr_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr (A + B) g = pr A g + pr B g := by
  unfold pr
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

lemma pr_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr (A - B) g = pr A g - pr B g := by
  unfold pr
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

lemma pr_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr ((r : ℂ) • A) g = r * pr A g := by
  unfold pr
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma pr_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr (∑ i ∈ s, M i) g = ∑ i ∈ s, pr (M i) g := by
  unfold pr
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

lemma pr_one (g : SU2Group) : pr 1 g = χ g := by
  unfold pr
  rw [Matrix.one_mul]
  rfl

lemma pr_rho (v g : SU2Group) : pr (su2FundRep.ρ v) g = χ (v * g) := by
  unfold pr
  rw [← su2FundRep.ρ_mul]
  rfl

lemma pr_mul_left (D : Matrix (Fin 2) (Fin 2) ℂ) (u g : SU2Group) :
    pr D (u * g) = pr (D * su2FundRep.ρ u) g := by
  unfold pr
  rw [su2FundRep.ρ_mul, Matrix.mul_assoc]

lemma continuous_pr (M : Matrix (Fin 2) (Fin 2) ℂ) : Continuous (pr M) := by
  have hρ : Continuous fun g : SU2Group ↦ su2FundRep.ρ g :=
    continuous_matrix fun i j ↦ su2FundRep.ρ_cont i j
  exact Complex.continuous_re.comp ((continuous_const.matrix_mul hρ).matrix_trace)

lemma continuous_chi : Continuous fun g : SU2Group ↦ χ g :=
  continuous_charPlaq SU2Group su2FundRep

lemma exists_abs_pr_le (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ C : ℝ, ∀ g : SU2Group, |pr M g| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_pr M).continuousOn
  exact ⟨C, fun g ↦ by
    have h := hC g (Set.mem_univ g)
    rwa [Real.norm_eq_abs] at h⟩

/-! ### The shape of a member, of sums and of products -/

lemma qShape_rho (g : SU2Group) : QShape (su2FundRep.ρ g) :=
  qShape_of_unitary_det_one (su2FundRep.ρ_unitary g) g.2

lemma qShape_one : QShape (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> simp

lemma qShape_add {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hB : QShape B) :
    QShape (A + B) := by
  constructor
  · rw [Matrix.add_apply, Matrix.add_apply, map_add, hA.1, hB.1]
  · rw [Matrix.add_apply, Matrix.add_apply, map_add, hA.2, hB.2, neg_add]

lemma qShape_sub {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hB : QShape B) :
    QShape (A - B) := by
  constructor
  · rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, hA.1, hB.1]
  · rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, hA.2, hB.2]
    ring

lemma qShape_smul {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (r : ℝ) :
    QShape ((r : ℂ) • A) := by
  constructor
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      Complex.conj_ofReal, hA.1]
  · rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
      Complex.conj_ofReal, hA.2, mul_neg]

lemma qShape_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hB : QShape B) :
    QShape (A * B) := by
  constructor
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2, map_add, map_mul,
      map_neg, Complex.conj_conj]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2, map_add, map_mul,
      Complex.conj_conj]
    ring

lemma conjTranspose_eq_adjugate {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) :
    Mᴴ = M.adjugate := by
  have e00 : Mᴴ 0 0 = M 1 1 := by
    rw [Matrix.conjTranspose_apply, h.1, Complex.star_def]
  have e01 : Mᴴ 0 1 = -M 0 1 := by
    rw [Matrix.conjTranspose_apply, h.2, neg_neg, Complex.star_def]
  have e10 : Mᴴ 1 0 = -M 1 0 := by
    rw [Matrix.conjTranspose_apply, h.2, Complex.star_def, map_neg, Complex.conj_conj]
  have e11 : Mᴴ 1 1 = M 0 0 := by
    rw [Matrix.conjTranspose_apply, h.1, Complex.star_def, Complex.conj_conj]
  rw [Matrix.adjugate_fin_two, Matrix.eta_fin_two Mᴴ, e00, e01, e10, e11]

lemma det_eq_qn {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) :
    M.det = ((qn M : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, h.1, h.2]
  unfold qn
  rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
  ring

lemma qn_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ qn M :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

lemma qn_rho (g : SU2Group) : qn (su2FundRep.ρ g) = 1 := by
  have h := det_eq_qn (qShape_rho g)
  have hd : (su2FundRep.ρ g).det = 1 := g.2
  rw [hd] at h
  exact_mod_cast h.symm

lemma qn_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hB : QShape B) :
    qn (A * B) = qn A * qn B := by
  have h := det_eq_qn (qShape_mul hA hB)
  rw [Matrix.det_mul, det_eq_qn hA, det_eq_qn hB] at h
  exact_mod_cast h.symm

lemma eq_zero_of_qn_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) (h0 : qn M = 0) :
    M = 0 := by
  have hn0 := Complex.normSq_nonneg (M 0 0)
  have hn1 := Complex.normSq_nonneg (M 1 0)
  unfold qn at h0
  have h00 : M 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have h10 : M 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have h11 : M 1 1 = 0 := by rw [h.1, h00, map_zero]
  have h01 : M 0 1 = 0 := by rw [h.2, h10, map_zero, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h00
  · simpa using h01
  · simpa using h10
  · simpa using h11

/-- A matrix of the shape with determinant one is the matrix of a member of SU(2). -/
lemma exists_rho_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) (hd : M.det = 1) :
    ∃ u : SU2Group, su2FundRep.ρ u = M := by
  have hMM : M * Mᴴ = 1 := by
    rw [conjTranspose_eq_adjugate h, Matrix.mul_adjugate, hd, one_smul]
  have hmem : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hMM
  exact ⟨⟨⟨M, hmem⟩, hd⟩, rfl⟩

/-- **The polar form.** A matrix of the shape is a nonnegative multiple of a member. -/
lemma exists_polar {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) :
    ∃ (r : ℝ) (u : SU2Group), 0 ≤ r ∧ r ^ 2 = qn M ∧ M = (r : ℂ) • su2FundRep.ρ u := by
  rcases (qn_nonneg M).eq_or_lt with h0 | hpos
  · refine ⟨0, 1, le_rfl, ?_, ?_⟩
    · rw [← h0]
      norm_num
    · rw [eq_zero_of_qn_eq_zero h h0.symm, Complex.ofReal_zero, zero_smul]
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (qn M) := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hs]
      exact Real.sqrt_pos.mpr hpos
    have hs2 : s ^ 2 = qn M := by
      rw [hs]
      exact Real.sq_sqrt hpos.le
    have hsne : s ≠ 0 := hs0.ne'
    have hdet : (((s⁻¹ : ℝ) : ℂ) • M).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, det_eq_qn h]
      have h1 : s⁻¹ ^ 2 * qn M = 1 := by
        rw [← hs2]
        field_simp
      exact_mod_cast h1
    obtain ⟨u, hu⟩ := exists_rho_eq (qShape_smul h s⁻¹) hdet
    refine ⟨s, u, hs0.le, hs2, ?_⟩
    rw [hu, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsne, Complex.ofReal_one, one_smul]

lemma chi_eq (g : SU2Group) : χ g = 2 * (su2FundRep.ρ g 0 0).re := by
  have h := (qShape_rho g).1
  change (Matrix.trace (su2FundRep.ρ g)).re = _
  rw [Matrix.trace_fin_two, h, Complex.add_re, Complex.conj_re]
  ring

lemma rho_su2DiagI_00 : su2FundRep.ρ su2DiagI 0 0 = Complex.I := rfl
lemma rho_su2DiagI_10 : su2FundRep.ρ su2DiagI 1 0 = 0 := rfl
lemma rho_su2Swap_00 : su2FundRep.ρ su2Swap 0 0 = 0 := rfl
lemma rho_su2Swap_10 : su2FundRep.ρ su2Swap 1 0 = 1 := rfl

lemma rho_su2DiagISwap_00 : su2FundRep.ρ (su2DiagI * su2Swap) 0 0 = 0 := by
  rw [su2FundRep.ρ_mul, Matrix.mul_apply, Fin.sum_univ_two, rho_su2Swap_00, rho_su2Swap_10]
  have h01 : su2FundRep.ρ su2DiagI 0 1 = 0 := rfl
  rw [h01]
  ring

lemma rho_su2DiagISwap_10 : su2FundRep.ρ (su2DiagI * su2Swap) 1 0 = -Complex.I := by
  rw [su2FundRep.ρ_mul, Matrix.mul_apply, Fin.sum_univ_two, rho_su2Swap_00, rho_su2Swap_10]
  have h11 : su2FundRep.ρ su2DiagI 1 1 = -Complex.I := rfl
  rw [h11]
  ring

lemma chi_su2DiagI : χ su2DiagI = 0 := by
  rw [chi_eq, rho_su2DiagI_00, Complex.I_re, mul_zero]

lemma chi_su2Swap : χ su2Swap = 0 := by
  rw [chi_eq, rho_su2Swap_00, Complex.zero_re, mul_zero]

lemma chi_su2DiagISwap : χ (su2DiagI * su2Swap) = 0 := by
  rw [chi_eq, rho_su2DiagISwap_00, Complex.zero_re, mul_zero]

/-- The polar form of a matrix of the shape whose trace has no real part: a nonnegative multiple
of a member of trace zero. -/
lemma exists_traceless_polar {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M)
    (h0 : (M 0 0).re = 0) :
    ∃ (b : ℝ) (x : SU2Group), 0 ≤ b ∧ b ^ 2 = qn M ∧ χ x = 0 ∧
      M = (b : ℂ) • su2FundRep.ρ x := by
  obtain ⟨r, u, hr, hr2, hM⟩ := exists_polar h
  rcases hr.eq_or_lt with hr0 | hrpos
  · refine ⟨0, su2DiagI, le_rfl, ?_, chi_su2DiagI, ?_⟩
    · rw [← hr2, ← hr0]
    · rw [hM, ← hr0, Complex.ofReal_zero, zero_smul, zero_smul]
  · refine ⟨r, u, hr, hr2, ?_, hM⟩
    have h1 : (M 0 0).re = r * (su2FundRep.ρ u 0 0).re := by
      rw [hM, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    have h2 : (su2FundRep.ρ u 0 0).re = 0 := by
      rcases mul_eq_zero.mp (h1.symm.trans h0) with h3 | h3
      · exact absurd h3 hrpos.ne'
      · exact h3
    rw [chi_eq, h2, mul_zero]

lemma qShape_sub_re {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : QShape D) :
    QShape (D - (((D 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  qShape_sub hD (qShape_smul qShape_one _)

lemma sub_re_apply_00 (D : Matrix (Fin 2) (Fin 2) ℂ) :
    (D - (((D 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
      D 0 0 - (((D 0 0).re : ℝ) : ℂ) := by
  simp

lemma sub_re_apply_10 (D : Matrix (Fin 2) (Fin 2) ℂ) :
    (D - (((D 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = D 1 0 := by
  simp

lemma sub_re_re (D : Matrix (Fin 2) (Fin 2) ℂ) :
    ((D - (((D 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re = 0 := by
  rw [sub_re_apply_00, Complex.sub_re, Complex.ofReal_re, sub_self]

lemma qn_sub_re (D : Matrix (Fin 2) (Fin 2) ℂ) :
    qn (D - (((D 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      qn D - (D 0 0).re ^ 2 := by
  unfold qn
  rw [sub_re_apply_00, sub_re_apply_10, Complex.normSq_apply, Complex.normSq_apply (D 0 0)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    sub_self]
  ring

lemma pr_split (D : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    pr D g = (D 0 0).re * χ g +
      pr (D - (((D 0 0).re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) g := by
  rw [pr_sub, pr_smul, pr_one]
  ring

/-! ### The four real coordinates of a member -/

/-- The real part of the first entry. -/
def c0 (g : SU2Group) : ℝ := (su2FundRep.ρ g 0 0).re
/-- The imaginary part of the first entry. -/
def c1 (g : SU2Group) : ℝ := (su2FundRep.ρ g 0 0).im
/-- The real part of the entry below it. -/
def c2 (g : SU2Group) : ℝ := (su2FundRep.ρ g 1 0).re
/-- The imaginary part of the entry below it. -/
def c3 (g : SU2Group) : ℝ := (su2FundRep.ρ g 1 0).im

lemma pr_formula {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) (g : SU2Group) :
    pr M g = 2 * ((M 0 0).re * c0 g - (M 0 0).im * c1 g - (M 1 0).re * c2 g -
      (M 1 0).im * c3 g) := by
  have hg := qShape_rho g
  unfold pr c0 c1 c2 c3
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, hM.1, hM.2, hg.1, hg.2]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re,
    Complex.conj_im]
  ring

lemma coords_sq (g : SU2Group) : c0 g ^ 2 + c1 g ^ 2 + c2 g ^ 2 + c3 g ^ 2 = 1 := by
  have h := qn_rho g
  unfold qn at h
  rw [Complex.normSq_apply, Complex.normSq_apply] at h
  unfold c0 c1 c2 c3
  nlinarith [h]

lemma chi_eq_c0 (g : SU2Group) : χ g = 2 * c0 g := chi_eq g

lemma chi_diagI_mul (g : SU2Group) : χ (su2DiagI * g) = -2 * c1 g := by
  rw [← pr_rho, pr_formula (qShape_rho su2DiagI), rho_su2DiagI_00, rho_su2DiagI_10]
  simp only [Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
  ring

lemma chi_swap_mul (g : SU2Group) : χ (su2Swap * g) = -2 * c2 g := by
  rw [← pr_rho, pr_formula (qShape_rho su2Swap), rho_su2Swap_00, rho_su2Swap_10]
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
  ring

lemma chi_diagISwap_mul (g : SU2Group) : χ (su2DiagI * su2Swap * g) = 2 * c3 g := by
  rw [← pr_rho, pr_formula (qShape_rho (su2DiagI * su2Swap)), rho_su2DiagISwap_00,
    rho_su2DiagISwap_10]
  simp only [Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im]
  ring

/-- **The three axes.** The squared pairings with three members of trace zero add up to
`4 - χ²`. -/
lemma chi_triple (g : SU2Group) :
    χ (su2DiagI * g) ^ 2 + χ (su2Swap * g) ^ 2 + χ (su2DiagI * su2Swap * g) ^ 2 =
      4 - χ g ^ 2 := by
  rw [chi_diagI_mul, chi_swap_mul, chi_diagISwap_mul, chi_eq_c0]
  linear_combination 4 * coords_sq g

lemma rho_inv (g : SU2Group) : su2FundRep.ρ g⁻¹ = (su2FundRep.ρ g)ᴴ :=
  ρ_inv_eq_conjTranspose SU2Group su2FundRep g

lemma c0_inv (g : SU2Group) : c0 g⁻¹ = c0 g := by
  unfold c0
  rw [rho_inv, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re]

lemma c1_inv (g : SU2Group) : c1 g⁻¹ = -c1 g := by
  unfold c1
  rw [rho_inv, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im]

lemma c2_inv (g : SU2Group) : c2 g⁻¹ = -c2 g := by
  unfold c2
  rw [rho_inv, Matrix.conjTranspose_apply, (qShape_rho g).2, Complex.star_def, map_neg,
    Complex.conj_conj, Complex.neg_re]

lemma c3_inv (g : SU2Group) : c3 g⁻¹ = -c3 g := by
  unfold c3
  rw [rho_inv, Matrix.conjTranspose_apply, (qShape_rho g).2, Complex.star_def, map_neg,
    Complex.conj_conj, Complex.neg_im]

/-- A pairing whose matrix has a trace with no real part is odd under the inverse. -/
lemma pr_inv_of_traceless {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M)
    (h0 : (M 0 0).re = 0) (g : SU2Group) : pr M g⁻¹ = -pr M g := by
  rw [pr_formula hM, pr_formula hM, c0_inv, c1_inv, c2_inv, c3_inv, h0]
  ring

lemma chi_mul_inv_of_traceless {x : SU2Group} (hx : χ x = 0) (g : SU2Group) :
    χ (x * g⁻¹) = -χ (x * g) := by
  have h0 : (su2FundRep.ρ x 0 0).re = 0 := by
    have h := chi_eq x
    rw [hx] at h
    linarith
  rw [← pr_rho, ← pr_rho]
  exact pr_inv_of_traceless (qShape_rho x) h0 g

/-! ### Haar integrals on SU(2) -/

lemma haar_integral_comp {φ : SU2Group → SU2Group} (hφ : Continuous φ)
    (hmap : Measure.map φ (probHaar SU2Group) = probHaar SU2Group) {F : SU2Group → ℝ}
    (hF : Continuous F) :
    ∫ g, F (φ g) ∂(probHaar SU2Group) = ∫ g, F g ∂(probHaar SU2Group) := by
  have h := MeasureTheory.integral_map hφ.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ := Measure.map φ (probHaar SU2Group)))
  rw [hmap] at h
  exact h.symm

lemma haar_integral_eq_zero_of_odd {Φ : SU2Group → ℝ} (hΦ : Continuous Φ)
    (hodd : ∀ g, Φ g⁻¹ = -Φ g) : ∫ g, Φ g ∂(probHaar SU2Group) = 0 := by
  have h := haar_integral_comp (φ := fun g : SU2Group ↦ g⁻¹) continuous_inv
    (probHaar_inv SU2Group) hΦ
  have h2 : ∫ g, Φ g⁻¹ ∂(probHaar SU2Group) = -∫ g, Φ g ∂(probHaar SU2Group) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hodd)
  linarith

/-- The two copies of SU(2) of the library, identified. -/
def pwEquiv : Aperanton.PeterWeylSU2.SU2Group ≃* SU2Group where
  toFun g := ⟨g.1, g.2⟩
  invFun h := ⟨h.1, h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The member to which every member of trace zero is conjugate. -/
def tracelessRef : SU2Group :=
  pwEquiv (Aperanton.PeterWeylSU2.su2Diag (Real.arccos 0))

lemma exists_conj_tracelessRef {x : SU2Group} (hx : χ x = 0) :
    ∃ v : SU2Group, x = v * tracelessRef * v⁻¹ := by
  have h := Aperanton.PeterWeylSU2.su2_exists_conj_diag (pwEquiv.symm x)
  dsimp only at h
  obtain ⟨-, -, htr, w, hw⟩ := h
  have hχ : χ x =
      (Matrix.trace (Aperanton.PeterWeylSU2.su2Mat (pwEquiv.symm x))).re := rfl
  rw [htr, Complex.ofReal_re] at hχ
  have hre : (Aperanton.PeterWeylSU2.su2Mat (pwEquiv.symm x) 0 0).re = 0 := by linarith
  rw [hre] at hw
  have h2 : pwEquiv (w⁻¹ * pwEquiv.symm x * w) = (pwEquiv w)⁻¹ * x * pwEquiv w := by
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [hw] at h2
  refine ⟨pwEquiv w, ?_⟩
  unfold tracelessRef
  rw [h2]
  group

/-- The second moment of a pairing with a member is invariant under conjugation of the member,
under a weight that is a function of the trace. -/
lemma haar_second_moment_conj {F : ℝ → ℝ} (hF : Continuous F) (v x : SU2Group) :
    ∫ g, χ (v * x * v⁻¹ * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) =
      ∫ g, χ (x * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) := by
  have hΦ : Continuous fun g : SU2Group ↦ χ (v * x * v⁻¹ * g) ^ 2 * F (χ g) :=
    ((continuous_chi.comp (continuous_const_mul (v * x * v⁻¹))).pow 2).mul
      (hF.comp continuous_chi)
  have h := haar_integral_comp (φ := fun g : SU2Group ↦ v * g * v⁻¹)
    ((continuous_const_mul v).mul continuous_const) (probHaar_conj SU2Group v) hΦ
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change χ (v * x * v⁻¹ * (v * g * v⁻¹)) ^ 2 * F (χ (v * g * v⁻¹)) =
    χ (x * g) ^ 2 * F (χ g)
  rw [charPlaq_conj SU2Group su2FundRep v g,
    show v * x * v⁻¹ * (v * g * v⁻¹) = v * (x * g) * v⁻¹ by group,
    charPlaq_conj SU2Group su2FundRep v (x * g)]

lemma integrable_haar {F : SU2Group → ℝ} (hF : Continuous F) :
    Integrable F (probHaar SU2Group) :=
  continuous_integrable_probHaar hF

/-- **The transverse second moment.** For a member `x` of trace zero and a weight that is a
function of the trace, the second moment of `χ (x g)` is a third of that of `4 - χ²`. -/
lemma haar_second_moment_traceless {F : ℝ → ℝ} (hF : Continuous F) {x : SU2Group}
    (hx : χ x = 0) :
    ∫ g, χ (x * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) =
      (1 / 3) * ∫ g, (4 - χ g ^ 2) * F (χ g) ∂(probHaar SU2Group) := by
  have href : ∀ y : SU2Group, χ y = 0 →
      ∫ g, χ (y * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) =
        ∫ g, χ (tracelessRef * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) := fun y hy ↦ by
    obtain ⟨v, hv⟩ := exists_conj_tracelessRef hy
    subst hv
    exact haar_second_moment_conj hF v tracelessRef
  have hI : ∀ y : SU2Group, Integrable (fun g : SU2Group ↦ χ (y * g) ^ 2 * F (χ g))
      (probHaar SU2Group) := fun y ↦
    integrable_haar (((continuous_chi.comp (continuous_const_mul y)).pow 2).mul
      (hF.comp continuous_chi))
  have h1 := href su2DiagI chi_su2DiagI
  have h2 := href su2Swap chi_su2Swap
  have h3 := href (su2DiagI * su2Swap) chi_su2DiagISwap
  have i12 : Integrable (fun g : SU2Group ↦ χ (su2DiagI * g) ^ 2 * F (χ g) +
      χ (su2Swap * g) ^ 2 * F (χ g)) (probHaar SU2Group) := (hI su2DiagI).add (hI su2Swap)
  have hsum : ∫ g, χ (su2DiagI * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) +
      ∫ g, χ (su2Swap * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) +
      ∫ g, χ (su2DiagI * su2Swap * g) ^ 2 * F (χ g) ∂(probHaar SU2Group) =
      ∫ g, (4 - χ g ^ 2) * F (χ g) ∂(probHaar SU2Group) := by
    rw [← integral_add (hI su2DiagI) (hI su2Swap), ← integral_add i12 (hI (su2DiagI * su2Swap))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change χ (su2DiagI * g) ^ 2 * F (χ g) + χ (su2Swap * g) ^ 2 * F (χ g) +
      χ (su2DiagI * su2Swap * g) ^ 2 * F (χ g) = (4 - χ g ^ 2) * F (χ g)
    rw [← chi_triple g]
    ring
  rw [href x hx]
  linarith

/-! ### The three moments of the trace under an exponential weight -/

open Real in
lemma weyl_m0 (c : ℝ) :
    ∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group) = 2 / π * hbJ 2 (2 * c) := by
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (fun y : ℝ ↦ Real.exp (c * y))
    (by fun_prop)
  rw [h]
  congr 1
  unfold hbJ
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show c * (2 * cos θ) = 2 * c * cos θ by ring]
  ring

open Real in
lemma weyl_m1 (c : ℝ) :
    ∫ g, χ g * Real.exp (c * χ g) ∂(probHaar SU2Group) = 2 / π * (2 * hbK 2 (2 * c)) := by
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun y : ℝ ↦ y * Real.exp (c * y))
    (by fun_prop)
  rw [h]
  congr 1
  unfold hbK
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show c * (2 * cos θ) = 2 * c * cos θ by ring]
  ring

open Real in
lemma weyl_m2 (c : ℝ) :
    ∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      2 / π * (4 * (hbJ 2 (2 * c) - hbJ 4 (2 * c))) := by
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun y : ℝ ↦ y ^ 2 * Real.exp (c * y))
    (by fun_prop)
  rw [h]
  congr 1
  unfold hbJ
  rw [← intervalIntegral.integral_sub ((cont_J 2 (2 * c)).intervalIntegrable _ _)
    ((cont_J 4 (2 * c)).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show c * (2 * cos θ) = 2 * c * cos θ by ring]
  linear_combination (4 * Real.exp (2 * c * cos θ) * sin θ ^ 2) * (Real.cos_sq' θ)

/-- **The two inequalities of the class weight**, from the analytic core: with
`m₀, m₁, m₂` the moments of the trace under `exp (c χ)`, `c ≥ 0`:
`m₀ m₂ - m₁² ≤ m₀²` and `m₀ ≤ m₂`. -/
lemma class_moments {c : ℝ} (hc : 0 ≤ c) :
    (∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group)) *
        (∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group)) -
      (∫ g, χ g * Real.exp (c * χ g) ∂(probHaar SU2Group)) ^ 2 ≤
      (∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group)) ^ 2 ∧
    ∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group) ≤
      ∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group) ∧
    0 < ∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group) := by
  rw [weyl_m0, weyl_m1, weyl_m2]
  have hκ : (0 : ℝ) ≤ 2 * c := by linarith
  have hV3 := variance_le hκ
  have hV1 := four_J4_le (2 * c)
  have hK2 : hbK 2 (2 * c) = 2 * c * hbJ 4 (2 * c) / 3 := by
    have h := ibp_a 2 (2 * c)
    norm_num at h
    linarith
  have hJ2 := J_pos 2 (2 * c)
  have hπ : (0 : ℝ) < 2 / Real.pi := div_pos two_pos Real.pi_pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 / Real.pi := ⟨_, rfl⟩
  rw [← hq] at hπ ⊢
  rw [hK2]
  refine ⟨?_, ?_, mul_pos hπ hJ2⟩
  · have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    have h4 : 4 * (hbJ 2 (2 * c) * (hbJ 2 (2 * c) - hbJ 4 (2 * c)) -
        (2 * c * hbJ 4 (2 * c) / 3) ^ 2) ≤ hbJ 2 (2 * c) ^ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hq2
    nlinarith [h5]
  · have h6 : hbJ 2 (2 * c) ≤ 4 * (hbJ 2 (2 * c) - hbJ 4 (2 * c)) := by linarith
    exact mul_le_mul_of_nonneg_left h6 hπ.le

/-- **HR1, THE VARIANCE UNDER A CLASS WEIGHT.** For `c ≥ 0`, real `a`, `b` and a member `x` of
trace zero: under the weight `exp (c χ)` the function `a χ + b χ (x ·)` has variance at most
`a² + b²`. Written with no division. -/
theorem class_variance_le {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) {x : SU2Group} (hx : χ x = 0) :
    (∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group)) *
        (∫ g, (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group)) -
      (∫ g, (a * χ g + b * χ (x * g)) * Real.exp (c * χ g) ∂(probHaar SU2Group)) ^ 2 ≤
      (a ^ 2 + b ^ 2) * (∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group)) ^ 2 := by
  have hexp : Continuous fun y : ℝ ↦ Real.exp (c * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hw : Continuous fun g : SU2Group ↦ Real.exp (c * χ g) := hexp.comp continuous_chi
  have hcx : Continuous fun g : SU2Group ↦ χ (x * g) :=
    continuous_chi.comp (continuous_const_mul x)
  -- the two odd integrals vanish
  have hn1 : ∫ g, χ (x * g) * Real.exp (c * χ g) ∂(probHaar SU2Group) = 0 :=
    haar_integral_eq_zero_of_odd (hcx.mul hw) fun g ↦ by
      rw [chi_mul_inv_of_traceless hx, charPlaq_inv SU2Group su2FundRep g]
      ring
  have hn11 : ∫ g, χ g * χ (x * g) * Real.exp (c * χ g) ∂(probHaar SU2Group) = 0 :=
    haar_integral_eq_zero_of_odd ((continuous_chi.mul hcx).mul hw) fun g ↦ by
      rw [chi_mul_inv_of_traceless hx, charPlaq_inv SU2Group su2FundRep g]
      ring
  -- the transverse second moment
  have hn2 := haar_second_moment_traceless hexp hx
  have i0 : Integrable (fun g : SU2Group ↦ Real.exp (c * χ g)) (probHaar SU2Group) :=
    integrable_haar hw
  have i1 : Integrable (fun g : SU2Group ↦ χ g * Real.exp (c * χ g)) (probHaar SU2Group) :=
    integrable_haar (continuous_chi.mul hw)
  have i2 : Integrable (fun g : SU2Group ↦ χ g ^ 2 * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((continuous_chi.pow 2).mul hw)
  have j1 : Integrable (fun g : SU2Group ↦ χ (x * g) * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar (hcx.mul hw)
  have j11 : Integrable (fun g : SU2Group ↦ χ g * χ (x * g) * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((continuous_chi.mul hcx).mul hw)
  have j2 : Integrable (fun g : SU2Group ↦ χ (x * g) ^ 2 * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((hcx.pow 2).mul hw)
  -- `∫ (4 - χ²) w = 4 m₀ - m₂`
  have h4 : ∫ g, (4 - χ g ^ 2) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      4 * (∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group)) -
        ∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group) := by
    have hfun : (fun g : SU2Group ↦ (4 - χ g ^ 2) * Real.exp (c * χ g)) =
        fun g ↦ 4 * Real.exp (c * χ g) - χ g ^ 2 * Real.exp (c * χ g) := by
      funext g
      ring
    rw [hfun, integral_sub (i0.const_mul 4) i2, integral_const_mul]
  -- the first moment of the combination
  have hfirst : ∫ g, (a * χ g + b * χ (x * g)) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      a * ∫ g, χ g * Real.exp (c * χ g) ∂(probHaar SU2Group) := by
    have hfun : (fun g : SU2Group ↦ (a * χ g + b * χ (x * g)) * Real.exp (c * χ g)) =
        fun g ↦ a * (χ g * Real.exp (c * χ g)) + b * (χ (x * g) * Real.exp (c * χ g)) := by
      funext g
      ring
    rw [hfun, integral_add (i1.const_mul a) (j1.const_mul b), integral_const_mul,
      integral_const_mul, hn1, mul_zero, add_zero]
  -- the second moment of the combination
  have hsecond : ∫ g, (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (c * χ g)
        ∂(probHaar SU2Group) =
      a ^ 2 * (∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group)) +
        b ^ 2 * (∫ g, χ (x * g) ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group)) := by
    have hfun : (fun g : SU2Group ↦ (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (c * χ g)) =
        fun g ↦ a ^ 2 * (χ g ^ 2 * Real.exp (c * χ g)) +
          2 * a * b * (χ g * χ (x * g) * Real.exp (c * χ g)) +
          b ^ 2 * (χ (x * g) ^ 2 * Real.exp (c * χ g)) := by
      funext g
      ring
    have k12 : Integrable (fun g : SU2Group ↦ a ^ 2 * (χ g ^ 2 * Real.exp (c * χ g)) +
        2 * a * b * (χ g * χ (x * g) * Real.exp (c * χ g))) (probHaar SU2Group) :=
      (i2.const_mul _).add (j11.const_mul _)
    rw [hfun, integral_add k12 (j2.const_mul _),
      integral_add (i2.const_mul _) (j11.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hn11, mul_zero, add_zero]
  obtain ⟨hA, hB, hm0⟩ := class_moments hc
  rw [hfirst, hsecond, hn2, h4]
  obtain ⟨m0, hm0def⟩ : ∃ m0 : ℝ, m0 = ∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group) :=
    ⟨_, rfl⟩
  obtain ⟨m1, hm1def⟩ : ∃ m1 : ℝ, m1 = ∫ g, χ g * Real.exp (c * χ g) ∂(probHaar SU2Group) :=
    ⟨_, rfl⟩
  obtain ⟨m2, hm2def⟩ : ∃ m2 : ℝ,
      m2 = ∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group) := ⟨_, rfl⟩
  rw [← hm0def, ← hm1def, ← hm2def] at hA
  rw [← hm0def, ← hm2def] at hB
  rw [← hm0def] at hm0
  rw [← hm0def, ← hm1def, ← hm2def]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have e1 := mul_le_mul_of_nonneg_left hA ha2
  have e2 : 0 ≤ b ^ 2 * m0 * (m2 - m0) :=
    mul_nonneg (mul_nonneg hb2 hm0.le) (sub_nonneg.mpr hB)
  nlinarith [e1, e2]

/-- **HR2, THE VARIANCE OF A PAIRING.** For matrices `B`, `D` of the shape and `t ≥ 0`: under
the weight `exp (t · pr B)` on SU(2) with Haar measure, the pairing `pr D` has variance at most
`qn D`. Written with no division. -/
theorem su2_variance_le {B D : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (hD : QShape D)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ g, Real.exp (t * pr B g) ∂(probHaar SU2Group)) *
        (∫ g, pr D g ^ 2 * Real.exp (t * pr B g) ∂(probHaar SU2Group)) -
      (∫ g, pr D g * Real.exp (t * pr B g) ∂(probHaar SU2Group)) ^ 2 ≤
      qn D * (∫ g, Real.exp (t * pr B g) ∂(probHaar SU2Group)) ^ 2 := by
  obtain ⟨r, u, hr, -, hBu⟩ := exists_polar hB
  -- the pairing with `B` is `r χ (u ·)`
  have hprB : ∀ g, pr B g = r * χ (u * g) := fun g ↦ by
    rw [hBu, pr_smul, pr_rho]
  -- the translated matrix and its split
  have hD' : QShape (D * su2FundRep.ρ u⁻¹) := qShape_mul hD (qShape_rho u⁻¹)
  have hqn : qn (D * su2FundRep.ρ u⁻¹) = qn D := by
    rw [qn_mul hD (qShape_rho u⁻¹), qn_rho, mul_one]
  obtain ⟨b, x, -, hb2, hx, hD0⟩ :=
    exists_traceless_polar (qShape_sub_re hD') (sub_re_re (D * su2FundRep.ρ u⁻¹))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((D * su2FundRep.ρ u⁻¹) 0 0).re := ⟨_, rfl⟩
  have hprD : ∀ g, pr D (u⁻¹ * g) = a * χ g + b * χ (x * g) := fun g ↦ by
    rw [pr_mul_left, pr_split, hD0, pr_smul, pr_rho, ← ha]
  have hab : a ^ 2 + b ^ 2 = qn D := by
    rw [hb2, qn_sub_re, hqn, ← ha]
    ring
  -- translate the three integrals by `u⁻¹`
  have hcB : Continuous fun g : SU2Group ↦ Real.exp (t * pr B g) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pr B))
  have hmap := probHaar_mul_left SU2Group u⁻¹
  have hφ : Continuous fun g : SU2Group ↦ u⁻¹ * g := continuous_const_mul u⁻¹
  have hw : ∀ g, Real.exp (t * pr B (u⁻¹ * g)) = Real.exp (t * r * χ g) := fun g ↦ by
    rw [hprB, mul_inv_cancel_left, mul_assoc]
  have e0 : ∫ g, Real.exp (t * pr B g) ∂(probHaar SU2Group) =
      ∫ g, Real.exp (t * r * χ g) ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp hφ hmap hcB]
    exact integral_congr_ae (Filter.Eventually.of_forall hw)
  have hc1 : Continuous fun g : SU2Group ↦ pr D g * Real.exp (t * pr B g) :=
    (continuous_pr D).mul hcB
  have hc2 : Continuous fun g : SU2Group ↦ pr D g ^ 2 * Real.exp (t * pr B g) :=
    ((continuous_pr D).pow 2).mul hcB
  have e1 : ∫ g, pr D g * Real.exp (t * pr B g) ∂(probHaar SU2Group) =
      ∫ g, (a * χ g + b * χ (x * g)) * Real.exp (t * r * χ g) ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp hφ hmap hc1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have key : pr D (u⁻¹ * g) * Real.exp (t * pr B (u⁻¹ * g)) =
        (a * χ g + b * χ (x * g)) * Real.exp (t * r * χ g) := by rw [hprD, hw]
    exact key
  have e2 : ∫ g, pr D g ^ 2 * Real.exp (t * pr B g) ∂(probHaar SU2Group) =
      ∫ g, (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (t * r * χ g) ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp hφ hmap hc2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have key : pr D (u⁻¹ * g) ^ 2 * Real.exp (t * pr B (u⁻¹ * g)) =
        (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (t * r * χ g) := by rw [hprD, hw]
    exact key
  rw [e0, e1, e2, ← hab]
  exact class_variance_le (mul_nonneg ht hr) a b hx

/-! ### The law of a pair of coordinates of a member -/

/-- Weyl's angle integral in the variable `u = cos θ`. -/
lemma integral_weyl_subst {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ θ in (0 : ℝ)..Real.pi, F (2 * Real.cos θ) * Real.sin θ ^ 2 =
      ∫ u in (-1 : ℝ)..1, F (2 * u) * Real.sqrt (1 - u ^ 2) := by
  have hg : Continuous fun u : ℝ ↦ -(F (2 * u) * Real.sqrt (1 - u ^ 2)) :=
    ((hF.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).neg
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := Real.cos)
    (f' := fun θ ↦ -Real.sin θ) (g := fun u : ℝ ↦ -(F (2 * u) * Real.sqrt (1 - u ^ 2)))
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (Real.continuous_sin.neg.continuousOn) hg
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1,
    intervalIntegral.integral_neg, neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hs]
  change F (2 * Real.cos θ) * Real.sin θ ^ 2 =
    -(F (2 * Real.cos θ) * Real.sqrt (1 - Real.cos θ ^ 2)) * -Real.sin θ
  rw [hsq]
  ring

/-- The squared norm of `p + s x` for a member `x` of trace zero. -/
lemma qn_pair {x : SU2Group} (hx : χ x = 0) (p s : ℝ) :
    qn ((p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • su2FundRep.ρ x) =
      p ^ 2 + s ^ 2 := by
  have h0 : (su2FundRep.ρ x 0 0).re = 0 := by
    have h := chi_eq x
    rw [hx] at h
    linarith
  have h1 := qn_rho x
  unfold qn at h1 ⊢
  have e00 : ((p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • su2FundRep.ρ x) 0 0 =
      (p : ℂ) + (s : ℂ) * su2FundRep.ρ x 0 0 := by simp
  have e10 : ((p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • su2FundRep.ρ x) 1 0 =
      (s : ℂ) * su2FundRep.ρ x 1 0 := by simp
  rw [e00, e10]
  rw [Complex.normSq_apply, Complex.normSq_apply] at h1 ⊢
  have r1 : ((p : ℂ) + (s : ℂ) * su2FundRep.ρ x 0 0).re = p := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, h0, mul_zero, add_zero]
  have i1 : ((p : ℂ) + (s : ℂ) * su2FundRep.ρ x 0 0).im = s * (su2FundRep.ρ x 0 0).im := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  have r2 : ((s : ℂ) * su2FundRep.ρ x 1 0).re = s * (su2FundRep.ρ x 1 0).re :=
    Complex.re_ofReal_mul _ _
  have i2 : ((s : ℂ) * su2FundRep.ρ x 1 0).im = s * (su2FundRep.ρ x 1 0).im :=
    Complex.im_ofReal_mul _ _
  rw [r1, i1, r2, i2]
  rw [h0] at h1
  linear_combination (s ^ 2) * h1

lemma chi_half_mem (g : SU2Group) : χ g / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := coords_sq g
  have h2 : c0 g ^ 2 ≤ 1 := by nlinarith [sq_nonneg (c1 g), sq_nonneg (c2 g), sq_nonneg (c3 g)]
  have h3 := (Real.sq_le (by norm_num : (0 : ℝ) ≤ 1)).mp h2
  rw [Real.sqrt_one] at h3
  rw [chi_eq_c0]
  constructor <;> linarith [h3.1, h3.2]

/-- **The exponential case**, by a translation of Haar measure and the disk identity. -/
lemma pair_exp {x : SU2Group} (hx : χ x = 0) (p s : ℝ) :
    ∫ g, Real.exp (p * χ g + s * χ (x * g)) ∂(probHaar SU2Group) =
      1 / Real.pi * ∫ u in (-1 : ℝ)..1, Real.exp (2 * p * u) * Psi (2 * s) (1 - u ^ 2) := by
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M = (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • su2FundRep.ρ x := ⟨_, rfl⟩
  have hM : QShape M := by
    rw [hMdef]
    exact qShape_add (qShape_smul qShape_one p) (qShape_smul (qShape_rho x) s)
  have hpr : ∀ g, pr M g = p * χ g + s * χ (x * g) := fun g ↦ by
    rw [hMdef, pr_add, pr_smul, pr_one, pr_smul, pr_rho]
  have hq : qn M = p ^ 2 + s ^ 2 := by
    rw [hMdef]
    exact qn_pair hx p s
  obtain ⟨r, u, hr, hr2, hMu⟩ := exists_polar hM
  have hprM : ∀ g, pr M g = r * χ (u * g) := fun g ↦ by
    rw [hMu, pr_smul, pr_rho]
  have hcF : Continuous fun g : SU2Group ↦ Real.exp (r * χ g) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_chi)
  have e1 : ∫ g, Real.exp (p * χ g + s * χ (x * g)) ∂(probHaar SU2Group) =
      ∫ g, Real.exp (r * χ g) ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp (φ := fun g : SU2Group ↦ u * g) (continuous_const_mul u)
      (probHaar_mul_left SU2Group u) hcF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change Real.exp (p * χ g + s * χ (x * g)) = Real.exp (r * χ (u * g))
    rw [← hpr, hprM]
  have e2 : ∫ g, Real.exp (r * χ g) ∂(probHaar SU2Group) =
      2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (r * (2 * Real.cos θ)) * Real.sin θ ^ 2 :=
    Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (fun y : ℝ ↦ Real.exp (r * y))
      (by fun_prop)
  have e3 : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (r * (2 * Real.cos θ)) * Real.sin θ ^ 2 =
      ∫ v in (-1 : ℝ)..1, Real.exp (r * (2 * v)) * Real.sqrt (1 - v ^ 2) :=
    integral_weyl_subst (F := fun y : ℝ ↦ Real.exp (r * y)) (by fun_prop)
  have hrad : Real.sqrt ((2 * p) ^ 2 + (2 * s) ^ 2) = 2 * r := by
    have h4 : (2 * p) ^ 2 + (2 * s) ^ 2 = (2 * r) ^ 2 := by
      have h5 := hr2
      rw [hq] at h5
      nlinarith [h5]
    rw [h4, Real.sqrt_sq (by linarith)]
  have e4 := psi_rotation (2 * p) (2 * s)
  rw [hrad] at e4
  rw [e1, e2, e3, e4, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  change 2 / Real.pi * (Real.exp (r * (2 * v)) * Real.sqrt (1 - v ^ 2)) =
    1 / Real.pi * (Real.exp (2 * r * v) * Psi 0 (1 - v ^ 2))
  rw [Psi_zero_eq, show r * (2 * v) = 2 * r * v by ring]
  ring

/-- The monomials of `exp (χ / 2)`. -/
lemma pair_mono {x : SU2Group} (hx : χ x = 0) (s : ℝ) (n : ℕ) :
    ∫ g, Real.exp (χ g / 2) ^ n * Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) =
      1 / Real.pi * ∫ u in (-1 : ℝ)..1, Real.exp u ^ n * Psi (2 * s) (1 - u ^ 2) := by
  have h := pair_exp hx ((n : ℝ) / 2) s
  have hL : ∫ g, Real.exp (χ g / 2) ^ n * Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) =
      ∫ g, Real.exp ((n : ℝ) / 2 * χ g + s * χ (x * g)) ∂(probHaar SU2Group) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      change Real.exp (χ g / 2) ^ n * Real.exp (s * χ (x * g)) =
        Real.exp ((n : ℝ) / 2 * χ g + s * χ (x * g))
      rw [Real.exp_add, ← Real.exp_nat_mul, show (n : ℝ) * (χ g / 2) = (n : ℝ) / 2 * χ g by ring])
  have hR : ∫ u in (-1 : ℝ)..1, Real.exp u ^ n * Psi (2 * s) (1 - u ^ 2) =
      ∫ u in (-1 : ℝ)..1, Real.exp (2 * ((n : ℝ) / 2) * u) * Psi (2 * s) (1 - u ^ 2) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [← Real.exp_nat_mul, show 2 * ((n : ℝ) / 2) * u = (n : ℝ) * u by ring]
  rw [hL, hR, h]

/-- The polynomials in `exp (χ / 2)`. -/
lemma pair_poly {x : SU2Group} (hx : χ x = 0) (s : ℝ) (P : Polynomial ℝ) :
    ∫ g, P.eval (Real.exp (χ g / 2)) * Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) =
      1 / Real.pi * ∫ u in (-1 : ℝ)..1, P.eval (Real.exp u) * Psi (2 * s) (1 - u ^ 2) := by
  have hcW : Continuous fun g : SU2Group ↦ Real.exp (s * χ (x * g)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_chi.comp (continuous_const_mul x)))
  have hcE : Continuous fun g : SU2Group ↦ Real.exp (χ g / 2) :=
    Real.continuous_exp.comp (continuous_chi.div_const 2)
  have hcC : Continuous fun u : ℝ ↦ Psi (2 * s) (1 - u ^ 2) :=
    (continuous_Psi (2 * s)).comp (continuous_const.sub (continuous_id.pow 2))
  induction P using Polynomial.induction_on with
  | C a =>
    have h := pair_mono hx s 0
    simp only [pow_zero, one_mul] at h
    simp only [Polynomial.eval_C]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, h]
    ring
  | add p q hp hq =>
    have hip : Integrable (fun g : SU2Group ↦
        p.eval (Real.exp (χ g / 2)) * Real.exp (s * χ (x * g))) (probHaar SU2Group) :=
      integrable_haar ((p.continuous.comp hcE).mul hcW)
    have hiq : Integrable (fun g : SU2Group ↦
        q.eval (Real.exp (χ g / 2)) * Real.exp (s * χ (x * g))) (probHaar SU2Group) :=
      integrable_haar ((q.continuous.comp hcE).mul hcW)
    have hjp : IntervalIntegrable (fun u : ℝ ↦ p.eval (Real.exp u) * Psi (2 * s) (1 - u ^ 2))
        volume (-1) 1 := ((p.continuous.comp Real.continuous_exp).mul hcC).intervalIntegrable _ _
    have hjq : IntervalIntegrable (fun u : ℝ ↦ q.eval (Real.exp u) * Psi (2 * s) (1 - u ^ 2))
        volume (-1) 1 := ((q.continuous.comp Real.continuous_exp).mul hcC).intervalIntegrable _ _
    simp only [Polynomial.eval_add, add_mul]
    rw [integral_add hip hiq, intervalIntegral.integral_add hjp hjq, hp, hq]
    ring
  | monomial n a _ =>
    have h := pair_mono hx s (n + 1)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_assoc]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, h]
    ring

/-- **PL, THE LAW OF A PAIR.** For a member `x` of trace zero, a real `s` and a continuous `H`:
the Haar integral of `H (χ g) · exp (s χ (x g))` is the integral of `H (2u) Psi (2s) (1 - u²)`
over `[-1, 1]`, divided by `π`. The two coordinates `(χ g / 2, χ (x g) / 2)` of a Haar member
are uniform on the unit disk. -/
theorem pair_law {x : SU2Group} (hx : χ x = 0) (s : ℝ) {H : ℝ → ℝ} (hH : Continuous H) :
    ∫ g, H (χ g) * Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) =
      1 / Real.pi * ∫ u in (-1 : ℝ)..1, H (2 * u) * Psi (2 * s) (1 - u ^ 2) := by
  have hcW : Continuous fun g : SU2Group ↦ Real.exp (s * χ (x * g)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_chi.comp (continuous_const_mul x)))
  have hcE : Continuous fun g : SU2Group ↦ Real.exp (χ g / 2) :=
    Real.continuous_exp.comp (continuous_chi.div_const 2)
  have hcC : Continuous fun u : ℝ ↦ Psi (2 * s) (1 - u ^ 2) :=
    (continuous_Psi (2 * s)).comp (continuous_const.sub (continuous_id.pow 2))
  have hπ := Real.pi_pos
  have hπ0 : (0 : ℝ) ≤ 1 / Real.pi := by positivity
  obtain ⟨m1, hm1⟩ : ∃ m1 : ℝ, m1 = ∫ g, Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) :=
    ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2 : ℝ, m2 = ∫ u in (-1 : ℝ)..1, Psi (2 * s) (1 - u ^ 2) := ⟨_, rfl⟩
  have hm10 : 0 ≤ m1 := by
    rw [hm1]
    exact integral_nonneg fun g ↦ (Real.exp_pos _).le
  have hm20 : 0 ≤ m2 := by
    rw [hm2]
    exact intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ Psi_nonneg _ _
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ,
      L1 = ∫ g, H (χ g) * Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ,
      L2 = ∫ u in (-1 : ℝ)..1, H (2 * u) * Psi (2 * s) (1 - u ^ 2) := ⟨_, rfl⟩
  have hcH : Continuous fun g : SU2Group ↦ H (χ g) * Real.exp (s * χ (x * g)) :=
    (hH.comp continuous_chi).mul hcW
  have hcHu : Continuous fun u : ℝ ↦ H (2 * u) * Psi (2 * s) (1 - u ^ 2) :=
    (hH.comp (continuous_const.mul continuous_id)).mul hcC
  have key : ∀ ε : ℝ, 0 < ε → |L1 - 1 / Real.pi * L2| ≤ ε * (m1 + 1 / Real.pi * m2) := by
    intro ε hε
    have hfc : ContinuousOn (fun y : ℝ ↦ H (2 * Real.log y))
        (Set.Icc (Real.exp (-1)) (Real.exp 1)) := by
      refine hH.comp_continuousOn (continuousOn_const.mul
        (Real.continuousOn_log.mono fun y hy ↦ ?_))
      exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) hy.1)
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (Real.exp (-1)) (Real.exp 1)
      (fun y : ℝ ↦ H (2 * Real.log y)) hfc ε hε
    have hPu : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval (Real.exp u) - H (2 * u)| ≤ ε := by
      intro u hu
      have hmem : Real.exp u ∈ Set.Icc (Real.exp (-1)) (Real.exp 1) :=
        ⟨Real.exp_le_exp.mpr hu.1, Real.exp_le_exp.mpr hu.2⟩
      have h := hP (Real.exp u) hmem
      rw [Real.log_exp] at h
      exact h.le
    have hpoly := pair_poly hx s P
    obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ, A1 = ∫ g, P.eval (Real.exp (χ g / 2)) *
        Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) := ⟨_, rfl⟩
    obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = ∫ u in (-1 : ℝ)..1,
        P.eval (Real.exp u) * Psi (2 * s) (1 - u ^ 2) := ⟨_, rfl⟩
    rw [← hA1, ← hA2] at hpoly
    have hcP : Continuous fun g : SU2Group ↦
        P.eval (Real.exp (χ g / 2)) * Real.exp (s * χ (x * g)) :=
      (P.continuous.comp hcE).mul hcW
    have hcPu : Continuous fun u : ℝ ↦ P.eval (Real.exp u) * Psi (2 * s) (1 - u ^ 2) :=
      (P.continuous.comp Real.continuous_exp).mul hcC
    have hE1 : |L1 - A1| ≤ ε * m1 := by
      rw [hL1, hA1, hm1, ← integral_sub (integrable_haar hcH) (integrable_haar hcP),
        ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((integrable_haar hcW).const_mul ε)
        (Filter.Eventually.of_forall fun g ↦ ?_)
      change ‖H (χ g) * Real.exp (s * χ (x * g)) -
        P.eval (Real.exp (χ g / 2)) * Real.exp (s * χ (x * g))‖ ≤ ε * Real.exp (s * χ (x * g))
      have h2 := hPu (χ g / 2) (chi_half_mem g)
      rw [show 2 * (χ g / 2) = χ g by ring] at h2
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_sub_comm]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hE2 : |A2 - L2| ≤ ε * m2 := by
      rw [hA2, hL2, hm2, ← intervalIntegral.integral_sub (hcPu.intervalIntegrable _ _)
        (hcHu.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((hcPu.sub hcHu).abs).intervalIntegrable _ _)
        ((hcC.intervalIntegrable _ _).const_mul ε) fun u hu ↦ ?_
      change |P.eval (Real.exp u) * Psi (2 * s) (1 - u ^ 2) -
        H (2 * u) * Psi (2 * s) (1 - u ^ 2)| ≤ ε * Psi (2 * s) (1 - u ^ 2)
      rw [← sub_mul, abs_mul, abs_of_nonneg (Psi_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hPu u hu) (Psi_nonneg _ _)
    have hsplit : L1 - 1 / Real.pi * L2 = (L1 - A1) + 1 / Real.pi * (A2 - L2) := by
      rw [hpoly]
      ring
    have htri : |L1 - 1 / Real.pi * L2| ≤ |L1 - A1| + 1 / Real.pi * |A2 - L2| := by
      rw [hsplit]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg hπ0]
    calc |L1 - 1 / Real.pi * L2| ≤ |L1 - A1| + 1 / Real.pi * |A2 - L2| := htri
      _ ≤ ε * m1 + 1 / Real.pi * (ε * m2) :=
          add_le_add hE1 (mul_le_mul_of_nonneg_left hE2 hπ0)
      _ = ε * (m1 + 1 / Real.pi * m2) := by ring
  rw [← hL1, ← hL2]
  by_contra hne
  have hK : 0 ≤ m1 + 1 / Real.pi * m2 := add_nonneg hm10 (mul_nonneg hπ0 hm20)
  have hpos : 0 < |L1 - 1 / Real.pi * L2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = |L1 - 1 / Real.pi * L2| := ⟨_, rfl⟩
  rw [← hd] at hpos
  have h := key (d / (2 * (m1 + 1 / Real.pi * m2 + 1))) (by positivity)
  rw [← hd] at h
  have hK1 : 0 < 2 * (m1 + 1 / Real.pi * m2 + 1) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hK1] at h
  nlinarith [mul_nonneg hpos.le hK, hpos]

/-! ### The mean absolute deviation of a pairing -/

/-- A class integrand against a tilted weight, after a translation. -/
lemma class_tilt_integral {x h : SU2Group} (hx : χ x = 0) {c p s : ℝ}
    (hw : ∀ g : SU2Group, c * χ (h⁻¹ * g) = p * χ g + s * χ (x * g)) {H : ℝ → ℝ}
    (hH : Continuous H) :
    ∫ g, H (χ (h * g)) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      1 / Real.pi * ∫ u in (-1 : ℝ)..1,
        H (2 * u) * Real.exp (p * (2 * u)) * Psi (2 * s) (1 - u ^ 2) := by
  have hcΦ : Continuous fun g : SU2Group ↦ H (χ (h * g)) * Real.exp (c * χ g) :=
    (hH.comp (continuous_chi.comp (continuous_const_mul h))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_chi))
  have e1 := haar_integral_comp (φ := fun g : SU2Group ↦ h⁻¹ * g) (continuous_const_mul h⁻¹)
    (probHaar_mul_left SU2Group h⁻¹) hcΦ
  have hHp : Continuous fun y : ℝ ↦ H y * Real.exp (p * y) :=
    hH.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have e2 := pair_law hx s hHp
  rw [← e1]
  have e3 : ∫ g, H (χ (h * (h⁻¹ * g))) * Real.exp (c * χ (h⁻¹ * g)) ∂(probHaar SU2Group) =
      ∫ g, H (χ g) * Real.exp (p * χ g) * Real.exp (s * χ (x * g)) ∂(probHaar SU2Group) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      change H (χ (h * (h⁻¹ * g))) * Real.exp (c * χ (h⁻¹ * g)) =
        H (χ g) * Real.exp (p * χ g) * Real.exp (s * χ (x * g))
      rw [mul_inv_cancel_left, hw g, Real.exp_add]
      ring)
  exact e3.trans e2

/-- **CM1, THE MEAN ABSOLUTE DEVIATION UNDER A CLASS WEIGHT.** For real `c`, `a`, `b` and a
member `x` of trace zero: under the weight `exp (c χ)` the function `a χ + b χ (x ·)` has mean
absolute deviation at most `(8 / (3π)) √(a² + b²)`. Written with no division. -/
theorem class_mad_le (c a b : ℝ) {x : SU2Group} (hx : χ x = 0) :
    ∫ g, |(∫ g', Real.exp (c * χ g') ∂(probHaar SU2Group)) * (a * χ g + b * χ (x * g)) -
          ∫ g', (a * χ g' + b * χ (x * g')) * Real.exp (c * χ g') ∂(probHaar SU2Group)| *
        Real.exp (c * χ g) ∂(probHaar SU2Group) ≤
      8 / (3 * Real.pi) * Real.sqrt (a ^ 2 + b ^ 2) *
        (∫ g', Real.exp (c * χ g') ∂(probHaar SU2Group)) ^ 2 := by
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M = (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • su2FundRep.ρ x := ⟨_, rfl⟩
  have hM : QShape M := by
    rw [hMdef]
    exact qShape_add (qShape_smul qShape_one a) (qShape_smul (qShape_rho x) b)
  have hprM : ∀ g, pr M g = a * χ g + b * χ (x * g) := fun g ↦ by
    rw [hMdef, pr_add, pr_smul, pr_one, pr_smul, pr_rho]
  have hq : qn M = a ^ 2 + b ^ 2 := by
    rw [hMdef]
    exact qn_pair hx a b
  obtain ⟨r, h, hr, hr2, hMh⟩ := exists_polar hM
  rw [hq] at hr2
  have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) = r := by
    rw [← hr2, Real.sqrt_sq hr]
  have hpair : ∀ g, a * χ g + b * χ (x * g) = r * χ (h * g) := fun g ↦ by
    rw [← hprM, hMh, pr_smul, pr_rho]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ g', Real.exp (c * χ g') ∂(probHaar SU2Group) := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, N1 = ∫ g', (a * χ g' + b * χ (x * g')) *
      Real.exp (c * χ g') ∂(probHaar SU2Group) := ⟨_, rfl⟩
  rw [← hZ, ← hN1, hsqrt]
  have hπ := Real.pi_pos
  rcases hr.eq_or_lt with hr0 | hrpos
  · -- `r = 0`: the pairing vanishes
    have hzero : ∀ g, a * χ g + b * χ (x * g) = 0 := fun g ↦ by
      rw [hpair, ← hr0, zero_mul]
    have hN0 : N1 = 0 := by
      rw [hN1]
      simp only [hzero, zero_mul, integral_zero]
    have hL0 : ∫ g, |Z * (a * χ g + b * χ (x * g)) - N1| * Real.exp (c * χ g)
        ∂(probHaar SU2Group) = 0 := by
      simp only [hzero, hN0, mul_zero, sub_zero, abs_zero, zero_mul, integral_zero]
    rw [hL0, ← hr0, mul_zero, zero_mul]
  · -- the translation that turns the pairing into `r χ`
    have hinv : ∀ g : SU2Group, r * χ (h⁻¹ * g) = a * χ g - b * χ (x * g) := fun g ↦ by
      have e1 : χ (h⁻¹ * g) = χ (h * g⁻¹) := by
        rw [← charPlaq_inv SU2Group su2FundRep (h⁻¹ * g), mul_inv_rev, inv_inv,
          ← charPlaq_conj SU2Group su2FundRep g⁻¹ (h * g⁻¹)]
        congr 1
        group
      rw [e1, ← hpair g⁻¹, charPlaq_inv SU2Group su2FundRep g, chi_mul_inv_of_traceless hx g]
      ring
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = c * a / r := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = -(c * b / r) := ⟨_, rfl⟩
    have hw : ∀ g : SU2Group, c * χ (h⁻¹ * g) = p * χ g + s * χ (x * g) := fun g ↦ by
      have h2 : p * χ g + s * χ (x * g) = c * (a * χ g - b * χ (x * g)) / r := by
        rw [hp, hs]
        ring
      rw [h2, ← hinv g, mul_div_assoc, mul_div_cancel_left₀ _ hrpos.ne']
    -- the three integrals on the interval
    obtain ⟨Zt, hZt⟩ : ∃ Zt : ℝ, Zt = ∫ v in (-1 : ℝ)..1,
        Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2) := ⟨_, rfl⟩
    obtain ⟨Nt, hNt⟩ : ∃ Nt : ℝ, Nt = ∫ v in (-1 : ℝ)..1,
        v * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2)) := ⟨_, rfl⟩
    have hZeq : Z = 1 / Real.pi * Zt := by
      have e := class_tilt_integral hx hw (H := fun _ ↦ (1 : ℝ)) continuous_const
      rw [hZ, hZt]
      have eL : ∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group) =
          ∫ g, (1 : ℝ) * Real.exp (c * χ g) ∂(probHaar SU2Group) :=
        integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (one_mul _).symm)
      rw [eL, e]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [one_mul, show p * (2 * v) = 2 * p * v by ring]
    have hNeq : N1 = 2 * r / Real.pi * Nt := by
      have e := class_tilt_integral hx hw (H := fun y ↦ r * y)
        (continuous_const.mul continuous_id)
      rw [hN1, hNt]
      have eL : ∫ g, (a * χ g + b * χ (x * g)) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
          ∫ g, r * χ (h * g) * Real.exp (c * χ g) ∂(probHaar SU2Group) :=
        integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
          change (a * χ g + b * χ (x * g)) * Real.exp (c * χ g) =
            r * χ (h * g) * Real.exp (c * χ g)
          rw [hpair])
      have eR : 2 * r / Real.pi * ∫ v in (-1 : ℝ)..1,
            v * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2)) =
          1 / Real.pi * ∫ v in (-1 : ℝ)..1,
            2 * r * (v * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2))) := by
        rw [intervalIntegral.integral_const_mul (2 * r)]
        ring
      rw [eL, e, eR]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [show p * (2 * v) = 2 * p * v by ring]
      ring
    have hLeq : ∫ g, |Z * (a * χ g + b * χ (x * g)) - N1| * Real.exp (c * χ g)
        ∂(probHaar SU2Group) =
        1 / Real.pi * (2 * r / Real.pi * ∫ v in (-1 : ℝ)..1,
          |Zt * v - Nt| * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2))) := by
      have e := class_tilt_integral hx hw (H := fun y ↦ |Z * (r * y) - N1|)
        ((continuous_const.mul (continuous_const.mul continuous_id)).sub continuous_const).abs
      have eL : ∫ g, |Z * (a * χ g + b * χ (x * g)) - N1| * Real.exp (c * χ g)
          ∂(probHaar SU2Group) =
          ∫ g, |Z * (r * χ (h * g)) - N1| * Real.exp (c * χ g) ∂(probHaar SU2Group) :=
        integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
          change |Z * (a * χ g + b * χ (x * g)) - N1| * Real.exp (c * χ g) =
            |Z * (r * χ (h * g)) - N1| * Real.exp (c * χ g)
          rw [hpair])
      have eR : 2 * r / Real.pi * ∫ v in (-1 : ℝ)..1,
            |Zt * v - Nt| * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2)) =
          ∫ v in (-1 : ℝ)..1, 2 * r / Real.pi *
            (|Zt * v - Nt| * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2))) :=
        (intervalIntegral.integral_const_mul _ _).symm
      rw [eL, e, eR]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      have habs : |Z * (r * (2 * v)) - N1| = 2 * r / Real.pi * |Zt * v - Nt| := by
        have hfac : Z * (r * (2 * v)) - N1 = 2 * r / Real.pi * (Zt * v - Nt) := by
          rw [hZeq, hNeq]
          ring
        rw [hfac, abs_mul,
          abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hr) hπ.le)]
      rw [habs, show p * (2 * v) = 2 * p * v by ring]
      ring
    have hcore := mad_core (2 * s) (2 * p)
    rw [← hZt, ← hNt] at hcore
    rw [hLeq, hZeq]
    have hfac0 : 0 ≤ 1 / Real.pi * (2 * r / Real.pi) := by positivity
    calc 1 / Real.pi * (2 * r / Real.pi * ∫ v in (-1 : ℝ)..1,
          |Zt * v - Nt| * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2)))
        = 1 / Real.pi * (2 * r / Real.pi) * ∫ v in (-1 : ℝ)..1,
          |Zt * v - Nt| * (Real.exp (2 * p * v) * Psi (2 * s) (1 - v ^ 2)) := by ring
      _ ≤ 1 / Real.pi * (2 * r / Real.pi) * (4 / (3 * Real.pi) * Zt ^ 2) :=
          mul_le_mul_of_nonneg_left hcore hfac0
      _ = 8 / (3 * Real.pi) * r * (1 / Real.pi * Zt) ^ 2 := by ring

/-- **CM2, THE MEAN ABSOLUTE DEVIATION OF A PAIRING.** For matrices `B`, `D` of the shape: under
the weight `exp (t · pr B)` on SU(2) with Haar measure, the pairing `pr D` has mean absolute
deviation at most `(8 / (3π)) √(qn D)`. Written with no division. -/
theorem su2_mad_le {B D : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (hD : QShape D) (t : ℝ) :
    ∫ g, |(∫ g', Real.exp (t * pr B g') ∂(probHaar SU2Group)) * pr D g -
          ∫ g', pr D g' * Real.exp (t * pr B g') ∂(probHaar SU2Group)| *
        Real.exp (t * pr B g) ∂(probHaar SU2Group) ≤
      8 / (3 * Real.pi) * Real.sqrt (qn D) *
        (∫ g', Real.exp (t * pr B g') ∂(probHaar SU2Group)) ^ 2 := by
  obtain ⟨r, u, -, -, hBu⟩ := exists_polar hB
  have hprB : ∀ g, pr B g = r * χ (u * g) := fun g ↦ by
    rw [hBu, pr_smul, pr_rho]
  have hD' : QShape (D * su2FundRep.ρ u⁻¹) := qShape_mul hD (qShape_rho u⁻¹)
  have hqn : qn (D * su2FundRep.ρ u⁻¹) = qn D := by
    rw [qn_mul hD (qShape_rho u⁻¹), qn_rho, mul_one]
  obtain ⟨b, x, -, hb2, hx, hD0⟩ :=
    exists_traceless_polar (qShape_sub_re hD') (sub_re_re (D * su2FundRep.ρ u⁻¹))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((D * su2FundRep.ρ u⁻¹) 0 0).re := ⟨_, rfl⟩
  have hprD : ∀ g, pr D (u⁻¹ * g) = a * χ g + b * χ (x * g) := fun g ↦ by
    rw [pr_mul_left, pr_split, hD0, pr_smul, pr_rho, ← ha]
  have hab : a ^ 2 + b ^ 2 = qn D := by
    rw [hb2, qn_sub_re, hqn, ← ha]
    ring
  have hcB : Continuous fun g : SU2Group ↦ Real.exp (t * pr B g) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pr B))
  have hmap := probHaar_mul_left SU2Group u⁻¹
  have hφ : Continuous fun g : SU2Group ↦ u⁻¹ * g := continuous_const_mul u⁻¹
  have hw : ∀ g, Real.exp (t * pr B (u⁻¹ * g)) = Real.exp (t * r * χ g) := fun g ↦ by
    rw [hprB, mul_inv_cancel_left, mul_assoc]
  have e0 : ∫ g, Real.exp (t * pr B g) ∂(probHaar SU2Group) =
      ∫ g, Real.exp (t * r * χ g) ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp hφ hmap hcB]
    exact integral_congr_ae (Filter.Eventually.of_forall hw)
  have hc1 : Continuous fun g : SU2Group ↦ pr D g * Real.exp (t * pr B g) :=
    (continuous_pr D).mul hcB
  have e1 : ∫ g, pr D g * Real.exp (t * pr B g) ∂(probHaar SU2Group) =
      ∫ g, (a * χ g + b * χ (x * g)) * Real.exp (t * r * χ g) ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp hφ hmap hc1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have key : pr D (u⁻¹ * g) * Real.exp (t * pr B (u⁻¹ * g)) =
        (a * χ g + b * χ (x * g)) * Real.exp (t * r * χ g) := by rw [hprD, hw]
    exact key
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ g', Real.exp (t * pr B g') ∂(probHaar SU2Group) := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ,
      N1 = ∫ g', pr D g' * Real.exp (t * pr B g') ∂(probHaar SU2Group) := ⟨_, rfl⟩
  rw [← hZ, ← hN1]
  have hc3 : Continuous fun g : SU2Group ↦ |Z * pr D g - N1| * Real.exp (t * pr B g) :=
    (((continuous_const.mul (continuous_pr D)).sub continuous_const).abs).mul hcB
  have e3 : ∫ g, |Z * pr D g - N1| * Real.exp (t * pr B g) ∂(probHaar SU2Group) =
      ∫ g, |Z * (a * χ g + b * χ (x * g)) - N1| * Real.exp (t * r * χ g)
        ∂(probHaar SU2Group) := by
    rw [← haar_integral_comp hφ hmap hc3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    have key : |Z * pr D (u⁻¹ * g) - N1| * Real.exp (t * pr B (u⁻¹ * g)) =
        |Z * (a * χ g + b * χ (x * g)) - N1| * Real.exp (t * r * χ g) := by rw [hprD, hw]
    exact key
  have hcm := class_mad_le (t * r) a b hx
  rw [e0] at hZ
  rw [e1] at hN1
  rw [← hZ, ← hN1, hab] at hcm
  rw [e3]
  exact hcm

/-- **CM3, THE SHARP TILT ON SU(2).** For matrices `A`, `D` of the shape and `t ≥ 0`, the laws
`∝ exp (t · pr A)` and `∝ exp (t · pr A + t · pr D)` differ by at most
`(8 / (3π)) t √(qn D)` in `L¹`. -/
theorem su2_l1_sharp {A D : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hD : QShape D) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ g, |Real.exp (t * pr A g) / (∫ g', Real.exp (t * pr A g') ∂(probHaar SU2Group)) -
        Real.exp (t * pr A g + t * pr D g) /
          (∫ g', Real.exp (t * pr A g' + t * pr D g') ∂(probHaar SU2Group))|
        ∂(probHaar SU2Group) ≤ 8 / (3 * Real.pi) * (t * Real.sqrt (qn D)) := by
  obtain ⟨CA, hCA⟩ := exists_abs_pr_le A
  obtain ⟨CD, hCD⟩ := exists_abs_pr_le D
  have hfm : Measurable fun g : SU2Group ↦ t * pr A g :=
    (continuous_const.mul (continuous_pr A)).measurable
  have hhm : Measurable fun g : SU2Group ↦ t * pr D g :=
    (continuous_const.mul (continuous_pr D)).measurable
  have hfb : ∀ g : SU2Group, |t * pr A g| ≤ t * CA := fun g ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hCA g) ht
  have hhb : ∀ g : SU2Group, |t * pr D g| ≤ t * CD := fun g ↦ by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hCD g) ht
  refine tilt_l1_le_of_mad (μ := probHaar SU2Group) hfm hhm hfb hhb fun τ _ ↦ ?_
  have hBτ : QShape (A + ((τ : ℝ) : ℂ) • D) := qShape_add hA (qShape_smul hD τ)
  have hwτ : ∀ g : SU2Group, t * pr A g + τ * (t * pr D g) =
      t * pr (A + ((τ : ℝ) : ℂ) • D) g := fun g ↦ by
    rw [pr_add, pr_smul]
    ring
  have hm := su2_mad_le hBτ hD t
  have e0 : ∫ g, Real.exp (t * pr A g + τ * (t * pr D g)) ∂(probHaar SU2Group) =
      ∫ g, Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g) ∂(probHaar SU2Group) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ congrArg Real.exp (hwτ g))
  have e1 : ∫ g, t * pr D g * Real.exp (t * pr A g + τ * (t * pr D g)) ∂(probHaar SU2Group) =
      t * ∫ g, pr D g * Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g)
        ∂(probHaar SU2Group) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change t * pr D g * Real.exp (t * pr A g + τ * (t * pr D g)) =
      t * (pr D g * Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g))
    rw [hwτ]
    ring
  rw [e0, e1]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = ∫ g, Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g) ∂(probHaar SU2Group) := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℝ, Z1 = ∫ g, pr D g *
      Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g) ∂(probHaar SU2Group) := ⟨_, rfl⟩
  rw [← hZ, ← hZ1] at hm ⊢
  have e2 : ∫ g, |Z * (t * pr D g) - t * Z1| * Real.exp (t * pr A g + τ * (t * pr D g))
      ∂(probHaar SU2Group) =
      t * ∫ g, |Z * pr D g - Z1| * Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g)
        ∂(probHaar SU2Group) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change |Z * (t * pr D g) - t * Z1| * Real.exp (t * pr A g + τ * (t * pr D g)) =
      t * (|Z * pr D g - Z1| * Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g))
    rw [hwτ, show Z * (t * pr D g) - t * Z1 = t * (Z * pr D g - Z1) by ring, abs_mul,
      abs_of_nonneg ht]
    ring
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_left hm ht
  calc t * ∫ g, |Z * pr D g - Z1| * Real.exp (t * pr (A + ((τ : ℝ) : ℂ) • D) g)
        ∂(probHaar SU2Group)
      ≤ t * (8 / (3 * Real.pi) * Real.sqrt (qn D) * Z ^ 2) := h3
    _ = 8 / (3 * Real.pi) * (t * Real.sqrt (qn D)) * Z ^ 2 := by ring

/-- **HR3, THE TILT ON SU(2)**, with the constant `1`: the former statement of this module, now a
consequence of `su2_l1_sharp` (`8 / (3π) ≤ 1`). For matrices `A`, `D` of the shape and `t ≥ 0`,
the laws `∝ exp (t · pr A)` and `∝ exp (t · pr A + t · pr D)` differ by at most `t √(qn D)` in
`L¹`. -/
theorem su2_l1_le {A D : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A) (hD : QShape D) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ g, |Real.exp (t * pr A g) / (∫ g', Real.exp (t * pr A g') ∂(probHaar SU2Group)) -
        Real.exp (t * pr A g + t * pr D g) /
          (∫ g', Real.exp (t * pr A g' + t * pr D g') ∂(probHaar SU2Group))|
        ∂(probHaar SU2Group) ≤ t * Real.sqrt (qn D) := by
  refine le_trans (su2_l1_sharp hA hD ht) ?_
  have hπ := Real.pi_gt_three
  have hc : 8 / (3 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h0 : 0 ≤ t * Real.sqrt (qn D) := mul_nonneg ht (Real.sqrt_nonneg _)
  calc 8 / (3 * Real.pi) * (t * Real.sqrt (qn D)) ≤ 1 * (t * Real.sqrt (qn D)) :=
        mul_le_mul_of_nonneg_right hc h0
    _ = t * Real.sqrt (qn D) := one_mul _

end Haar

/-! ## Part 5. The one-link conditional law of Wilson's weight, for every group -/

section RowGeneral

open Aperanton.KillingBasisForceIdentity4D (class_shape)
open Aperanton.Psychrotes (linkMul)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ (μ : Fin 4), NeZero (N μ)] in
lemma update_eq_linkMul (ω : Link4D N → G) (e : Link4D N) (g : G) :
    Function.update ω e g = linkMul e (g * (ω e)⁻¹) ω := by
  funext e''
  unfold linkMul
  by_cases h : e'' = e
  · subst h
    simp
  · simp [h]

/-- The part of the action that sees the link `e`, as a function of the value of the link. -/
def stapleEnergy (s : G → ℝ) (ω : Link4D N → G) (e : Link4D N) (g : G) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
    s (plaquetteHolonomy4D (Function.update ω e g) p)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
lemma plaqSum_update_eq (s : G → ℝ) (ω : Link4D N → G) (e : Link4D N) (g : G) :
    plaqSum s (Function.update ω e g) =
      stapleEnergy s ω e g +
        ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ ¬ e ∈ plaqBoundary p),
          s (plaquetteHolonomy4D ω p) := by
  unfold plaqSum stapleEnergy
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p)]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [plaquetteHolonomy4D_update_of_not_mem ω (Finset.mem_filter.mp hp).2 g]

/-- **The one-link conditional law of Wilson's weight is the law `∝ exp (t · stapleEnergy)`**,
for every group and every plaquette function. -/
lemma cond_eq (s : G → ℝ) (t : ℝ) (ω : Link4D N → G) (e : Link4D N) (g : G) :
    Measure.cond (probHaar G) (wilsonBoltzmann4D s t : (Link4D N → G) → ℝ) e ω g =
      Real.exp (t * stapleEnergy s ω e g) /
        ∫ g', Real.exp (t * stapleEnergy s ω e g') ∂(probHaar G) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ ¬ e ∈ plaqBoundary p), s (plaquetteHolonomy4D ω p) := ⟨_, rfl⟩
  have hW : ∀ g' : G, wilsonBoltzmann4D s t (Function.update ω e g') =
      Real.exp (t * R) * Real.exp (t * stapleEnergy s ω e g') := fun g' ↦ by
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, plaqSum_update_eq, ← hR, ← Real.exp_add]
    congr 1
    ring
  unfold Measure.cond Measure.zsite
  rw [hW g]
  simp_rw [hW]
  rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
lemma class_comm {s : G → ℝ} (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a b : G) :
    s (a * b) = s (b * a) := by
  have h := hconj b (a * b)
  rw [show b * (a * b) * b⁻¹ = b * a by group] at h
  exact h.symm

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- For a class function `s` invariant under the inverse: the value of `s` at a plaquette of the
link `e`, as a function of the value `g` of the link, is `s (v g)` for a member `v`. -/
lemma exists_staple_member (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {e : Link4D N} {p : Plaquette4D N} (hp : e ∈ plaqBoundary p) (ω : Link4D N → G) :
    ∃ v : G, ∀ g : G, s (plaquetteHolonomy4D (Function.update ω e g) p) = s (v * g) := by
  obtain ⟨V, -, hV⟩ := class_shape hN e ((mem_linkStaplePlaquettes_iff e p).mpr hp) hconj hinv
  refine ⟨(ω e)⁻¹ * V ω, fun g ↦ ?_⟩
  calc s (plaquetteHolonomy4D (Function.update ω e g) p)
      = s (V ω * (g * (ω e)⁻¹)) := by rw [update_eq_linkMul, hV]
    _ = s (V ω * g * (ω e)⁻¹) := by rw [mul_assoc]
    _ = s ((ω e)⁻¹ * (V ω * g)) := class_comm hconj _ _
    _ = s ((ω e)⁻¹ * V ω * g) := by rw [mul_assoc]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
lemma exists_stapleEnergy_eq (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (ω : Link4D N → G) (e : Link4D N) :
    ∃ v : Plaquette4D N → G, ∀ g : G, stapleEnergy s ω e g =
      ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p), s (v p * g) := by
  have hex : ∀ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
      ∃ v : G, ∀ g : G, s (plaquetteHolonomy4D (Function.update ω e g) p) = s (v * g) :=
    fun p hp ↦ exists_staple_member hN hconj hinv (Finset.mem_filter.mp hp).2 ω
  choose! v hv using hex
  refine ⟨v, fun g ↦ ?_⟩
  unfold stapleEnergy
  exact Finset.sum_congr rfl fun p hp ↦ hv p hp g

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A change of another link `e'` changes the staple energy at `e` only through the plaquettes
that hold both links. -/
lemma exists_stapleEnergy_diff (hN : ∀ μ : Fin 4, 2 ≤ N μ) {s : G → ℝ}
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {e e' : Link4D N} (hne : e ≠ e') (ω : Link4D N → G) (h : G) :
    ∃ v v' : Plaquette4D N → G, ∀ g : G,
      stapleEnergy s (Function.update ω e' h) e g = stapleEnergy s ω e g +
        ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          (s (v' p * g) - s (v p * g)) := by
  have hex : ∀ (ω₀ : Link4D N → G),
      ∀ p ∈ Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
      ∃ v : G, ∀ g : G, s (plaquetteHolonomy4D (Function.update ω₀ e g) p) = s (v * g) :=
    fun ω₀ p hp ↦ exists_staple_member hN hconj hinv (Finset.mem_filter.mp hp).2.1 ω₀
  have hex1 := hex ω
  have hex2 := hex (Function.update ω e' h)
  choose! v hv using hex1
  choose! v' hv' using hex2
  refine ⟨v, v', fun g ↦ ?_⟩
  have hterm : ∀ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
      s (plaquetteHolonomy4D (Function.update (Function.update ω e' h) e g) p) =
        s (plaquetteHolonomy4D (Function.update ω e g) p) +
          (if e' ∈ plaqBoundary p then s (v' p * g) - s (v p * g) else 0) := by
    intro p hp
    have hpe := (Finset.mem_filter.mp hp).2
    split_ifs with hp'
    · have hpC : p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe, hp'⟩
      rw [← hv' p hpC g, ← hv p hpC g]
      ring
    · rw [add_zero, Function.update_comm hne.symm,
        plaquetteHolonomy4D_update_of_not_mem _ hp']
  unfold stapleEnergy
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_filter]

end RowGeneral

/-! ## Part 6. The one-link row of Wilson's weight on SU(2), with the constant `8/(3π)` -/

section RowSU2

open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)

local notation "χ" => charPlaq SU2Group su2FundRep

lemma chi_conj_all : ∀ h u : SU2Group, χ (h * u * h⁻¹) = χ u :=
  fun h u ↦ charPlaq_conj SU2Group su2FundRep h u

lemma chi_inv_all : ∀ u : SU2Group, χ u⁻¹ = χ u :=
  fun u ↦ charPlaq_inv SU2Group su2FundRep u

lemma normSq_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, z i) ≤ s.card * ∑ i ∈ s, Complex.normSq (z i) := by
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  have h1 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ (z i).re)
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ (z i).im)
  have h3 : ∑ i ∈ s, Complex.normSq (z i) =
      ∑ i ∈ s, (z i).re ^ 2 + ∑ i ∈ s, (z i).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_apply]
    ring
  rw [h3]
  nlinarith [h1, h2]

lemma qn_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    qn (∑ i ∈ s, M i) ≤ s.card * ∑ i ∈ s, qn (M i) := by
  unfold qn
  rw [Matrix.sum_apply, Matrix.sum_apply, Finset.sum_add_distrib, mul_add]
  exact add_le_add (normSq_sum_le s fun i ↦ M i 0 0) (normSq_sum_le s fun i ↦ M i 1 0)

lemma normSq_sub_le (z w : ℂ) :
    Complex.normSq (z - w) ≤ 2 * Complex.normSq z + 2 * Complex.normSq w := by
  rw [Complex.normSq_apply, Complex.normSq_apply z, Complex.normSq_apply w, Complex.sub_re,
    Complex.sub_im]
  nlinarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

lemma qn_sub_rho_le (v v' : SU2Group) : qn (su2FundRep.ρ v' - su2FundRep.ρ v) ≤ 4 := by
  have h1 := qn_rho v
  have h2 := qn_rho v'
  unfold qn at h1 h2 ⊢
  rw [Matrix.sub_apply, Matrix.sub_apply]
  have h3 := normSq_sub_le (su2FundRep.ρ v' 0 0) (su2FundRep.ρ v 0 0)
  have h4 := normSq_sub_le (su2FundRep.ρ v' 1 0) (su2FundRep.ρ v 1 0)
  linarith

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma exists_staple_matrix (hN : ∀ μ : Fin 4, 2 ≤ N μ) (ω : Link4D N → SU2Group)
    (e : Link4D N) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, QShape A ∧
      ∀ g : SU2Group, stapleEnergy (charPlaq SU2Group su2FundRep) ω e g = pr A g := by
  obtain ⟨v, hv⟩ := exists_stapleEnergy_eq hN chi_conj_all chi_inv_all ω e
  refine ⟨∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p),
    su2FundRep.ρ (v p), qShape_sum _ _ fun p _ ↦ qShape_rho (v p), fun g ↦ ?_⟩
  rw [hv g, pr_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (pr_rho (v p) g).symm

/-- A change of another link `e'` adds to the staple energy at `e` the pairing with a matrix of
the shape, of squared norm at most `(2 · commonPlaq e e')²`. -/
lemma exists_difference_matrix (hN : ∀ μ : Fin 4, 2 ≤ N μ) {e e' : Link4D N} (hne : e ≠ e')
    (ω : Link4D N → SU2Group) (h : SU2Group) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ, QShape D ∧ qn D ≤ (2 * (commonPlaq e e' : ℝ)) ^ 2 ∧
      ∀ g : SU2Group,
        stapleEnergy (charPlaq SU2Group su2FundRep) (Function.update ω e' h) e g =
          stapleEnergy (charPlaq SU2Group su2FundRep) ω e g + pr D g := by
  obtain ⟨v, v', hd⟩ := exists_stapleEnergy_diff hN chi_conj_all chi_inv_all hne ω h
  refine ⟨∑ p ∈ Finset.univ.filter
      (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
      (su2FundRep.ρ (v' p) - su2FundRep.ρ (v p)),
    qShape_sum _ _ fun p _ ↦ qShape_sub (qShape_rho _) (qShape_rho _), ?_, fun g ↦ ?_⟩
  · have h1 := qn_sum_le (Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p))
      fun p ↦ su2FundRep.ρ (v' p) - su2FundRep.ρ (v p)
    have h2 : ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          qn (su2FundRep.ρ (v' p) - su2FundRep.ρ (v p)) ≤
        ∑ _p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p), (4 : ℝ) :=
      Finset.sum_le_sum fun p _ ↦ qn_sub_rho_le (v p) (v' p)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hcard : ((Finset.univ.filter
        (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p)).card : ℝ) =
        (commonPlaq e e' : ℝ) := rfl
    rw [hcard] at h1 h2
    have hc0 : (0 : ℝ) ≤ (commonPlaq e e' : ℝ) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    calc qn (∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p ∧ e' ∈ plaqBoundary p),
          (su2FundRep.ρ (v' p) - su2FundRep.ρ (v p)))
        ≤ (commonPlaq e e' : ℝ) * ((commonPlaq e e' : ℝ) * 4) := le_trans h1 h3
      _ = (2 * (commonPlaq e e' : ℝ)) ^ 2 := by ring
  · rw [hd g, pr_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pr_sub, pr_rho, pr_rho]

/-- **ROW, SU(2)'S ONE-LINK ROW WITH THE CONSTANT `8 / (3π)`.** On a box with every side at
least two, at every coupling `t ≥ 0`: a change of another link moves the one-link conditional
law of Wilson's weight of SU(2) by at most `(8 / (3π)) t` for each common plaquette, in total
variation. The tilt lemma gives `2 t`. -/
theorem su2_wilson_interdep_sharp (hN : ∀ μ : Fin 4, 2 ≤ N μ) {t : ℝ} (ht : 0 ≤ t) :
    Measure.Interdep (probHaar SU2Group)
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t : (Link4D N → SU2Group) → ℝ)
      (oneLinkC (8 / (3 * Real.pi)) t) := by
  intro e e' hne ω h
  obtain ⟨A, hA, hFA⟩ := exists_staple_matrix hN ω e
  obtain ⟨D, hD, hqD, hFD⟩ := exists_difference_matrix hN hne ω h
  have hl1 := su2_l1_sharp hA hD ht
  have hc1 : ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t : (Link4D N → SU2Group) → ℝ)
      e ω g =
      Real.exp (t * pr A g) / ∫ g', Real.exp (t * pr A g') ∂(probHaar SU2Group) := fun g ↦ by
    rw [cond_eq]
    simp_rw [hFA]
  have hc2 : ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t : (Link4D N → SU2Group) → ℝ)
      e (Function.update ω e' h) g =
      Real.exp (t * pr A g + t * pr D g) /
        ∫ g', Real.exp (t * pr A g' + t * pr D g') ∂(probHaar SU2Group) := fun g ↦ by
    rw [cond_eq]
    simp_rw [hFD, hFA, mul_add]
  have hs : Real.sqrt (qn D) ≤ 2 * (commonPlaq e e' : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr hqD
  have hπ := Real.pi_pos
  have hc0 : 0 ≤ 8 / (3 * Real.pi) * t := by positivity
  have hts : 8 / (3 * Real.pi) * t * Real.sqrt (qn D) ≤
      8 / (3 * Real.pi) * t * (2 * (commonPlaq e e' : ℝ)) := mul_le_mul_of_nonneg_left hs hc0
  unfold Measure.tv
  simp_rw [hc1, hc2]
  unfold oneLinkC
  simp only [hne, ↓reduceIte]
  linarith

/-- **The row with the constant 1**: the former statement of this module, now by `su2_l1_le`,
which is a consequence of the sharp tilt bound. On a box with every side at least two, at every
coupling `t ≥ 0`: a change of another link moves the one-link conditional law of Wilson's weight
of SU(2) by at most `t` for each common plaquette, in total variation. -/
theorem su2_wilson_interdep_one (hN : ∀ μ : Fin 4, 2 ≤ N μ) {t : ℝ} (ht : 0 ≤ t) :
    Measure.Interdep (probHaar SU2Group)
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t : (Link4D N → SU2Group) → ℝ)
      (oneLinkC 1 t) := by
  intro e e' hne ω h
  obtain ⟨A, hA, hFA⟩ := exists_staple_matrix hN ω e
  obtain ⟨D, hD, hqD, hFD⟩ := exists_difference_matrix hN hne ω h
  have hl1 := su2_l1_le hA hD ht
  have hc1 : ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t : (Link4D N → SU2Group) → ℝ)
      e ω g =
      Real.exp (t * pr A g) / ∫ g', Real.exp (t * pr A g') ∂(probHaar SU2Group) := fun g ↦ by
    rw [cond_eq]
    simp_rw [hFA]
  have hc2 : ∀ g : SU2Group, Measure.cond (probHaar SU2Group)
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) t : (Link4D N → SU2Group) → ℝ)
      e (Function.update ω e' h) g =
      Real.exp (t * pr A g + t * pr D g) /
        ∫ g', Real.exp (t * pr A g' + t * pr D g') ∂(probHaar SU2Group) := fun g ↦ by
    rw [cond_eq]
    simp_rw [hFD, hFA, mul_add]
  have hs : Real.sqrt (qn D) ≤ 2 * (commonPlaq e e' : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr hqD
  have hts := mul_le_mul_of_nonneg_left hs ht
  unfold Measure.tv
  simp_rw [hc1, hc2]
  unfold oneLinkC
  simp only [hne, ↓reduceIte]
  linarith

end RowSU2

/-! ## Part 7. The cold window -/

section Window

open Aperanton.OneLinkRowColdWindow4D

lemma two_le_box (k : ℕ) (hk : 1 ≤ k) :
    ∀ μ : Fin 4, 2 ≤ cons4 (2 * k + 1) (spaceSides (2 * k)) μ := by
  intro μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · rw [cons4_zero]
    omega
  · rw [cons4_succ]
    change 2 ≤ 2 * (2 * k + 1)
    omega

/-- **CW, THE COLD WINDOW OF SU(2) TO `π/48`.** SU(2) with its fundamental character: for every
`β₁ < π/48` there is a side from which every coupling `0 ≤ β ≤ β₁` is cold. Where the plaquette
term is normalised to `[-1, 1]` the window ends at `π/24 = 0.1309`. The kernel's window by the
tilt lemma ends at `1/36`. A bounded window is not (UNB). -/
theorem su2_cold_window_lt_pi_div_48 {β₁ : ℝ} (hβ₁ : β₁ < Real.pi / 48) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ β₁ →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  have hπ := Real.pi_pos
  rcases lt_or_ge β₁ 0 with hneg | hpos
  · exact ⟨0, fun N _ β hβ hβ' ↦ absurd (lt_of_le_of_lt (le_trans hβ hβ') hneg) (lt_irrefl _)⟩
  · have hα : 18 * (8 / (3 * Real.pi)) * β₁ < 1 := by
      have h2 : 18 * (8 / (3 * Real.pi)) * β₁ = 48 * β₁ / Real.pi := by ring
      rw [h2, div_lt_one hπ]
      linarith
    obtain ⟨k, hk, hcold⟩ := exists_cold_side_of_row su2GaugeCarrier.continuous_wilsonPlaq
      su2_abs_charPlaq_le (c := 8 / (3 * Real.pi)) (by positivity) hpos
      (fun k hk t ht ↦ su2_wilson_interdep_sharp (two_le_box k hk) ht.1) hα
    refine ⟨32 * (2 * k + 1), fun N hN β hβ hβ' ↦ ?_⟩
    have hside := hcold β hβ hβ'
    have hfar := carrier_far su2GaugeCarrier β (N := 2 * k + 1) (by omega) hside (M := N) hN
    exact hfar.1.trans hside

/-- **The cold window to `1/18`**: the former statement of this module, a consequence of the
window to `π/48` (`1/18 < π/48`). -/
theorem su2_cold_window_lt_18 {β₁ : ℝ} (hβ₁ : β₁ < 1 / 18) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ β₁ →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  refine su2_cold_window_lt_pi_div_48 (lt_trans hβ₁ ?_)
  have hπ := Real.pi_gt_three
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith

end Window

/-! ## Part 8. The one-link analysis behind the DECIMATED row (the window `241/2000`)

Parts 1 to 7 give the row of Wilson's weight itself and the window `β < π/48`.  The window
`β ≤ 241/2000` (`PerfectCoverDecimation4D.su2_cold_window_le_241`, in `Aperanton/PerfectDecimation`)
is obtained another way: one link of every plaquette (a perfect cover) is integrated exactly, and
Dobrushin's row is taken for the weight of the links that are kept.  That row needs more of the
one-link law than its variance:

* `turan_lower`, `turan_upper`: the two-sided Turán inequality of the integrals `hbJ` of Part 1,
  `3 J₂ ≤ (2 + √(4 + κ²)) J₄` and `(2 + √(4 + (2/3) κ²)) J₄ ≤ 3 J₂`; with them the anisotropy of
  the one-link law is between `-m²/3` and `0` (`aniso_ge`, `aniso_nonpos`);
* `vm`, `mbar`, `vq`: the mean of the one-link law, its bound and its derivative
  (`vm_le_mbar`, `mbar_mono`, `vm_sub_le`, `var_gap`, `third_cumulant_bound`);
* `tilt_log_taylor`: Taylor's bound to the second order of the logarithm of a tilted partition
  function (through the tilt lemmas of Part 2);
* `su2_logZ_expansion`: the logarithm of the one-link integral of SU(2) as a constant plus a
  pairing with `meanMat` up to `etaD`; `meanMat_sub_le`: how that matrix moves;
* `su2_switch`: a bounded tilt enlarges a distance of laws by a bounded factor;
* `cDir`, `cMed`, `alphaD`, `alphaD_mono`, `alphaD_le`: the two constants of the decimated row,
  their sum `alphaD t = 12 cDir t + 90 cMed t`, and the numerical statement
  `alphaD (241 / 2000) ≤ 9973 / 10000`.

The text of this Part was compiled outside the library on 2026-11-21 (`exothen2/decim/Vmf2.lean`,
commits `b811b43744`, `2a875b764c`, `93b6f3038e`); it is that text, with the scratch copies of the
tilt lemmas of Part 2 dropped in favour of the lemmas themselves. -/

section Turan

open Real Set Filter Topology

lemma hbK2_eq (κ : ℝ) : hbK 2 κ = κ * hbJ 4 κ / 3 := by
  have h := ibp_a 2 κ
  norm_num at h
  linarith

lemma hbK4_eq {κ : ℝ} (hκ : κ ≠ 0) : hbK 4 κ = (3 * hbJ 2 κ - 4 * hbJ 4 κ) / κ := by
  have h := ibp_b 2 κ
  norm_num at h
  rw [eq_div_iff hκ]
  linarith

lemma four_J4_eq_at_zero : 4 * hbJ 4 0 = 3 * hbJ 2 0 := by
  have h := ibp_b 2 0
  norm_num at h
  linarith

/-! ### The lower bound: `3 J₂ ≤ (2 + √(4 + κ²)) J₄` -/

/-- The function whose monotonicity gives the lower bound. -/
def hbPsiL (κ : ℝ) : ℝ :=
  κ ^ 4 * exp (sqrt (4 + κ ^ 2)) *
    (hbJ 4 κ / 3 * ((2 + sqrt (4 + κ ^ 2))⁻¹ * (2 + sqrt (4 + κ ^ 2))⁻¹) -
      hbJ 2 κ * ((2 + sqrt (4 + κ ^ 2))⁻¹ * (2 + sqrt (4 + κ ^ 2))⁻¹ *
        (2 + sqrt (4 + κ ^ 2))⁻¹))

/-- `hbPsiL` is differentiable; at `κ ≠ 0` its derivative has a closed form in which `√(4 + κ²)`
enters as a free variable. -/
lemma hasDerivAt_PsiL_aux (κ : ℝ) : ∃ D : ℝ, HasDerivAt hbPsiL D κ ∧
    (κ ≠ 0 → D = κ ^ 3 * exp (sqrt (4 + κ ^ 2)) * hbJ 2 κ *
      ((sqrt (4 + κ ^ 2) ^ 2 - 4 - κ ^ 2 + κ ^ 2 / sqrt (4 + κ ^ 2)) /
        (2 + sqrt (4 + κ ^ 2)) ^ 4)) := by
  have hpos : (0 : ℝ) < 4 + κ ^ 2 := by positivity
  have hs0 : sqrt (4 + κ ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hu0 : 2 + sqrt (4 + κ ^ 2) ≠ 0 := by
    have := sqrt_nonneg (4 + κ ^ 2)
    linarith
  have h0 : HasDerivAt (fun x : ℝ ↦ 4 + x ^ 2) (2 * κ) κ := by
    have h := (hasDerivAt_pow 2 κ).const_add 4
    simpa using h
  have hs : HasDerivAt (fun x : ℝ ↦ sqrt (4 + x ^ 2)) (2 * κ / (2 * sqrt (4 + κ ^ 2))) κ :=
    h0.sqrt hpos.ne'
  have hu : HasDerivAt (fun x : ℝ ↦ 2 + sqrt (4 + x ^ 2)) (2 * κ / (2 * sqrt (4 + κ ^ 2))) κ :=
    hs.const_add 2
  have hi : HasDerivAt (fun x : ℝ ↦ (2 + sqrt (4 + x ^ 2))⁻¹)
      (-(2 * κ / (2 * sqrt (4 + κ ^ 2))) / (2 + sqrt (4 + κ ^ 2)) ^ 2) κ := hu.inv hu0
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * κ ^ 3) κ := by
    have h := hasDerivAt_pow 4 κ
    simpa using h
  have hb : HasDerivAt (fun x : ℝ ↦ exp (sqrt (4 + x ^ 2)))
      (exp (sqrt (4 + κ ^ 2)) * (2 * κ / (2 * sqrt (4 + κ ^ 2)))) κ := hs.exp
  have hc := (((hasDerivAt_J 4 κ).div_const 3).mul (hi.mul hi)).sub
    ((hasDerivAt_J 2 κ).mul ((hi.mul hi).mul hi))
  have h := (ha.mul hb).mul hc
  refine ⟨_, h, fun hκ ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [hbK2_eq κ, hbK4_eq hκ]
  field_simp
  ring

theorem deriv_PsiL_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv hbPsiL κ := by
  obtain ⟨D, hD, hform⟩ := hasDerivAt_PsiL_aux κ
  rw [hD.deriv, hform hκ.ne']
  have hpos : (0 : ℝ) < 4 + κ ^ 2 := by positivity
  have hs2 : sqrt (4 + κ ^ 2) ^ 2 = 4 + κ ^ 2 := sq_sqrt hpos.le
  have hspos : 0 < sqrt (4 + κ ^ 2) := sqrt_pos.mpr hpos
  have hJ2 := J_pos 2 κ
  have hbr : sqrt (4 + κ ^ 2) ^ 2 - 4 - κ ^ 2 + κ ^ 2 / sqrt (4 + κ ^ 2) =
      κ ^ 2 / sqrt (4 + κ ^ 2) := by
    rw [hs2]
    ring
  rw [hbr]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_pos hκ 3).le (exp_pos _).le) hJ2.le)
    (div_nonneg (div_nonneg (sq_nonneg κ) hspos.le) (pow_pos (by linarith) 4).le)

/-- **THE LOWER TURÁN BOUND.** For `κ ≥ 0`: `3 J₂ ≤ (2 + √(4 + κ²)) J₄`. -/
theorem turan_lower {κ : ℝ} (hκ : 0 ≤ κ) :
    3 * hbJ 2 κ ≤ (2 + sqrt (4 + κ ^ 2)) * hbJ 4 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := four_J4_eq_at_zero
    have h4 : sqrt (4 + (0 : ℝ) ^ 2) = 2 := by
      rw [show (4 + (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h4]
    linarith
  · have hmono : MonotoneOn hbPsiL (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ ?_) (fun x _ ↦ ?_) ?_
      · obtain ⟨D, hD, -⟩ := hasDerivAt_PsiL_aux x
        exact hD.continuousAt.continuousWithinAt
      · obtain ⟨D, hD, -⟩ := hasDerivAt_PsiL_aux x
        exact hD.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact deriv_PsiL_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : hbPsiL 0 = 0 := by simp [hbPsiL]
    rw [hP0] at hle
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 2 + sqrt (4 + κ ^ 2) := ⟨_, rfl⟩
    have hu : 0 < u := by
      rw [hudef]
      have := sqrt_nonneg (4 + κ ^ 2)
      linarith
    have hfac : 0 < κ ^ 4 * exp (sqrt (4 + κ ^ 2)) := mul_pos (pow_pos hpos 4) (exp_pos _)
    have hinner : 0 ≤ hbJ 4 κ / 3 * (u⁻¹ * u⁻¹) - hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹) := by
      unfold hbPsiL at hle
      rw [← hudef] at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    have hinv : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
    have h3 : hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹) ≤ hbJ 4 κ / 3 * (u⁻¹ * u⁻¹) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 3 * (u * u * u))
    have e1 : hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹) * (3 * (u * u * u)) = 3 * hbJ 2 κ := by
      calc hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹) * (3 * (u * u * u))
          = 3 * hbJ 2 κ * ((u⁻¹ * u) * (u⁻¹ * u) * (u⁻¹ * u)) := by ring
        _ = 3 * hbJ 2 κ := by rw [hinv]; ring
    have e2 : hbJ 4 κ / 3 * (u⁻¹ * u⁻¹) * (3 * (u * u * u)) = u * hbJ 4 κ := by
      calc hbJ 4 κ / 3 * (u⁻¹ * u⁻¹) * (3 * (u * u * u))
          = u * hbJ 4 κ * ((u⁻¹ * u) * (u⁻¹ * u)) := by ring
        _ = u * hbJ 4 κ := by rw [hinv]; ring
    rw [e1, e2] at h4
    rw [← hudef]
    exact h4

/-! ### The upper bound: `(2 + √(4 + (2/3) κ²)) J₄ ≤ 3 J₂` -/

/-- The function whose monotonicity gives the upper bound. -/
def hbPsiU (κ : ℝ) : ℝ :=
  κ ^ 4 * exp (3 / 2 * sqrt (4 + 2 / 3 * κ ^ 2)) *
    (hbJ 2 κ * ((2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹ * (2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹ *
        (2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹ * (2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹) -
      hbJ 4 κ / 3 * ((2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹ * (2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹ *
        (2 + sqrt (4 + 2 / 3 * κ ^ 2))⁻¹))

lemma hasDerivAt_PsiU_aux (κ : ℝ) : ∃ D : ℝ, HasDerivAt hbPsiU D κ ∧
    (κ ≠ 0 → D = κ ^ 3 * exp (3 / 2 * sqrt (4 + 2 / 3 * κ ^ 2)) * hbJ 2 κ *
      ((κ ^ 2 + 4 - sqrt (4 + 2 / 3 * κ ^ 2) ^ 2 -
          2 * κ ^ 2 / (3 * sqrt (4 + 2 / 3 * κ ^ 2))) /
        (2 + sqrt (4 + 2 / 3 * κ ^ 2)) ^ 5)) := by
  have hpos : (0 : ℝ) < 4 + 2 / 3 * κ ^ 2 := by positivity
  have hs0 : sqrt (4 + 2 / 3 * κ ^ 2) ≠ 0 := (sqrt_pos.mpr hpos).ne'
  have hu0 : 2 + sqrt (4 + 2 / 3 * κ ^ 2) ≠ 0 := by
    have := sqrt_nonneg (4 + 2 / 3 * κ ^ 2)
    linarith
  have h0 : HasDerivAt (fun x : ℝ ↦ 4 + 2 / 3 * x ^ 2) (2 / 3 * (2 * κ)) κ := by
    have h := ((hasDerivAt_pow 2 κ).const_mul (2 / 3 : ℝ)).const_add 4
    simpa using h
  have hs : HasDerivAt (fun x : ℝ ↦ sqrt (4 + 2 / 3 * x ^ 2))
      (2 / 3 * (2 * κ) / (2 * sqrt (4 + 2 / 3 * κ ^ 2))) κ := h0.sqrt hpos.ne'
  have hu : HasDerivAt (fun x : ℝ ↦ 2 + sqrt (4 + 2 / 3 * x ^ 2))
      (2 / 3 * (2 * κ) / (2 * sqrt (4 + 2 / 3 * κ ^ 2))) κ := hs.const_add 2
  have hi : HasDerivAt (fun x : ℝ ↦ (2 + sqrt (4 + 2 / 3 * x ^ 2))⁻¹)
      (-(2 / 3 * (2 * κ) / (2 * sqrt (4 + 2 / 3 * κ ^ 2))) /
        (2 + sqrt (4 + 2 / 3 * κ ^ 2)) ^ 2) κ := hu.inv hu0
  have ha : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * κ ^ 3) κ := by
    have h := hasDerivAt_pow 4 κ
    simpa using h
  have hb : HasDerivAt (fun x : ℝ ↦ exp (3 / 2 * sqrt (4 + 2 / 3 * x ^ 2)))
      (exp (3 / 2 * sqrt (4 + 2 / 3 * κ ^ 2)) *
        (3 / 2 * (2 / 3 * (2 * κ) / (2 * sqrt (4 + 2 / 3 * κ ^ 2))))) κ :=
    (hs.const_mul (3 / 2 : ℝ)).exp
  have hc := ((hasDerivAt_J 2 κ).mul (((hi.mul hi).mul hi).mul hi)).sub
    (((hasDerivAt_J 4 κ).div_const 3).mul ((hi.mul hi).mul hi))
  have h := (ha.mul hb).mul hc
  refine ⟨_, h, fun hκ ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [hbK2_eq κ, hbK4_eq hκ]
  field_simp
  ring

theorem deriv_PsiU_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ deriv hbPsiU κ := by
  obtain ⟨D, hD, hform⟩ := hasDerivAt_PsiU_aux κ
  rw [hD.deriv, hform hκ.ne']
  have hpos : (0 : ℝ) < 4 + 2 / 3 * κ ^ 2 := by positivity
  have hs2 : sqrt (4 + 2 / 3 * κ ^ 2) ^ 2 = 4 + 2 / 3 * κ ^ 2 := sq_sqrt hpos.le
  have hspos : 0 < sqrt (4 + 2 / 3 * κ ^ 2) := sqrt_pos.mpr hpos
  have hs2le : 2 ≤ sqrt (4 + 2 / 3 * κ ^ 2) := by
    rw [show (2 : ℝ) = sqrt (2 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  have hJ2 := J_pos 2 κ
  have hs0 : sqrt (4 + 2 / 3 * κ ^ 2) ≠ 0 := hspos.ne'
  have hbr : κ ^ 2 + 4 - sqrt (4 + 2 / 3 * κ ^ 2) ^ 2 -
      2 * κ ^ 2 / (3 * sqrt (4 + 2 / 3 * κ ^ 2)) =
      κ ^ 2 * (sqrt (4 + 2 / 3 * κ ^ 2) - 2) / (3 * sqrt (4 + 2 / 3 * κ ^ 2)) := by
    rw [hs2, eq_div_iff (mul_ne_zero three_ne_zero hs0), sub_mul,
      div_mul_cancel₀ _ (mul_ne_zero three_ne_zero hs0)]
    ring
  rw [hbr]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_pos hκ 3).le (exp_pos _).le) hJ2.le)
    (div_nonneg (div_nonneg (mul_nonneg (sq_nonneg κ) (by linarith)) (by positivity))
      (pow_pos (by linarith) 5).le)

/-- **THE UPPER TURÁN BOUND.** For `κ ≥ 0`: `(2 + √(4 + (2/3) κ²)) J₄ ≤ 3 J₂`. -/
theorem turan_upper {κ : ℝ} (hκ : 0 ≤ κ) :
    (2 + sqrt (4 + 2 / 3 * κ ^ 2)) * hbJ 4 κ ≤ 3 * hbJ 2 κ := by
  rcases hκ.eq_or_lt with h0 | hpos
  · subst h0
    have h := four_J4_eq_at_zero
    have h4 : sqrt (4 + 2 / 3 * (0 : ℝ) ^ 2) = 2 := by
      rw [show (4 + 2 / 3 * (0 : ℝ) ^ 2) = 2 ^ 2 by norm_num]
      exact sqrt_sq (by norm_num)
    rw [h4]
    linarith
  · have hmono : MonotoneOn hbPsiU (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ ?_) (fun x _ ↦ ?_) ?_
      · obtain ⟨D, hD, -⟩ := hasDerivAt_PsiU_aux x
        exact hD.continuousAt.continuousWithinAt
      · obtain ⟨D, hD, -⟩ := hasDerivAt_PsiU_aux x
        exact hD.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        exact deriv_PsiU_nonneg hx
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos.le
    have hP0 : hbPsiU 0 = 0 := by simp [hbPsiU]
    rw [hP0] at hle
    obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 2 + sqrt (4 + 2 / 3 * κ ^ 2) := ⟨_, rfl⟩
    have hu : 0 < u := by
      rw [hudef]
      have := sqrt_nonneg (4 + 2 / 3 * κ ^ 2)
      linarith
    have hfac : 0 < κ ^ 4 * exp (3 / 2 * sqrt (4 + 2 / 3 * κ ^ 2)) :=
      mul_pos (pow_pos hpos 4) (exp_pos _)
    have hinner : 0 ≤ hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹ * u⁻¹) - hbJ 4 κ / 3 * (u⁻¹ * u⁻¹ * u⁻¹) := by
      unfold hbPsiU at hle
      rw [← hudef] at hle
      exact nonneg_of_mul_nonneg_right hle hfac
    have hinv : u⁻¹ * u = 1 := inv_mul_cancel₀ hu.ne'
    have h3 : hbJ 4 κ / 3 * (u⁻¹ * u⁻¹ * u⁻¹) ≤ hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹ * u⁻¹) := by
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3
      (by positivity : (0 : ℝ) ≤ 3 * (u * u * u * u))
    have e1 : hbJ 4 κ / 3 * (u⁻¹ * u⁻¹ * u⁻¹) * (3 * (u * u * u * u)) = u * hbJ 4 κ := by
      calc hbJ 4 κ / 3 * (u⁻¹ * u⁻¹ * u⁻¹) * (3 * (u * u * u * u))
          = u * hbJ 4 κ * ((u⁻¹ * u) * (u⁻¹ * u) * (u⁻¹ * u)) := by ring
        _ = u * hbJ 4 κ := by rw [hinv]; ring
    have e2 : hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹ * u⁻¹) * (3 * (u * u * u * u)) = 3 * hbJ 2 κ := by
      calc hbJ 2 κ * (u⁻¹ * u⁻¹ * u⁻¹ * u⁻¹) * (3 * (u * u * u * u))
          = 3 * hbJ 2 κ * ((u⁻¹ * u) * (u⁻¹ * u) * (u⁻¹ * u) * (u⁻¹ * u)) := by ring
        _ = 3 * hbJ 2 κ := by rw [hinv]; ring
    rw [e1, e2] at h4
    rw [← hudef]
    exact h4

/-! ### The anisotropy of the one-link law -/

/-- **`D ≤ 0`**, with no division: `J₂ (3 J₂ - 4 J₄) · 3 ≤ κ² J₄²`, that is
`1 - 4 m/κ - m² ≤ 0` for `m = κ J₄ / (3 J₂)`. -/
theorem aniso_nonpos {κ : ℝ} (hκ : 0 ≤ κ) :
    3 * hbJ 2 κ * (3 * hbJ 2 κ - 4 * hbJ 4 κ) ≤ κ ^ 2 * hbJ 4 κ ^ 2 := by
  have hpos : (0 : ℝ) < 4 + κ ^ 2 := by positivity
  have hs2 : sqrt (4 + κ ^ 2) ^ 2 = 4 + κ ^ 2 := sq_sqrt hpos.le
  have hs : 2 ≤ sqrt (4 + κ ^ 2) := by
    rw [show (2 : ℝ) = sqrt (2 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  have h1 := turan_lower hκ
  have h4 := four_J4_le κ
  have hJ4 := J_pos 4 κ
  -- `3 J₂ ≤ u J₄` and `0 ≤ 3 J₂ - 4 J₄ ≤ (u - 4) J₄` with `u = 2 + s`
  have hA : 3 * hbJ 2 κ - 4 * hbJ 4 κ ≤ (sqrt (4 + κ ^ 2) - 2) * hbJ 4 κ := by linarith
  have hB : 0 ≤ 3 * hbJ 2 κ - 4 * hbJ 4 κ := by linarith
  calc 3 * hbJ 2 κ * (3 * hbJ 2 κ - 4 * hbJ 4 κ)
      ≤ (2 + sqrt (4 + κ ^ 2)) * hbJ 4 κ * ((sqrt (4 + κ ^ 2) - 2) * hbJ 4 κ) :=
        mul_le_mul h1 hA hB (mul_nonneg (by linarith) hJ4.le)
    _ = (sqrt (4 + κ ^ 2) ^ 2 - 4) * hbJ 4 κ ^ 2 := by ring
    _ = κ ^ 2 * hbJ 4 κ ^ 2 := by rw [hs2]; ring

/-- **`D ≥ -m²/3`**, with no division: `(2/3) κ² J₄² ≤ 3 J₂ (3 J₂ - 4 J₄)`. -/
theorem aniso_ge {κ : ℝ} (hκ : 0 ≤ κ) :
    2 / 3 * κ ^ 2 * hbJ 4 κ ^ 2 ≤ 3 * hbJ 2 κ * (3 * hbJ 2 κ - 4 * hbJ 4 κ) := by
  have hpos : (0 : ℝ) < 4 + 2 / 3 * κ ^ 2 := by positivity
  have hs2 : sqrt (4 + 2 / 3 * κ ^ 2) ^ 2 = 4 + 2 / 3 * κ ^ 2 := sq_sqrt hpos.le
  have hs : 2 ≤ sqrt (4 + 2 / 3 * κ ^ 2) := by
    rw [show (2 : ℝ) = sqrt (2 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg κ])
  have h1 := turan_upper hκ
  have hJ4 := J_pos 4 κ
  have hA : (sqrt (4 + 2 / 3 * κ ^ 2) - 2) * hbJ 4 κ ≤ 3 * hbJ 2 κ - 4 * hbJ 4 κ := by linarith
  have hB : 0 ≤ (sqrt (4 + 2 / 3 * κ ^ 2) - 2) * hbJ 4 κ := mul_nonneg (by linarith) hJ4.le
  calc 2 / 3 * κ ^ 2 * hbJ 4 κ ^ 2
      = (sqrt (4 + 2 / 3 * κ ^ 2) ^ 2 - 4) * hbJ 4 κ ^ 2 := by rw [hs2]; ring
    _ = (2 + sqrt (4 + 2 / 3 * κ ^ 2)) * hbJ 4 κ * ((sqrt (4 + 2 / 3 * κ ^ 2) - 2) * hbJ 4 κ) := by
        ring
    _ ≤ 3 * hbJ 2 κ * (3 * hbJ 2 κ - 4 * hbJ 4 κ) :=
        mul_le_mul h1 hA hB (by have := J_pos 2 κ; linarith)

end Turan

/-! ### The mean of the one-link law, its bound and its derivative -/

section Mean

open Real Set

/-- The mean of the longitudinal coordinate (`I₂/I₁` at the argument `κ`). -/
def vm (κ : ℝ) : ℝ := hbK 2 κ / hbJ 2 κ

/-- The second moment of a transverse coordinate. -/
def vq (κ : ℝ) : ℝ := hbJ 4 κ / (3 * hbJ 2 κ)

/-- The bound of the mean that Turán's inequality gives. -/
def mbar (r : ℝ) : ℝ := r / (2 + sqrt (4 + 2 / 3 * r ^ 2))

lemma vm_eq (κ : ℝ) : vm κ = κ * vq κ := by
  unfold vm vq
  rw [hbK2_eq, div_div, mul_div_assoc]

lemma vq_pos (κ : ℝ) : 0 < vq κ := by
  unfold vq
  exact div_pos (J_pos 4 κ) (mul_pos (by norm_num : (0 : ℝ) < 3) (J_pos 2 κ))

lemma vq_le (κ : ℝ) : vq κ ≤ 1 / 4 := by
  unfold vq
  rw [div_le_iff₀ (mul_pos (by norm_num) (J_pos 2 κ))]
  have := four_J4_le κ
  linarith

lemma hbK_zero (n : ℕ) : hbK n 0 = 0 := by
  have h := ibp_a n 0
  rw [zero_mul] at h
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact (mul_eq_zero.mp h).resolve_left hn

lemma hbK2_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ hbK 2 κ := by
  rw [hbK2_eq]
  exact div_nonneg (mul_nonneg hκ (J_pos 4 κ).le) (by norm_num)

lemma vm_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ vm κ := by
  unfold vm
  exact div_nonneg (hbK2_nonneg hκ) (J_pos 2 κ).le

lemma vm_le_quarter {κ : ℝ} (hκ : 0 ≤ κ) : vm κ ≤ κ / 4 := by
  rw [vm_eq]
  have h := mul_le_mul_of_nonneg_left (vq_le κ) hκ
  linarith

lemma mbar_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ mbar r := by
  unfold mbar
  have := sqrt_nonneg (4 + 2 / 3 * r ^ 2)
  exact div_nonneg hr (by linarith)

lemma vm_le_mbar {κ : ℝ} (hκ : 0 ≤ κ) : vm κ ≤ mbar κ := by
  have h := turan_upper hκ
  have hJ2 := J_pos 2 κ
  have hS := sqrt_nonneg (4 + 2 / 3 * κ ^ 2)
  have hu : 0 < 2 + sqrt (4 + 2 / 3 * κ ^ 2) := by linarith
  unfold vm mbar
  rw [hbK2_eq, div_le_div_iff₀ hJ2 hu]
  have h2 : κ * hbJ 4 κ / 3 * (2 + sqrt (4 + 2 / 3 * κ ^ 2)) =
      κ / 3 * ((2 + sqrt (4 + 2 / 3 * κ ^ 2)) * hbJ 4 κ) := by ring
  rw [h2]
  calc κ / 3 * ((2 + sqrt (4 + 2 / 3 * κ ^ 2)) * hbJ 4 κ) ≤ κ / 3 * (3 * hbJ 2 κ) :=
        mul_le_mul_of_nonneg_left h (div_nonneg hκ (by norm_num))
    _ = κ * hbJ 2 κ := by ring

lemma mbar_mono {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') : mbar r ≤ mbar r' := by
  have hr' : 0 ≤ r' := le_trans hr hrr
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = sqrt (4 + 2 / 3 * r ^ 2) := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : ℝ, S' = sqrt (4 + 2 / 3 * r' ^ 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact sqrt_nonneg _
  have hS'0 : 0 ≤ S' := by rw [hS']; exact sqrt_nonneg _
  have hSS : S * S = 4 + 2 / 3 * r ^ 2 := by rw [hS]; exact mul_self_sqrt (by positivity)
  have hSS' : S' * S' = 4 + 2 / 3 * r' ^ 2 := by rw [hS']; exact mul_self_sqrt (by positivity)
  have h1 : r * S' ≤ r' * S := by
    rw [mul_self_le_mul_self_iff (mul_nonneg hr hS'0) (mul_nonneg hr' hS0)]
    have e1 : r * S' * (r * S') = r ^ 2 * (S' * S') := by ring
    have e2 : r' * S * (r' * S) = r' ^ 2 * (S * S) := by ring
    rw [e1, e2, hSS, hSS']
    nlinarith [mul_self_le_mul_self hr hrr]
  unfold mbar
  rw [← hS, ← hS', div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The variance of the longitudinal coordinate is nonnegative: `K₂² ≤ J₂ (J₂ - J₄)`. -/
lemma var_nonneg (κ : ℝ) : hbK 2 κ ^ 2 ≤ hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) := by
  have hJ2 := J_pos 2 κ
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = hbJ 2 κ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = hbK 2 κ := ⟨_, rfl⟩
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..π, (J * cos θ - K) ^ 2 * (sin θ ^ 2 * exp (κ * cos θ)) :=
    intervalIntegral.integral_nonneg pi_pos.le fun θ _ ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (exp_pos _).le)
  have i1 : IntervalIntegrable (fun θ : ℝ ↦ sin θ ^ 2 * exp (κ * cos θ)) volume 0 π :=
    (cont_J 2 κ).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ ↦ sin θ ^ 4 * exp (κ * cos θ)) volume 0 π :=
    (cont_J 4 κ).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ : ℝ ↦ sin θ ^ 2 * cos θ * exp (κ * cos θ)) volume 0 π :=
    (cont_K 2 κ).intervalIntegrable _ _
  have ia : IntervalIntegrable (fun θ : ℝ ↦ (J ^ 2 + K ^ 2) * (sin θ ^ 2 * exp (κ * cos θ)))
      volume 0 π := i1.const_mul _
  have ib : IntervalIntegrable (fun θ : ℝ ↦ J ^ 2 * (sin θ ^ 4 * exp (κ * cos θ)))
      volume 0 π := i2.const_mul _
  have ic : IntervalIntegrable (fun θ : ℝ ↦ 2 * J * K * (sin θ ^ 2 * cos θ * exp (κ * cos θ)))
      volume 0 π := i3.const_mul _
  have hpt : ∀ θ ∈ uIcc (0 : ℝ) π, (J * cos θ - K) ^ 2 * (sin θ ^ 2 * exp (κ * cos θ)) =
      (J ^ 2 + K ^ 2) * (sin θ ^ 2 * exp (κ * cos θ)) -
        J ^ 2 * (sin θ ^ 4 * exp (κ * cos θ)) -
        2 * J * K * (sin θ ^ 2 * cos θ * exp (κ * cos θ)) := fun θ _ ↦ by
    linear_combination (J ^ 2 * sin θ ^ 2 * exp (κ * cos θ)) * (Real.cos_sq' θ)
  have hfun : ∫ θ in (0 : ℝ)..π, (J * cos θ - K) ^ 2 * (sin θ ^ 2 * exp (κ * cos θ)) =
      ∫ θ in (0 : ℝ)..π, ((J ^ 2 + K ^ 2) * (sin θ ^ 2 * exp (κ * cos θ)) -
        J ^ 2 * (sin θ ^ 4 * exp (κ * cos θ)) -
        2 * J * K * (sin θ ^ 2 * cos θ * exp (κ * cos θ))) :=
    intervalIntegral.integral_congr hpt
  have hval : ∫ θ in (0 : ℝ)..π, ((J ^ 2 + K ^ 2) * (sin θ ^ 2 * exp (κ * cos θ)) -
        J ^ 2 * (sin θ ^ 4 * exp (κ * cos θ)) -
        2 * J * K * (sin θ ^ 2 * cos θ * exp (κ * cos θ))) =
      (J ^ 2 + K ^ 2) * hbJ 2 κ - J ^ 2 * hbJ 4 κ - 2 * J * K * hbK 2 κ := by
    rw [intervalIntegral.integral_sub (ia.sub ib) ic, intervalIntegral.integral_sub ia ib,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    rfl
  rw [hfun, hval, ← hJ, ← hK] at hnn
  -- `0 ≤ (J² + K²) J - J² J₄ - 2 J K² = J (J (J - J₄) - K²)`
  have hfac : (J ^ 2 + K ^ 2) * J - J ^ 2 * hbJ 4 κ - 2 * J * K * K =
      J * (J * (J - hbJ 4 κ) - K ^ 2) := by ring
  rw [hfac] at hnn
  rw [← hJ] at hJ2
  have h := nonneg_of_mul_nonneg_right hnn hJ2
  rw [← hJ, ← hK]
  linarith

lemma hasDerivAt_hbK2 (κ : ℝ) : HasDerivAt (hbK 2) (hbJ 2 κ - hbJ 4 κ) κ := by
  have hfun : hbK 2 = fun x ↦ x * hbJ 4 x / 3 := funext hbK2_eq
  rw [hfun]
  have h := ((hasDerivAt_id' κ).mul (hasDerivAt_J 4 κ)).div_const 3
  refine h.congr_deriv ?_
  have hb := ibp_b 2 κ
  norm_num at hb
  linarith

lemma hasDerivAt_vm (κ : ℝ) :
    HasDerivAt vm ((hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - hbK 2 κ ^ 2) / hbJ 2 κ ^ 2) κ := by
  have h := (hasDerivAt_hbK2 κ).div (hasDerivAt_J 2 κ) (J_pos 2 κ).ne'
  refine h.congr_deriv ?_
  ring

lemma deriv_vm_nonneg (κ : ℝ) : 0 ≤ deriv vm κ := by
  rw [(hasDerivAt_vm κ).deriv]
  exact div_nonneg (by have := var_nonneg κ; linarith) (sq_nonneg _)

lemma deriv_vm_le {κ : ℝ} (hκ : 0 ≤ κ) : deriv vm κ ≤ 1 / 4 := by
  rw [(hasDerivAt_vm κ).deriv, div_le_iff₀ (pow_pos (J_pos 2 κ) 2)]
  have h := variance_le hκ
  rw [← hbK2_eq κ] at h
  linarith

lemma vm_mono : Monotone vm :=
  monotone_of_deriv_nonneg (fun κ ↦ (hasDerivAt_vm κ).differentiableAt) deriv_vm_nonneg

/-- The mean is `1/4`-Lipschitz on `[0, ∞)`. -/
lemma vm_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : vm b - vm a ≤ (b - a) / 4 := by
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici (0 : ℝ))
    (fun x _ ↦ (hasDerivAt_vm x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_vm x).differentiableAt.differentiableWithinAt)
    (C := 1 / 4) (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact deriv_vm_le (le_of_lt (mem_Ioi.mp hx))) a (mem_Ici.mpr ha) b
    (mem_Ici.mpr (le_trans ha hab)) hab
  linarith

/-! ### The anisotropy and the third cumulant, in the unnormalised integrals -/

/-- The longitudinal variance is at most the transverse second moment (`D ≤ 0`), and the gap is
at most a third of the squared mean; with `P = J₂ (J₂ - J₄) - K₂²`. -/
lemma var_gap {κ : ℝ} (hκ : 0 ≤ κ) :
    hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - hbK 2 κ ^ 2 ≤ hbJ 2 κ * hbJ 4 κ / 3 ∧
    hbJ 2 κ * hbJ 4 κ / 3 - hbK 2 κ ^ 2 / 3 ≤
      hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - hbK 2 κ ^ 2 := by
  have h1 := aniso_nonpos hκ
  have h2 := aniso_ge hκ
  have hK : hbK 2 κ ^ 2 = κ ^ 2 * hbJ 4 κ ^ 2 / 9 := by
    rw [hbK2_eq]
    ring
  rw [hK]
  constructor
  · linarith
  · linarith

/-- `N = (J₄ K₂ - K₄ J₂) J₂` lies in `[0, K₂ J₂² / 4]`. -/
lemma cum3_N {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ (hbJ 4 κ * hbK 2 κ - hbK 4 κ * hbJ 2 κ) * hbJ 2 κ ∧
      (hbJ 4 κ * hbK 2 κ - hbK 4 κ * hbJ 2 κ) * hbJ 2 κ ≤ hbK 2 κ * hbJ 2 κ ^ 2 / 4 := by
  rcases hκ.eq_or_lt with h0 | hpos
  · rw [← h0, hbK_zero 2, hbK_zero 4]
    simp
  · have hJ2 := J_pos 2 κ
    have hJ4 := J_pos 4 κ
    have h44 := four_J4_le κ
    have hk2 := hbK2_eq κ
    have hk4 : κ * hbK 4 κ = 3 * hbJ 2 κ - 4 * hbJ 4 κ := by
      have h := ibp_b 2 κ
      norm_num at h
      linarith
    have ha1 := aniso_nonpos hκ
    have ha2 := aniso_ge hκ
    obtain ⟨J2, hJ2d⟩ : ∃ J2 : ℝ, J2 = hbJ 2 κ := ⟨_, rfl⟩
    obtain ⟨J4, hJ4d⟩ : ∃ J4 : ℝ, J4 = hbJ 4 κ := ⟨_, rfl⟩
    obtain ⟨K4, hK4d⟩ : ∃ K4 : ℝ, K4 = hbK 4 κ := ⟨_, rfl⟩
    rw [← hJ2d] at hJ2
    rw [← hJ4d] at hJ4
    rw [← hJ2d, ← hJ4d] at h44 ha1 ha2
    rw [← hJ2d, ← hJ4d, ← hK4d] at hk4
    rw [hk2, ← hJ2d, ← hJ4d, ← hK4d]
    have hκN : κ * ((J4 * (κ * J4 / 3) - K4 * J2) * J2) =
        J2 * (κ ^ 2 * J4 ^ 2 - 3 * J2 * (3 * J2 - 4 * J4)) / 3 := by
      linear_combination (-(J2 ^ 2)) * hk4
    constructor
    · have h1 : 0 ≤ κ * ((J4 * (κ * J4 / 3) - K4 * J2) * J2) := by
        rw [hκN]
        exact div_nonneg (mul_nonneg hJ2.le (by linarith)) (by norm_num)
      exact nonneg_of_mul_nonneg_right h1 hpos
    · have hA : J2 * (κ ^ 2 * J4 ^ 2 - 3 * J2 * (3 * J2 - 4 * J4)) ≤
          J2 * (κ ^ 2 * J4 ^ 2 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hJ2.le
      have hB : 0 ≤ κ ^ 2 * J2 * J4 * (3 * J2 - 4 * J4) :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg κ) hJ2.le) hJ4.le) (by linarith)
      have h1 : κ * ((J4 * (κ * J4 / 3) - K4 * J2) * J2) ≤
          κ * (κ * J4 / 3 * J2 ^ 2 / 4) := by
        rw [hκN]
        linarith
      exact le_of_mul_le_mul_left h1 hpos

/-- Pure algebra: the bound of the third cumulant from the bounds of its two parts. -/
lemma cum3_algebra {K J N P a b : ℝ} (hK : 0 ≤ K) (hN0 : 0 ≤ N) (hN1 : N ≤ K * J ^ 2 / 4)
    (hP0 : 0 ≤ P) (hP1 : P ≤ J ^ 2 / 4) (hab : a ^ 2 + b ^ 2 = 1) :
    |a * (a ^ 2 * (N - 2 * K * P) - b ^ 2 * N)| ≤ K * J ^ 2 / 2 := by
  have ha2' : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2' : 0 ≤ b ^ 2 := sq_nonneg b
  have ha21 : a ^ 2 ≤ 1 := by linarith
  have hKJ : 0 ≤ K * J ^ 2 := mul_nonneg hK (sq_nonneg _)
  have hKP : 0 ≤ K * P := mul_nonneg hK hP0
  have hKP1 : K * P ≤ K * (J ^ 2 / 4) := mul_le_mul_of_nonneg_left hP1 hK
  have h1 : a ^ 2 * N ≤ N := mul_le_of_le_one_left hN0 ha21
  have h1' : 0 ≤ a ^ 2 * N := mul_nonneg ha2' hN0
  have h2 : 0 ≤ a ^ 2 * (K * P) := mul_nonneg ha2' hKP
  have h2' : a ^ 2 * (K * P) ≤ a ^ 2 * (K * (J ^ 2 / 4)) :=
    mul_le_mul_of_nonneg_left hKP1 ha2'
  have h3 : 0 ≤ b ^ 2 * N := mul_nonneg hb2' hN0
  have h3' : b ^ 2 * N ≤ b ^ 2 * (K * J ^ 2 / 4) := mul_le_mul_of_nonneg_left hN1 hb2'
  have h4 : a ^ 2 * (K * J ^ 2) ≤ K * J ^ 2 := mul_le_of_le_one_left hKJ ha21
  have hb2e : b ^ 2 = 1 - a ^ 2 := by linarith
  have hy1 : a ^ 2 * (N - 2 * K * P) - b ^ 2 * N ≤ K * J ^ 2 / 2 := by linarith
  have hy2 : -(K * J ^ 2 / 2) ≤ a ^ 2 * (N - 2 * K * P) - b ^ 2 * N := by
    rw [hb2e] at h3' ⊢
    linarith
  have habs : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by rw [← pow_two]; exact ha21)
  have hyabs : |a ^ 2 * (N - 2 * K * P) - b ^ 2 * N| ≤ K * J ^ 2 / 2 := abs_le.mpr ⟨hy2, hy1⟩
  rw [abs_mul]
  calc |a| * |a ^ 2 * (N - 2 * K * P) - b ^ 2 * N|
      ≤ 1 * (K * J ^ 2 / 2) := mul_le_mul habs hyabs (abs_nonneg _) zero_le_one
    _ = K * J ^ 2 / 2 := one_mul _

/-- **THE THIRD CUMULANT.** For `κ ≥ 0` and `a² + b² = 1`: the third central moment of
`a u + b v` (`u` the longitudinal coordinate, `v` a transverse one) under the one-link law is at
most half the mean in absolute value. In the unnormalised integrals. -/
lemma third_cumulant_bound {κ : ℝ} (hκ : 0 ≤ κ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    |a ^ 3 * ((hbK 2 κ - hbK 4 κ) * hbJ 2 κ ^ 2 -
          3 * (hbJ 2 κ - hbJ 4 κ) * hbJ 2 κ * hbK 2 κ + 2 * hbK 2 κ ^ 3) +
        a * b ^ 2 * ((hbK 4 κ * hbJ 2 κ - hbJ 4 κ * hbK 2 κ) * hbJ 2 κ)| ≤
      hbK 2 κ * hbJ 2 κ ^ 2 / 2 := by
  obtain ⟨hN0, hN1⟩ := cum3_N hκ
  have hP0 : 0 ≤ hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - hbK 2 κ ^ 2 := by
    have := var_nonneg κ
    linarith
  have hP1 : hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - hbK 2 κ ^ 2 ≤ hbJ 2 κ ^ 2 / 4 := by
    have h := variance_le hκ
    rw [← hbK2_eq κ] at h
    exact h
  have h := cum3_algebra (hbK2_nonneg hκ) hN0 hN1 hP0 hP1 hab
  have hE : a ^ 3 * ((hbK 2 κ - hbK 4 κ) * hbJ 2 κ ^ 2 -
        3 * (hbJ 2 κ - hbJ 4 κ) * hbJ 2 κ * hbK 2 κ + 2 * hbK 2 κ ^ 3) +
      a * b ^ 2 * ((hbK 4 κ * hbJ 2 κ - hbJ 4 κ * hbK 2 κ) * hbJ 2 κ) =
      a * (a ^ 2 * ((hbJ 4 κ * hbK 2 κ - hbK 4 κ * hbJ 2 κ) * hbJ 2 κ -
        2 * hbK 2 κ * (hbJ 2 κ * (hbJ 2 κ - hbJ 4 κ) - hbK 2 κ ^ 2)) -
        b ^ 2 * ((hbJ 4 κ * hbK 2 κ - hbK 4 κ * hbJ 2 κ) * hbJ 2 κ)) := by
    ring
  rw [hE]
  exact h

end Mean

/-! ### Taylor's formula to the second order -/

section Taylor

open Set

/-- One side: a bound from above of the third derivative on `[0, t]`. -/
lemma taylor_two_le {F F1 F2 F3 : ℝ → ℝ} (h0 : ∀ b, HasDerivAt F (F1 b) b)
    (h1 : ∀ b, HasDerivAt F1 (F2 b) b) (h2 : ∀ b, HasDerivAt F2 (F3 b) b) {t C : ℝ}
    (ht : 0 ≤ t) (hC : ∀ b ∈ Icc (0 : ℝ) t, F3 b ≤ C) :
    F t - F 0 - t * F1 0 - t ^ 2 / 2 * F2 0 ≤ C * t ^ 3 / 6 := by
  -- the second derivative
  have hA : ∀ b ∈ Icc (0 : ℝ) t, F2 b - F2 0 ≤ C * b := by
    intro b hb
    have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) t)
      (fun x _ ↦ (h2 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (h2 x).differentiableAt.differentiableWithinAt)
      (C := C) (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(h2 x).deriv]
        exact hC x ⟨hx.1.le, hx.2.le⟩) 0 ⟨le_rfl, ht⟩ b hb hb.1
    linarith
  -- the first derivative
  have hG1 : ∀ b, HasDerivAt (fun b : ℝ ↦ F1 b - F1 0 - b * F2 0 - C * b ^ 2 / 2)
      (F2 b - F2 0 - C * b) b := by
    intro b
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by
      have h := hasDerivAt_pow 2 b
      simpa using h
    have h := (((h1 b).sub_const (F1 0)).sub ((hasDerivAt_id' b).mul_const (F2 0))).sub
      ((hp.const_mul C).div_const 2)
    refine h.congr_deriv ?_
    ring
  have hB : ∀ b ∈ Icc (0 : ℝ) t, F1 b - F1 0 - b * F2 0 - C * b ^ 2 / 2 ≤ 0 := by
    intro b hb
    have hanti : AntitoneOn (fun b : ℝ ↦ F1 b - F1 0 - b * F2 0 - C * b ^ 2 / 2) (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun x _ ↦ (hG1 x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hG1 x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hG1 x).deriv]
          linarith [hA x ⟨hx.1.le, hx.2.le⟩])
    have h := hanti ⟨le_rfl, ht⟩ hb hb.1
    have e : F1 0 - F1 0 - 0 * F2 0 - C * 0 ^ 2 / 2 = 0 := by ring
    exact le_trans h (le_of_eq e)
  -- the function
  have hG0 : ∀ b, HasDerivAt
      (fun b : ℝ ↦ F b - F 0 - b * F1 0 - b ^ 2 / 2 * F2 0 - C * b ^ 3 / 6)
      (F1 b - F1 0 - b * F2 0 - C * b ^ 2 / 2) b := by
    intro b
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by
      have h := hasDerivAt_pow 2 b
      simpa using h
    have hp3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * b ^ 2) b := by
      have h := hasDerivAt_pow 3 b
      simpa using h
    have h := ((((h0 b).sub_const (F 0)).sub ((hasDerivAt_id' b).mul_const (F1 0))).sub
      ((hp2.div_const 2).mul_const (F2 0))).sub ((hp3.const_mul C).div_const 6)
    refine h.congr_deriv ?_
    ring
  have hanti : AntitoneOn
      (fun b : ℝ ↦ F b - F 0 - b * F1 0 - b ^ 2 / 2 * F2 0 - C * b ^ 3 / 6) (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x _ ↦ (hG0 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hG0 x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hG0 x).deriv]
        exact hB x ⟨hx.1.le, hx.2.le⟩)
  have h := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have e : F 0 - F 0 - 0 * F1 0 - (0 : ℝ) ^ 2 / 2 * F2 0 - C * 0 ^ 3 / 6 = 0 := by ring
  have h' : F t - F 0 - t * F1 0 - t ^ 2 / 2 * F2 0 - C * t ^ 3 / 6 ≤ 0 :=
    le_trans h (le_of_eq e)
  linarith

/-- **Taylor's formula to the second order, with a bound of the third derivative.** -/
lemma taylor_two_abs {F F1 F2 F3 : ℝ → ℝ} (h0 : ∀ b, HasDerivAt F (F1 b) b)
    (h1 : ∀ b, HasDerivAt F1 (F2 b) b) (h2 : ∀ b, HasDerivAt F2 (F3 b) b) {t C : ℝ}
    (ht : 0 ≤ t) (hC : ∀ b ∈ Icc (0 : ℝ) t, |F3 b| ≤ C) :
    |F t - F 0 - t * F1 0 - t ^ 2 / 2 * F2 0| ≤ C * t ^ 3 / 6 := by
  have hup := taylor_two_le h0 h1 h2 ht (fun b hb ↦ (abs_le.mp (hC b hb)).2)
  have hlo := taylor_two_le (F := fun b ↦ -F b) (F1 := fun b ↦ -F1 b) (F2 := fun b ↦ -F2 b)
    (F3 := fun b ↦ -F3 b) (fun b ↦ (h0 b).neg) (fun b ↦ (h1 b).neg) (fun b ↦ (h2 b).neg) ht
    (fun b hb ↦ neg_le.mp (abs_le.mp (hC b hb)).1)
  have hlo' : -(F t) - -(F 0) - t * -(F1 0) - t ^ 2 / 2 * -(F2 0) ≤ C * t ^ 3 / 6 := hlo
  rw [abs_le]
  constructor
  · linarith
  · exact hup

end Taylor

/-! ### The logarithm of a tilted partition function: its three derivatives, and Taylor's bound -/

section TiltCum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The unnormalised `k`-th moment of `X` under the tilted weight `exp (f + b X)`. -/
def tz (μ : Measure Ω) (f X : Ω → ℝ) (k : ℕ) (b : ℝ) : ℝ :=
  ∫ x, X x ^ k * Real.exp (f x + b * X x) ∂μ

variable {f X : Ω → ℝ} {Cf CX : ℝ}

lemma hasDerivAt_tz (hf : Measurable f) (hX : Measurable X) (hfb : ∀ x, |f x| ≤ Cf)
    (hXb : ∀ x, |X x| ≤ CX) (k : ℕ) (b : ℝ) :
    HasDerivAt (tz μ f X k) (tz μ f X (k + 1) b) b := by
  have h := hasDerivAt_integral_tilt (μ := μ) hf hX (ψ := fun x ↦ X x ^ k)
    (hX.pow_const k) hfb hXb (Cψ := CX ^ k)
    (fun x ↦ (abs_pow (X x) k).le.trans (pow_le_pow_left₀ (abs_nonneg _) (hXb x) k)) b
  have e : (∫ x, X x ^ k * X x * Real.exp (f x + b * X x) ∂μ) = tz μ f X (k + 1) b := by
    unfold tz
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [pow_succ]
  exact h.congr_deriv e

lemma tz_zero_pos (hf : Measurable f) (hX : Measurable X) (hfb : ∀ x, |f x| ≤ Cf)
    (hXb : ∀ x, |X x| ≤ CX) (b : ℝ) : 0 < tz μ f X 0 b := by
  have h := weight_integral_pos (μ := μ) hf hX hfb hXb b
  unfold tz
  simpa only [pow_zero, one_mul] using h

/-- The derivative of a normalised moment. -/
lemma hasDerivAt_tu (hf : Measurable f) (hX : Measurable X) (hfb : ∀ x, |f x| ≤ Cf)
    (hXb : ∀ x, |X x| ≤ CX) (k : ℕ) (b : ℝ) :
    HasDerivAt (fun y ↦ tz μ f X k y / tz μ f X 0 y)
      (tz μ f X (k + 1) b / tz μ f X 0 b -
        tz μ f X k b / tz μ f X 0 b * (tz μ f X 1 b / tz μ f X 0 b)) b := by
  have hz := (tz_zero_pos (μ := μ) hf hX hfb hXb b).ne'
  have h0 : HasDerivAt (tz μ f X 0) (tz μ f X 1 b) b := hasDerivAt_tz hf hX hfb hXb 0 b
  have h := (hasDerivAt_tz (μ := μ) hf hX hfb hXb k b).div h0 hz
  refine h.congr_deriv ?_
  rw [sub_div, pow_two, mul_div_mul_right _ _ hz, ← div_mul_div_comm]

/-- **Taylor's bound for the logarithm of a tilted partition function.** If the third cumulant
of `X` under the laws `∝ exp (f + b X)`, `0 ≤ b ≤ t`, is at most `C` in absolute value, then
`log Z(t) - log Z(0) - t κ₁(0) - (t²/2) κ₂(0)` is at most `C t³ / 6` in absolute value. -/
theorem tilt_log_taylor (hf : Measurable f) (hX : Measurable X) (hfb : ∀ x, |f x| ≤ Cf)
    (hXb : ∀ x, |X x| ≤ CX) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ b ∈ Set.Icc (0 : ℝ) t,
      |tz μ f X 3 b / tz μ f X 0 b -
          3 * (tz μ f X 2 b / tz μ f X 0 b) * (tz μ f X 1 b / tz μ f X 0 b) +
          2 * (tz μ f X 1 b / tz μ f X 0 b) ^ 3| ≤ C) :
    |Real.log (tz μ f X 0 t) - Real.log (tz μ f X 0 0) -
        t * (tz μ f X 1 0 / tz μ f X 0 0) -
        t ^ 2 / 2 * (tz μ f X 2 0 / tz μ f X 0 0 -
          tz μ f X 1 0 / tz μ f X 0 0 * (tz μ f X 1 0 / tz μ f X 0 0))| ≤ C * t ^ 3 / 6 := by
  have hz : ∀ b, tz μ f X 0 b ≠ 0 := fun b ↦ (tz_zero_pos (μ := μ) hf hX hfb hXb b).ne'
  have d0 : ∀ b, HasDerivAt (fun y ↦ Real.log (tz μ f X 0 y))
      (tz μ f X 1 b / tz μ f X 0 b) b := fun b ↦ by
    have h0 : HasDerivAt (tz μ f X 0) (tz μ f X 1 b) b := hasDerivAt_tz hf hX hfb hXb 0 b
    exact h0.log (hz b)
  have d1 : ∀ b, HasDerivAt (fun y ↦ tz μ f X 1 y / tz μ f X 0 y)
      (tz μ f X 2 b / tz μ f X 0 b -
        tz μ f X 1 b / tz μ f X 0 b * (tz μ f X 1 b / tz μ f X 0 b)) b := fun b ↦
    hasDerivAt_tu hf hX hfb hXb 1 b
  have d2a : ∀ b, HasDerivAt (fun y ↦ tz μ f X 2 y / tz μ f X 0 y)
      (tz μ f X 3 b / tz μ f X 0 b -
        tz μ f X 2 b / tz μ f X 0 b * (tz μ f X 1 b / tz μ f X 0 b)) b := fun b ↦
    hasDerivAt_tu hf hX hfb hXb 2 b
  have d2 : ∀ b, HasDerivAt (fun y ↦ tz μ f X 2 y / tz μ f X 0 y -
        tz μ f X 1 y / tz μ f X 0 y * (tz μ f X 1 y / tz μ f X 0 y))
      (tz μ f X 3 b / tz μ f X 0 b -
          3 * (tz μ f X 2 b / tz μ f X 0 b) * (tz μ f X 1 b / tz μ f X 0 b) +
          2 * (tz μ f X 1 b / tz μ f X 0 b) ^ 3) b := fun b ↦ by
    have h := (d2a b).sub ((d1 b).mul (d1 b))
    refine h.congr_deriv ?_
    ring
  exact taylor_two_abs d0 d1 d2 ht hC

end TiltCum

/-! ### The bounds of the analytic core, divided by the powers of `J₂` -/

section Normalised

/-- The mixed moment of the fourth power, normalised. -/
def vk4 (κ : ℝ) : ℝ := hbK 4 κ / hbJ 2 κ

lemma hbJ4_eq_vq (κ : ℝ) : hbJ 4 κ = 3 * vq κ * hbJ 2 κ := by
  have h3 : (3 * hbJ 2 κ) ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 3) (J_pos 2 κ)).ne'
  have h := div_mul_cancel₀ (hbJ 4 κ) h3
  unfold vq
  linarith

lemma hbK2_eq_vm (κ : ℝ) : hbK 2 κ = vm κ * hbJ 2 κ := by
  unfold vm
  rw [div_mul_cancel₀ _ (J_pos 2 κ).ne']

lemma hbK4_eq_vk4 (κ : ℝ) : hbK 4 κ = vk4 κ * hbJ 2 κ := by
  unfold vk4
  rw [div_mul_cancel₀ _ (J_pos 2 κ).ne']

/-- With `q = vq κ`, `m = vm κ`, `k = vk4 κ`: the variance `p = 1 - 3 q - m²` lies in `[0, 1/4]`,
the anisotropy `1 - 4 q - m²` in `[-m²/3, 0]`, and `n = 3 q m - k` in `[0, m/4]`. -/
lemma normalised_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ 1 - 3 * vq κ - vm κ ^ 2 ∧ 1 - 3 * vq κ - vm κ ^ 2 ≤ 1 / 4 ∧
    1 - 4 * vq κ - vm κ ^ 2 ≤ 0 ∧ -(vm κ ^ 2 / 3) ≤ 1 - 4 * vq κ - vm κ ^ 2 ∧
    0 ≤ 3 * vq κ * vm κ - vk4 κ ∧ 3 * vq κ * vm κ - vk4 κ ≤ vm κ / 4 := by
  have hJ := J_pos 2 κ
  have h4 := hbJ4_eq_vq κ
  have h2 := hbK2_eq_vm κ
  have hk4 := hbK4_eq_vk4 κ
  have hP0 := var_nonneg κ
  have hP1 := variance_le hκ
  rw [← hbK2_eq κ] at hP1
  obtain ⟨hG0, hG1⟩ := var_gap hκ
  obtain ⟨hN0, hN1⟩ := cum3_N hκ
  obtain ⟨J, hJd⟩ : ∃ J : ℝ, J = hbJ 2 κ := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = vq κ := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = vm κ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = vk4 κ := ⟨_, rfl⟩
  rw [← hJd, ← hqd] at h4
  rw [← hJd, ← hmd] at h2
  rw [← hJd, ← hkd] at hk4
  rw [← hJd] at hJ
  rw [h4, h2, ← hJd] at hP0 hP1 hG0 hG1
  rw [h4, h2, hk4, ← hJd] at hN0 hN1
  rw [← hqd, ← hmd, ← hkd]
  have hJ2 : 0 < J ^ 2 := pow_pos hJ 2
  have hJ3 : 0 < J ^ 3 := pow_pos hJ 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : 0 ≤ J ^ 2 * (1 - 3 * q - m ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right h hJ2
  · have h : J ^ 2 * (1 - 3 * q - m ^ 2) ≤ J ^ 2 * (1 / 4) := by linarith
    exact le_of_mul_le_mul_left h hJ2
  · have h : J ^ 2 * (1 - 4 * q - m ^ 2) ≤ J ^ 2 * 0 := by linarith
    exact le_of_mul_le_mul_left h hJ2
  · have h : J ^ 2 * (-(m ^ 2 / 3)) ≤ J ^ 2 * (1 - 4 * q - m ^ 2) := by linarith
    exact le_of_mul_le_mul_left h hJ2
  · have h : 0 ≤ J ^ 3 * (3 * q * m - k) := by linarith
    exact nonneg_of_mul_nonneg_right h hJ3
  · have h : J ^ 3 * (3 * q * m - k) ≤ J ^ 3 * (m / 4) := by linarith
    exact le_of_mul_le_mul_left h hJ3

/-- Pure algebra: the second cumulant is within `2 m² / 3` of `4 q - 2 m² / 3`. -/
lemma cum2_algebra {a b q m : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (hG0 : 1 - 4 * q - m ^ 2 ≤ 0)
    (hG1 : -(m ^ 2 / 3) ≤ 1 - 4 * q - m ^ 2) :
    |4 * a ^ 2 * (1 - 3 * q) + 4 * b ^ 2 * q - 2 * a * m * (2 * a * m) -
        (4 * q - 2 / 3 * m ^ 2)| ≤ 2 / 3 * m ^ 2 := by
  have e : 4 * a ^ 2 * (1 - 3 * q) + 4 * b ^ 2 * q - 2 * a * m * (2 * a * m) -
      (4 * q - 2 / 3 * m ^ 2) = 4 * a ^ 2 * (1 - 4 * q - m ^ 2) + 2 / 3 * m ^ 2 := by
    linear_combination (4 * q) * hab
  have ha21 : a ^ 2 ≤ 1 := by linarith [sq_nonneg b]
  have h1 : a ^ 2 * (1 - 4 * q - m ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hG0
  have h2 : a ^ 2 * (-(m ^ 2 / 3)) ≤ a ^ 2 * (1 - 4 * q - m ^ 2) :=
    mul_le_mul_of_nonneg_left hG1 (sq_nonneg a)
  have h3 : a ^ 2 * m ^ 2 ≤ m ^ 2 := mul_le_of_le_one_left (sq_nonneg m) ha21
  rw [e, abs_le]
  constructor <;> linarith

end Normalised

/-! ## The expansion of the logarithm of the one-link partition function of SU(2) -/

section Expansion

open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SwapDefectEnlargement
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ### The inner product of the first columns -/

/-- The real inner product of the first columns of two matrices. -/
def qip (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (A 0 0).re * (B 0 0).re + (A 0 0).im * (B 0 0).im +
    ((A 1 0).re * (B 1 0).re + (A 1 0).im * (B 1 0).im)

lemma cs4 (a b c d e f g h : ℝ) :
    (a * e + b * f + (c * g + d * h)) ^ 2 ≤
      (a * a + b * b + (c * c + d * d)) * (e * e + f * f + (g * g + h * h)) := by
  linarith [sq_nonneg (a * f - b * e), sq_nonneg (a * g - c * e), sq_nonneg (a * h - d * e),
    sq_nonneg (b * g - c * f), sq_nonneg (b * h - d * f), sq_nonneg (c * h - d * g)]

lemma qip_sq_le (A B : Matrix (Fin 2) (Fin 2) ℂ) : qip A B ^ 2 ≤ qn A * qn B := by
  unfold qn qip
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  exact cs4 _ _ _ _ _ _ _ _

lemma qn_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : qn (A + B) = qn A + qn B + 2 * qip A B := by
  unfold qn qip
  simp only [Matrix.add_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

lemma qn_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) : qn (A - B) = qn A + qn B - 2 * qip A B := by
  unfold qn qip
  simp only [Matrix.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

lemma qn_sub_smul (x y : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    qn ((x : ℂ) • A - (y : ℂ) • B) = x ^ 2 * qn A + y ^ 2 * qn B - 2 * x * y * qip A B := by
  unfold qn qip
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

lemma qn_smul (x : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) : qn ((x : ℂ) • A) = x ^ 2 * qn A := by
  unfold qn
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

/-- The triangle inequality of the norm of the first column. -/
lemma sqrt_qn_add_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Real.sqrt (qn (A + B)) ≤ Real.sqrt (qn A) + Real.sqrt (qn B) := by
  have hA := qn_nonneg A
  have hB := qn_nonneg B
  have hcs := qip_sq_le A B
  have hip : qip A B ≤ Real.sqrt (qn A) * Real.sqrt (qn B) := by
    rw [← Real.sqrt_mul hA]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
  have hsum : qn (A + B) ≤ (Real.sqrt (qn A) + Real.sqrt (qn B)) ^ 2 := by
    rw [qn_add, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  calc Real.sqrt (qn (A + B)) ≤ Real.sqrt ((Real.sqrt (qn A) + Real.sqrt (qn B)) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (qn A) + Real.sqrt (qn B) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma qShape_conjTranspose {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) : QShape Mᴴ := by
  constructor
  · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, h.1, Complex.star_def]
  · rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, h.2, Complex.star_def,
      Complex.conj_conj, neg_neg]

lemma qn_conjTranspose {M : Matrix (Fin 2) (Fin 2) ℂ} (h : QShape M) : qn Mᴴ = qn M := by
  have e10 : Mᴴ 1 0 = -M 1 0 := by
    rw [Matrix.conjTranspose_apply, h.2, Complex.star_def, map_neg, Complex.conj_conj]
  unfold qn
  rw [e10, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj, Complex.normSq_neg]

/-! ### The third moment of the trace, and the moments of a pairing under a class weight -/

open Real in
lemma weyl_m3 (c : ℝ) :
    ∫ g, χ g ^ 3 * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      2 / π * (8 * (hbK 2 (2 * c) - hbK 4 (2 * c))) := by
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun y : ℝ ↦ y ^ 3 * Real.exp (c * y))
    (by fun_prop)
  rw [h]
  congr 1
  unfold hbK
  rw [← intervalIntegral.integral_sub ((cont_K 2 (2 * c)).intervalIntegrable _ _)
    ((cont_K 4 (2 * c)).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show c * (2 * cos θ) = 2 * c * cos θ by ring]
  linear_combination (8 * Real.exp (2 * c * cos θ) * sin θ ^ 2 * cos θ) * (Real.cos_sq' θ)

/-- **The first three moments of `a χ + b χ (x ·)` under the class weight `exp (c χ)`**, for a
member `x` of trace zero. -/
lemma class_moments_exact (c a b : ℝ) {x : SU2Group} (hx : χ x = 0) :
    (∫ g, (a * χ g + b * χ (x * g)) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
        2 / Real.pi * (2 * a * hbK 2 (2 * c))) ∧
    (∫ g, (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group) =
        2 / Real.pi * (4 * a ^ 2 * (hbJ 2 (2 * c) - hbJ 4 (2 * c)) +
          4 / 3 * b ^ 2 * hbJ 4 (2 * c))) ∧
    (∫ g, (a * χ g + b * χ (x * g)) ^ 3 * Real.exp (c * χ g) ∂(probHaar SU2Group) =
        2 / Real.pi * (8 * a ^ 3 * (hbK 2 (2 * c) - hbK 4 (2 * c)) +
          8 * a * b ^ 2 * hbK 4 (2 * c))) := by
  have hexp : Continuous fun y : ℝ ↦ Real.exp (c * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp1 : Continuous fun y : ℝ ↦ y * Real.exp (c * y) := continuous_id.mul hexp
  have hw : Continuous fun g : SU2Group ↦ Real.exp (c * χ g) := hexp.comp continuous_chi
  have hcx : Continuous fun g : SU2Group ↦ χ (x * g) :=
    continuous_chi.comp (continuous_const_mul x)
  have hodd : ∀ g : SU2Group, χ (x * g⁻¹) = -χ (x * g) := chi_mul_inv_of_traceless hx
  have hinv : ∀ g : SU2Group, χ g⁻¹ = χ g := charPlaq_inv SU2Group su2FundRep
  -- the odd integrals vanish
  have hn1 : ∫ g, χ (x * g) * Real.exp (c * χ g) ∂(probHaar SU2Group) = 0 :=
    haar_integral_eq_zero_of_odd (hcx.mul hw) fun g ↦ by
      rw [hodd, hinv]
      ring
  have hn11 : ∫ g, χ g * χ (x * g) * Real.exp (c * χ g) ∂(probHaar SU2Group) = 0 :=
    haar_integral_eq_zero_of_odd ((continuous_chi.mul hcx).mul hw) fun g ↦ by
      rw [hodd, hinv]
      ring
  have hn21 : ∫ g, χ g ^ 2 * χ (x * g) * Real.exp (c * χ g) ∂(probHaar SU2Group) = 0 :=
    haar_integral_eq_zero_of_odd (((continuous_chi.pow 2).mul hcx).mul hw) fun g ↦ by
      rw [hodd, hinv]
      ring
  have hn3 : ∫ g, χ (x * g) ^ 3 * Real.exp (c * χ g) ∂(probHaar SU2Group) = 0 :=
    haar_integral_eq_zero_of_odd ((hcx.pow 3).mul hw) fun g ↦ by
      rw [hodd, hinv]
      ring
  -- the transverse second moments
  have hT0 := haar_second_moment_traceless hexp hx
  have hT1 := haar_second_moment_traceless hexp1 hx
  have i0 : Integrable (fun g : SU2Group ↦ Real.exp (c * χ g)) (probHaar SU2Group) :=
    integrable_haar hw
  have i1 : Integrable (fun g : SU2Group ↦ χ g * Real.exp (c * χ g)) (probHaar SU2Group) :=
    integrable_haar (continuous_chi.mul hw)
  have i2 : Integrable (fun g : SU2Group ↦ χ g ^ 2 * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((continuous_chi.pow 2).mul hw)
  have i3 : Integrable (fun g : SU2Group ↦ χ g ^ 3 * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((continuous_chi.pow 3).mul hw)
  have j1 : Integrable (fun g : SU2Group ↦ χ (x * g) * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar (hcx.mul hw)
  have j11 : Integrable (fun g : SU2Group ↦ χ g * χ (x * g) * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((continuous_chi.mul hcx).mul hw)
  have j2 : Integrable (fun g : SU2Group ↦ χ (x * g) ^ 2 * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((hcx.pow 2).mul hw)
  have j21 : Integrable (fun g : SU2Group ↦ χ g ^ 2 * χ (x * g) * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar (((continuous_chi.pow 2).mul hcx).mul hw)
  have j12 : Integrable (fun g : SU2Group ↦ χ (x * g) ^ 2 * (χ g * Real.exp (c * χ g)))
      (probHaar SU2Group) := integrable_haar ((hcx.pow 2).mul (continuous_chi.mul hw))
  have j3 : Integrable (fun g : SU2Group ↦ χ (x * g) ^ 3 * Real.exp (c * χ g))
      (probHaar SU2Group) := integrable_haar ((hcx.pow 3).mul hw)
  -- `∫ (4 - χ²) w = 4 m₀ - m₂` and `∫ (4 - χ²) χ w = 4 m₁ - m₃`
  have h4 : ∫ g, (4 - χ g ^ 2) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      4 * (∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group)) -
        ∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group) := by
    have hfun : (fun g : SU2Group ↦ (4 - χ g ^ 2) * Real.exp (c * χ g)) =
        fun g ↦ 4 * Real.exp (c * χ g) - χ g ^ 2 * Real.exp (c * χ g) := by
      funext g
      ring
    rw [hfun, integral_sub (i0.const_mul 4) i2, integral_const_mul]
  have h43 : ∫ g, (4 - χ g ^ 2) * (χ g * Real.exp (c * χ g)) ∂(probHaar SU2Group) =
      4 * (∫ g, χ g * Real.exp (c * χ g) ∂(probHaar SU2Group)) -
        ∫ g, χ g ^ 3 * Real.exp (c * χ g) ∂(probHaar SU2Group) := by
    have hfun : (fun g : SU2Group ↦ (4 - χ g ^ 2) * (χ g * Real.exp (c * χ g))) =
        fun g ↦ 4 * (χ g * Real.exp (c * χ g)) - χ g ^ 3 * Real.exp (c * χ g) := by
      funext g
      ring
    rw [hfun, integral_sub (i1.const_mul 4) i3, integral_const_mul]
  -- the first moment
  have hfirst : ∫ g, (a * χ g + b * χ (x * g)) * Real.exp (c * χ g) ∂(probHaar SU2Group) =
      a * ∫ g, χ g * Real.exp (c * χ g) ∂(probHaar SU2Group) := by
    have hfun : (fun g : SU2Group ↦ (a * χ g + b * χ (x * g)) * Real.exp (c * χ g)) =
        fun g ↦ a * (χ g * Real.exp (c * χ g)) + b * (χ (x * g) * Real.exp (c * χ g)) := by
      funext g
      ring
    rw [hfun, integral_add (i1.const_mul a) (j1.const_mul b), integral_const_mul,
      integral_const_mul, hn1, mul_zero, add_zero]
  -- the second moment
  have hsecond : ∫ g, (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (c * χ g)
        ∂(probHaar SU2Group) =
      a ^ 2 * (∫ g, χ g ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group)) +
        b ^ 2 * (∫ g, χ (x * g) ^ 2 * Real.exp (c * χ g) ∂(probHaar SU2Group)) := by
    have hfun : (fun g : SU2Group ↦ (a * χ g + b * χ (x * g)) ^ 2 * Real.exp (c * χ g)) =
        fun g ↦ a ^ 2 * (χ g ^ 2 * Real.exp (c * χ g)) +
          2 * a * b * (χ g * χ (x * g) * Real.exp (c * χ g)) +
          b ^ 2 * (χ (x * g) ^ 2 * Real.exp (c * χ g)) := by
      funext g
      ring
    have k12 : Integrable (fun g : SU2Group ↦ a ^ 2 * (χ g ^ 2 * Real.exp (c * χ g)) +
        2 * a * b * (χ g * χ (x * g) * Real.exp (c * χ g))) (probHaar SU2Group) :=
      (i2.const_mul _).add (j11.const_mul _)
    rw [hfun, integral_add k12 (j2.const_mul _),
      integral_add (i2.const_mul _) (j11.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, hn11, mul_zero, add_zero]
  -- the third moment
  have hthird : ∫ g, (a * χ g + b * χ (x * g)) ^ 3 * Real.exp (c * χ g)
        ∂(probHaar SU2Group) =
      a ^ 3 * (∫ g, χ g ^ 3 * Real.exp (c * χ g) ∂(probHaar SU2Group)) +
        3 * a * b ^ 2 *
          (∫ g, χ (x * g) ^ 2 * (χ g * Real.exp (c * χ g)) ∂(probHaar SU2Group)) := by
    have hfun : (fun g : SU2Group ↦ (a * χ g + b * χ (x * g)) ^ 3 * Real.exp (c * χ g)) =
        fun g ↦ a ^ 3 * (χ g ^ 3 * Real.exp (c * χ g)) +
          3 * a ^ 2 * b * (χ g ^ 2 * χ (x * g) * Real.exp (c * χ g)) +
          3 * a * b ^ 2 * (χ (x * g) ^ 2 * (χ g * Real.exp (c * χ g))) +
          b ^ 3 * (χ (x * g) ^ 3 * Real.exp (c * χ g)) := by
      funext g
      ring
    have k1 : Integrable (fun g : SU2Group ↦ a ^ 3 * (χ g ^ 3 * Real.exp (c * χ g)) +
        3 * a ^ 2 * b * (χ g ^ 2 * χ (x * g) * Real.exp (c * χ g))) (probHaar SU2Group) :=
      (i3.const_mul _).add (j21.const_mul _)
    have k2 : Integrable (fun g : SU2Group ↦ a ^ 3 * (χ g ^ 3 * Real.exp (c * χ g)) +
        3 * a ^ 2 * b * (χ g ^ 2 * χ (x * g) * Real.exp (c * χ g)) +
        3 * a * b ^ 2 * (χ (x * g) ^ 2 * (χ g * Real.exp (c * χ g)))) (probHaar SU2Group) :=
      k1.add (j12.const_mul _)
    rw [hfun, integral_add k2 (j3.const_mul _), integral_add k1 (j12.const_mul _),
      integral_add (i3.const_mul _) (j21.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hn21, hn3]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirst, weyl_m1]
    ring
  · rw [hsecond, hT0, h4, weyl_m0, weyl_m2]
    ring
  · rw [hthird, hT1, h43, weyl_m1, weyl_m3]
    ring

/-- The moments of `χ (u₀ ·)` under the weight `exp (pr B)`, reduced to a class weight. -/
lemma pairing_to_class {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (u₀ : SU2Group) :
    ∃ (r a b : ℝ) (x : SU2Group), 0 ≤ r ∧ r ^ 2 = qn B ∧ χ x = 0 ∧ a ^ 2 + b ^ 2 = 1 ∧
      pr Bᴴ u₀ = 2 * r * a ∧
      ∀ k : ℕ, ∫ g, χ (u₀ * g) ^ k * Real.exp (pr B g) ∂(probHaar SU2Group) =
        ∫ g, (a * χ g + b * χ (x * g)) ^ k * Real.exp (r * χ g) ∂(probHaar SU2Group) := by
  obtain ⟨r, u, hr, hr2, hBu⟩ := exists_polar hB
  have hprB : ∀ g, pr B g = r * χ (u * g) := fun g ↦ by
    rw [hBu, pr_smul, pr_rho]
  have hD' : QShape (su2FundRep.ρ u₀ * su2FundRep.ρ u⁻¹) :=
    qShape_mul (qShape_rho u₀) (qShape_rho u⁻¹)
  have hqn : qn (su2FundRep.ρ u₀ * su2FundRep.ρ u⁻¹) = 1 := by
    rw [qn_mul (qShape_rho u₀) (qShape_rho u⁻¹), qn_rho, qn_rho, mul_one]
  obtain ⟨b, x, -, hb2, hx, hD0⟩ :=
    exists_traceless_polar (qShape_sub_re hD') (sub_re_re (su2FundRep.ρ u₀ * su2FundRep.ρ u⁻¹))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((su2FundRep.ρ u₀ * su2FundRep.ρ u⁻¹) 0 0).re := ⟨_, rfl⟩
  have hprD : ∀ g, χ (u₀ * (u⁻¹ * g)) = a * χ g + b * χ (x * g) := fun g ↦ by
    rw [← pr_rho u₀ (u⁻¹ * g), pr_mul_left, pr_split, hD0, pr_smul, pr_rho, ← ha]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [hb2, qn_sub_re, hqn, ← ha]
    ring
  have hpB : pr Bᴴ u₀ = 2 * r * a := by
    have e1 : Bᴴ = (r : ℂ) • su2FundRep.ρ u⁻¹ := by
      rw [hBu, Matrix.conjTranspose_smul, rho_inv, Complex.star_def, Complex.conj_ofReal]
    have e2 : χ (u₀ * u⁻¹) = 2 * a := by
      rw [ha, ← su2FundRep.ρ_mul, chi_eq]
    rw [e1, pr_smul, pr_rho, class_comm chi_conj_all u⁻¹ u₀, e2]
    ring
  have hcB : Continuous fun g : SU2Group ↦ Real.exp (pr B g) :=
    Real.continuous_exp.comp (continuous_pr B)
  have hmap := probHaar_mul_left SU2Group u⁻¹
  have hφ : Continuous fun g : SU2Group ↦ u⁻¹ * g := continuous_const_mul u⁻¹
  have hw : ∀ g, Real.exp (pr B (u⁻¹ * g)) = Real.exp (r * χ g) := fun g ↦ by
    rw [hprB, mul_inv_cancel_left]
  refine ⟨r, a, b, x, hr, hr2, hx, hab, hpB, fun k ↦ ?_⟩
  have hck : Continuous fun g : SU2Group ↦ χ (u₀ * g) ^ k * Real.exp (pr B g) :=
    ((continuous_chi.comp (continuous_const_mul u₀)).pow k).mul hcB
  rw [← haar_integral_comp hφ hmap hck]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  have key : χ (u₀ * (u⁻¹ * g)) ^ k * Real.exp (pr B (u⁻¹ * g)) =
      (a * χ g + b * χ (x * g)) ^ k * Real.exp (r * χ g) := by rw [hprD, hw]
  exact key

/-- The unnormalised moments of `χ (u₀ ·)` under the weight `exp (pr B)`. -/
def pz (B : Matrix (Fin 2) (Fin 2) ℂ) (u₀ : SU2Group) (k : ℕ) : ℝ :=
  ∫ g, χ (u₀ * g) ^ k * Real.exp (pr B g) ∂(probHaar SU2Group)

lemma pz_zero (B : Matrix (Fin 2) (Fin 2) ℂ) (u₀ : SU2Group) :
    pz B u₀ 0 = ∫ g, Real.exp (pr B g) ∂(probHaar SU2Group) := by
  unfold pz
  simp only [pow_zero, one_mul]

/-- **THE FIRST THREE CUMULANTS OF A PAIRING OF SU(2).** Under the law `∝ exp (pr B)`, with
`κ = 2 √(qn B)`: the mean of `χ (u₀ ·)` is `2 q(κ) pr B^* u₀`, its variance is within
`2 m(κ)² / 3` of `4 q(κ) - 2 m(κ)² / 3`, and its third cumulant is at most `4 m(κ)` in absolute
value. -/
theorem su2_cumulants {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (u₀ : SU2Group) :
    0 < pz B u₀ 0 ∧
    pz B u₀ 1 / pz B u₀ 0 = 2 * vq (2 * Real.sqrt (qn B)) * pr Bᴴ u₀ ∧
    |pz B u₀ 2 / pz B u₀ 0 - pz B u₀ 1 / pz B u₀ 0 * (pz B u₀ 1 / pz B u₀ 0) -
        (4 * vq (2 * Real.sqrt (qn B)) - 2 / 3 * vm (2 * Real.sqrt (qn B)) ^ 2)| ≤
      2 / 3 * vm (2 * Real.sqrt (qn B)) ^ 2 ∧
    |pz B u₀ 3 / pz B u₀ 0 - 3 * (pz B u₀ 2 / pz B u₀ 0) * (pz B u₀ 1 / pz B u₀ 0) +
        2 * (pz B u₀ 1 / pz B u₀ 0) ^ 3| ≤ 4 * vm (2 * Real.sqrt (qn B)) := by
  obtain ⟨r, a, b, x, hr, hr2, hx, hab, hpB, hk⟩ := pairing_to_class hB u₀
  have hsq : Real.sqrt (qn B) = r := by
    rw [← hr2]
    exact Real.sqrt_sq hr
  rw [hsq, hpB]
  obtain ⟨m1, m2, m3⟩ := class_moments_exact r a b hx
  have hκ : (0 : ℝ) ≤ 2 * r := by linarith
  have e0 : pz B u₀ 0 = 2 / Real.pi * hbJ 2 (2 * r) := by
    rw [pz_zero]
    have h := hk 0
    simp only [pow_zero, one_mul] at h
    rw [h]
    exact weyl_m0 r
  have e1 : pz B u₀ 1 = 2 / Real.pi * (2 * a * hbK 2 (2 * r)) := by
    unfold pz
    have h := hk 1
    simp only [pow_one] at h ⊢
    rw [h]
    exact m1
  have e2 : pz B u₀ 2 = 2 / Real.pi * (4 * a ^ 2 * (hbJ 2 (2 * r) - hbJ 4 (2 * r)) +
      4 / 3 * b ^ 2 * hbJ 4 (2 * r)) := by
    unfold pz
    rw [hk 2]
    exact m2
  have e3 : pz B u₀ 3 = 2 / Real.pi * (8 * a ^ 3 * (hbK 2 (2 * r) - hbK 4 (2 * r)) +
      8 * a * b ^ 2 * hbK 4 (2 * r)) := by
    unfold pz
    rw [hk 3]
    exact m3
  have hJ := J_pos 2 (2 * r)
  have h4 := hbJ4_eq_vq (2 * r)
  have h2 := hbK2_eq_vm (2 * r)
  have h4k := hbK4_eq_vk4 (2 * r)
  obtain ⟨hp0, hp1, hG0, hG1, hn0, hn1⟩ := normalised_bounds hκ
  have hm0 := vm_nonneg hκ
  have hmeq := vm_eq (2 * r)
  have hc : (0 : ℝ) < 2 / Real.pi := div_pos two_pos Real.pi_pos
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = 2 / Real.pi := ⟨_, rfl⟩
  obtain ⟨J, hJd⟩ : ∃ J : ℝ, J = hbJ 2 (2 * r) := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = vq (2 * r) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = vm (2 * r) := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = vk4 (2 * r) := ⟨_, rfl⟩
  rw [← hcd] at hc e0 e1 e2 e3
  rw [← hJd] at hJ e0
  rw [← hJd, ← hqd] at h4
  rw [← hJd, ← hmd] at h2
  rw [← hJd, ← hkd] at h4k
  rw [h2] at e1
  rw [h4, ← hJd] at e2
  rw [h2, h4k] at e3
  rw [← hqd, ← hmd] at hp0 hp1 hG0 hG1 hmeq
  rw [← hqd, ← hmd, ← hkd] at hn0 hn1
  rw [← hmd] at hm0
  rw [← hqd, ← hmd]
  have r1 : pz B u₀ 1 / pz B u₀ 0 = 2 * a * m := by
    rw [e1, e0, mul_div_mul_left _ _ hc.ne', show 2 * a * (m * J) = J * (2 * a * m) by ring,
      mul_div_cancel_left₀ _ hJ.ne']
  have r2 : pz B u₀ 2 / pz B u₀ 0 = 4 * a ^ 2 * (1 - 3 * q) + 4 * b ^ 2 * q := by
    rw [e2, e0, mul_div_mul_left _ _ hc.ne',
      show 4 * a ^ 2 * (J - 3 * q * J) + 4 / 3 * b ^ 2 * (3 * q * J) =
        J * (4 * a ^ 2 * (1 - 3 * q) + 4 * b ^ 2 * q) by ring,
      mul_div_cancel_left₀ _ hJ.ne']
  have r3 : pz B u₀ 3 / pz B u₀ 0 = 8 * a ^ 3 * (m - k) + 8 * a * b ^ 2 * k := by
    rw [e3, e0, mul_div_mul_left _ _ hc.ne',
      show 8 * a ^ 3 * (m * J - k * J) + 8 * a * b ^ 2 * (k * J) =
        J * (8 * a ^ 3 * (m - k) + 8 * a * b ^ 2 * k) by ring,
      mul_div_cancel_left₀ _ hJ.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]
    exact mul_pos hc hJ
  · rw [r1, hmeq]
    ring
  · rw [r2, r1]
    exact cum2_algebra hab hG0 hG1
  · rw [r3, r2, r1]
    have h := cum3_algebra (K := m) (J := 1) (N := 3 * q * m - k) (P := 1 - 3 * q - m ^ 2)
      hm0 hn0 (by rw [one_pow, mul_one]; exact hn1) hp0 (by rw [one_pow]; exact hp1) hab
    rw [one_pow, mul_one] at h
    have e : 8 * a ^ 3 * (m - k) + 8 * a * b ^ 2 * k -
        3 * (4 * a ^ 2 * (1 - 3 * q) + 4 * b ^ 2 * q) * (2 * a * m) + 2 * (2 * a * m) ^ 3 =
        8 * (a * (a ^ 2 * (3 * q * m - k - 2 * m * (1 - 3 * q - m ^ 2)) -
          b ^ 2 * (3 * q * m - k))) := by
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith

/-! ### The expansion -/

/-- The remainder of the expansion of the logarithm of the one-link partition function. -/
def etaD (t : ℝ) : ℝ := t ^ 2 * mbar (10 * t) ^ 2 / 3 + 2 / 3 * t ^ 3 * mbar (12 * t)

/-- The matrix of the first-order term: `2 t q(2 |M|) M^*`. -/
def meanMat (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * t * vq (2 * Real.sqrt (qn M)) : ℝ) : ℂ) • Mᴴ

lemma qShape_meanMat (t : ℝ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) :
    QShape (meanMat t M) :=
  qShape_smul (qShape_conjTranspose hM) _

lemma qn_meanMat (t : ℝ) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) :
    qn (meanMat t M) = (t * vm (2 * Real.sqrt (qn M))) ^ 2 := by
  unfold meanMat
  rw [qn_smul, qn_conjTranspose hM, vm_eq]
  have h := Real.sq_sqrt (qn_nonneg M)
  linear_combination (-(4 * t ^ 2 * vq (2 * Real.sqrt (qn M)) ^ 2)) * h

/-- **THE EXPANSION OF ONE FACTOR.** For a matrix `M` of the shape with `|M| ≤ 5 t` and a member
`u₀`: the logarithm of `∫ exp (pr (M + t ρ(u₀)))` is, up to `etaD t`, a constant plus the pairing
of `u₀` with the mean matrix of `M`. -/
theorem su2_logZ_expansion {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) {t : ℝ} (ht : 0 ≤ t)
    (hqM : qn M ≤ (5 * t) ^ 2) (u₀ : SU2Group) :
    |Real.log (∫ g, Real.exp (pr (M + (t : ℂ) • su2FundRep.ρ u₀) g) ∂(probHaar SU2Group)) -
        (Real.log (∫ g, Real.exp (pr M g) ∂(probHaar SU2Group)) +
          2 * t ^ 2 * vq (2 * Real.sqrt (qn M)) -
          t ^ 2 * vm (2 * Real.sqrt (qn M)) ^ 2 / 3) -
        pr (meanMat t M) u₀| ≤ etaD t := by
  obtain ⟨Cf, hCf⟩ := exists_abs_pr_le M
  obtain ⟨CX, hCX⟩ := exists_abs_pr_le (su2FundRep.ρ u₀)
  have hf : Measurable (pr M) := (continuous_pr M).measurable
  have hX : Measurable fun g : SU2Group ↦ χ (u₀ * g) :=
    (continuous_chi.comp (continuous_const_mul u₀)).measurable
  have hXb : ∀ g : SU2Group, |χ (u₀ * g)| ≤ CX := fun g ↦ by
    rw [← pr_rho]
    exact hCX g
  have htz : ∀ (k : ℕ) (b : ℝ),
      tz (probHaar SU2Group) (pr M) (fun g ↦ χ (u₀ * g)) k b =
        pz (M + (b : ℂ) • su2FundRep.ρ u₀) u₀ k := fun k b ↦ by
    unfold tz pz
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [pr_add, pr_smul, pr_rho]
  have hrM : Real.sqrt (qn M) ≤ 5 * t := (Real.sqrt_le_left (by positivity)).mpr hqM
  have hr0 : 0 ≤ Real.sqrt (qn M) := Real.sqrt_nonneg _
  have hT := tilt_log_taylor (μ := probHaar SU2Group) (f := pr M)
    (X := fun g ↦ χ (u₀ * g)) hf hX hCf hXb ht (C := 4 * mbar (12 * t)) (fun b hb ↦ by
      rw [htz 3 b, htz 2 b, htz 1 b, htz 0 b]
      obtain ⟨-, -, -, h3⟩ :=
        su2_cumulants (qShape_add hM (qShape_smul (qShape_rho u₀) b)) u₀
      refine le_trans h3 ?_
      have hsb : Real.sqrt (qn (M + (b : ℂ) • su2FundRep.ρ u₀)) ≤ 6 * t := by
        have h1 := sqrt_qn_add_le M ((b : ℂ) • su2FundRep.ρ u₀)
        have h2 : Real.sqrt (qn ((b : ℂ) • su2FundRep.ρ u₀)) = b := by
          rw [qn_smul, qn_rho, mul_one]
          exact Real.sqrt_sq hb.1
        rw [h2] at h1
        linarith [hb.2]
      have hκ0 : 0 ≤ 2 * Real.sqrt (qn (M + (b : ℂ) • su2FundRep.ρ u₀)) := by
        have := Real.sqrt_nonneg (qn (M + (b : ℂ) • su2FundRep.ρ u₀))
        linarith
      have h4 := vm_le_mbar hκ0
      have h5 := mbar_mono hκ0
        (by linarith : 2 * Real.sqrt (qn (M + (b : ℂ) • su2FundRep.ρ u₀)) ≤ 12 * t)
      linarith)
  rw [htz 0 t, htz 0 0, htz 1 0, htz 2 0] at hT
  have hM0 : M + ((0 : ℝ) : ℂ) • su2FundRep.ρ u₀ = M := by
    rw [Complex.ofReal_zero, zero_smul, add_zero]
  rw [hM0] at hT
  obtain ⟨-, hu1, hu2, -⟩ := su2_cumulants hM u₀
  have hκ0 : 0 ≤ 2 * Real.sqrt (qn M) := by linarith
  have hm0 := vm_nonneg hκ0
  have hm1 : vm (2 * Real.sqrt (qn M)) ≤ mbar (10 * t) :=
    le_trans (vm_le_mbar hκ0) (mbar_mono hκ0 (by linarith))
  have hm2 : vm (2 * Real.sqrt (qn M)) ^ 2 ≤ mbar (10 * t) ^ 2 := pow_le_pow_left₀ hm0 hm1 2
  have hpK : pr (meanMat t M) u₀ = 2 * t * vq (2 * Real.sqrt (qn M)) * pr Mᴴ u₀ := by
    unfold meanMat
    rw [pr_smul]
  rw [← pz_zero (M + (t : ℂ) • su2FundRep.ρ u₀) u₀, ← pz_zero M u₀, hpK]
  unfold etaD
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ,
      L1 = Real.log (pz (M + (t : ℂ) • su2FundRep.ρ u₀) u₀ 0) := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = Real.log (pz M u₀ 0) := ⟨_, rfl⟩
  obtain ⟨u1, hu1d⟩ : ∃ u1 : ℝ, u1 = pz M u₀ 1 / pz M u₀ 0 := ⟨_, rfl⟩
  obtain ⟨u2, hu2d⟩ : ∃ u2 : ℝ, u2 = pz M u₀ 2 / pz M u₀ 0 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = vq (2 * Real.sqrt (qn M)) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = vm (2 * Real.sqrt (qn M)) := ⟨_, rfl⟩
  obtain ⟨pM, hpMd⟩ : ∃ pM : ℝ, pM = pr Mᴴ u₀ := ⟨_, rfl⟩
  obtain ⟨m12, hm12d⟩ : ∃ m12 : ℝ, m12 = mbar (12 * t) := ⟨_, rfl⟩
  obtain ⟨m10, hm10d⟩ : ∃ m10 : ℝ, m10 = mbar (10 * t) := ⟨_, rfl⟩
  rw [← hL1, ← hL0, ← hu1d, ← hu2d, ← hm12d] at hT
  rw [← hu1d, ← hqd, ← hpMd] at hu1
  rw [← hu1d, ← hu2d, ← hqd, ← hmd] at hu2
  rw [← hmd, ← hm10d] at hm2
  rw [← hL1, ← hL0, ← hqd, ← hmd, ← hpMd, ← hm12d, ← hm10d]
  rw [abs_le] at hT hu2
  have ht2 : (0 : ℝ) ≤ t ^ 2 / 2 := by positivity
  have hBl := mul_le_mul_of_nonneg_left hu2.1 ht2
  have hBu := mul_le_mul_of_nonneg_left hu2.2 ht2
  have hmm := mul_le_mul_of_nonneg_left hm2 (sq_nonneg t)
  rw [hu1] at hT hBl hBu
  rw [abs_le]
  constructor <;> linarith [hT.1, hT.2]

/-- **THE MEAN MATRIX IS LIPSCHITZ WITH THE CONSTANT `t / 2`**: the radial map with the profile
`r ↦ t · vm (2 r)`, which is increasing, `t/2`-Lipschitz and at most `t r / 2`. -/
theorem meanMat_sub_le {M M' : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) (hM' : QShape M')
    {t : ℝ} (ht : 0 ≤ t) :
    qn (meanMat t M' - meanMat t M) ≤ (t / 2) ^ 2 * qn (M' - M) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (qn M) := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = Real.sqrt (qn M') := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact Real.sqrt_nonneg _
  have hr'0 : 0 ≤ r' := by
    rw [hr']
    exact Real.sqrt_nonneg _
  have hrr : r ^ 2 = qn M := by
    rw [hr]
    exact Real.sq_sqrt (qn_nonneg M)
  have hrr' : r' ^ 2 = qn M' := by
    rw [hr']
    exact Real.sq_sqrt (qn_nonneg M')
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 * t * vq (2 * r) := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l' : ℝ, l' = 2 * t * vq (2 * r') := ⟨_, rfl⟩
  have hdiff : meanMat t M' - meanMat t M = ((l' : ℂ) • M' - (l : ℂ) • M)ᴴ := by
    unfold meanMat
    rw [← hr, ← hr', ← hl, ← hl', Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hQ : QShape ((l' : ℂ) • M' - (l : ℂ) • M) :=
    qShape_sub (qShape_smul hM' l') (qShape_smul hM l)
  have hcs := qip_sq_le M' M
  rw [hdiff, qn_conjTranspose hQ, qn_sub_smul, qn_sub, ← hrr, ← hrr']
  rw [← hrr, ← hrr'] at hcs
  obtain ⟨ip, hip⟩ : ∃ ip : ℝ, ip = qip M' M := ⟨_, rfl⟩
  rw [← hip] at hcs ⊢
  have hipr : ip ≤ r' * r :=
    (abs_le_of_sq_le_sq' (by rw [mul_pow]; exact hcs) (mul_nonneg hr'0 hr0)).2
  -- the factors
  have hl0 : 0 ≤ l := by
    rw [hl]
    exact mul_nonneg (by linarith) (vq_pos _).le
  have hl1 : l ≤ t / 2 := by
    rw [hl]
    have h := mul_le_mul_of_nonneg_left (vq_le (2 * r)) (by linarith : (0 : ℝ) ≤ 2 * t)
    linarith
  have hl'1 : l' ≤ t / 2 := by
    rw [hl']
    have h := mul_le_mul_of_nonneg_left (vq_le (2 * r')) (by linarith : (0 : ℝ) ≤ 2 * t)
    linarith
  have hg : l * r = t * vm (2 * r) := by
    rw [hl, vm_eq]
    ring
  have hg' : l' * r' = t * vm (2 * r') := by
    rw [hl', vm_eq]
    ring
  have hll : l' * l ≤ t / 2 * (t / 2) := mul_le_mul hl'1 hl1 hl0 (by linarith)
  have hcip : (t ^ 2 / 2 - 2 * l' * l) * ip ≤ (t ^ 2 / 2 - 2 * l' * l) * (r' * r) :=
    mul_le_mul_of_nonneg_left hipr (by linarith)
  -- the profile is `t/2`-Lipschitz
  have hsq : (l' * r' - l * r) ^ 2 ≤ (t * (r' - r) / 2) ^ 2 := by
    rw [hg, hg']
    rcases le_total r r' with hle | hle
    · have h1 := vm_mono (by linarith : 2 * r ≤ 2 * r')
      have h2 := vm_sub_le (by linarith : (0 : ℝ) ≤ 2 * r) (by linarith : 2 * r ≤ 2 * r')
      have h3 : 0 ≤ t * vm (2 * r') - t * vm (2 * r) := by
        have := mul_le_mul_of_nonneg_left h1 ht
        linarith
      have h4 : t * vm (2 * r') - t * vm (2 * r) ≤ t * (r' - r) / 2 := by
        have := mul_le_mul_of_nonneg_left h2 ht
        linarith
      exact pow_le_pow_left₀ h3 h4 2
    · have h1 := vm_mono (by linarith : 2 * r' ≤ 2 * r)
      have h2 := vm_sub_le (by linarith : (0 : ℝ) ≤ 2 * r') (by linarith : 2 * r' ≤ 2 * r)
      have h3 : 0 ≤ t * vm (2 * r) - t * vm (2 * r') := by
        have := mul_le_mul_of_nonneg_left h1 ht
        linarith
      have h4 : t * vm (2 * r) - t * vm (2 * r') ≤ t * (r - r') / 2 := by
        have := mul_le_mul_of_nonneg_left h2 ht
        linarith
      have h5 := pow_le_pow_left₀ h3 h4 2
      have e1 : (t * vm (2 * r') - t * vm (2 * r)) ^ 2 =
          (t * vm (2 * r) - t * vm (2 * r')) ^ 2 := by ring
      have e2 : (t * (r' - r) / 2) ^ 2 = (t * (r - r') / 2) ^ 2 := by ring
      rw [e1, e2]
      exact h5
  linarith

end Expansion

/-! ## The switching estimate: a bounded tilt enlarges a distance of laws by a bounded factor -/

section Switch

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Nonempty Ω]

/-- The factor by which a tilt bounded by `ω / 2` can enlarge the distance of two laws. -/
def rhoW (ω : ℝ) : ℝ := (3 * Real.exp ω - 1) / 2

/-- **THE TILTED DISTANCE.** For two probability densities `p`, `p'` and a weight `w` with
`e^{-R} ≤ w ≤ e^{R}`: the `L¹` distance of the laws `∝ p w` and `∝ p' w` is at most
`(3 e^{2R} - 1) / 2` times the `L¹` distance of `p` and `p'`. -/
theorem tilt_l1_le {p p' w : Ω → ℝ} (hp : Measurable p) (hp' : Measurable p')
    (hw : Measurable w) {Cp Cp' : ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp'0 : ∀ x, 0 ≤ p' x)
    (hpb : ∀ x, p x ≤ Cp) (hp'b : ∀ x, p' x ≤ Cp') (hp1 : ∫ x, p x ∂μ = 1)
    (hp'1 : ∫ x, p' x ∂μ = 1) {R : ℝ} (hwlo : ∀ x, Real.exp (-R) ≤ w x)
    (hwhi : ∀ x, w x ≤ Real.exp R) :
    ∫ x, |p x * w x / (∫ y, p y * w y ∂μ) - p' x * w x / (∫ y, p' y * w y ∂μ)| ∂μ ≤
      rhoW (2 * R) * ∫ x, |p x - p' x| ∂μ := by
  have hE := Real.exp_pos R
  have hEn := Real.exp_pos (-R)
  have hEEn : Real.exp R * Real.exp (-R) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEE : Real.exp (2 * R) = Real.exp R * Real.exp R := by
    rw [← Real.exp_add, two_mul]
  have hw0 : ∀ x, 0 < w x := fun x ↦ lt_of_lt_of_le hEn (hwlo x)
  have ip : Integrable p μ := integrable_of_bdd hp (C := Cp) fun x ↦ by
    rw [abs_of_nonneg (hp0 x)]
    exact hpb x
  have ip' : Integrable p' μ := integrable_of_bdd hp' (C := Cp') fun x ↦ by
    rw [abs_of_nonneg (hp'0 x)]
    exact hp'b x
  have ipw : Integrable (fun x ↦ p x * w x) μ :=
    integrable_of_bdd (hp.mul hw) (C := Cp * Real.exp R) fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg (hp0 x) (hw0 x).le)]
      exact mul_le_mul (hpb x) (hwhi x) (hw0 x).le (le_trans (hp0 x) (hpb x))
  have ip'w : Integrable (fun x ↦ p' x * w x) μ :=
    integrable_of_bdd (hp'.mul hw) (C := Cp' * Real.exp R) fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg (hp'0 x) (hw0 x).le)]
      exact mul_le_mul (hp'b x) (hwhi x) (hw0 x).le (le_trans (hp'0 x) (hp'b x))
  have iabs : Integrable (fun x ↦ |p x - p' x|) μ := (ip.sub ip').abs
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ y, p y * w y ∂μ := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = ∫ y, p' y * w y ∂μ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∫ x, |p x - p' x| ∂μ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact integral_nonneg fun x ↦ abs_nonneg _
  -- the two masses are at least `e^{-R}`
  have hle : ∀ x, Real.exp (-R) * p x ≤ p x * w x := fun x ↦ by
    have := mul_le_mul_of_nonneg_left (hwlo x) (hp0 x)
    linarith
  have hle' : ∀ x, Real.exp (-R) * p' x ≤ p' x * w x := fun x ↦ by
    have := mul_le_mul_of_nonneg_left (hwlo x) (hp'0 x)
    linarith
  have hlo : Real.exp (-R) ≤ a := by
    have h : ∫ x, Real.exp (-R) * p x ∂μ ≤ ∫ x, p x * w x ∂μ :=
      integral_mono (ip.const_mul (Real.exp (-R))) ipw hle
    rw [integral_const_mul, hp1, mul_one] at h
    rw [ha]
    exact h
  have hlo' : Real.exp (-R) ≤ a' := by
    have h : ∫ x, Real.exp (-R) * p' x ∂μ ≤ ∫ x, p' x * w x ∂μ :=
      integral_mono (ip'.const_mul (Real.exp (-R))) ip'w hle'
    rw [integral_const_mul, hp'1, mul_one] at h
    rw [ha']
    exact h
  have ha0 : 0 < a := lt_of_lt_of_le hEn hlo
  have ha'0 : 0 < a' := lt_of_lt_of_le hEn hlo'
  -- the difference of the masses, by the oscillation inequality
  have hosc : |a - a'| ≤ D / 2 * (Real.exp R - Real.exp (-R)) := by
    have h := Measure.abs_integral_sub_mul_le μ p p' w ip ip' hw (by rw [hp1, hp'1])
      (Real.exp R - Real.exp (-R)) (fun g g' ↦ by
        rw [abs_le]
        constructor <;> linarith [hwlo g, hwhi g, hwlo g', hwhi g'])
    have hfun : (fun g ↦ (p g - p' g) * w g) = fun g ↦ p g * w g - p' g * w g := by
      funext g
      ring
    rw [hfun, integral_sub ipw ip'w, ← ha, ← ha'] at h
    unfold Measure.tv at h
    rw [← hD] at h
    exact h
  obtain ⟨i, hid⟩ : ∃ i : ℝ, i = a⁻¹ := ⟨_, rfl⟩
  obtain ⟨i', hi'd⟩ : ∃ i' : ℝ, i' = a'⁻¹ := ⟨_, rfl⟩
  have hi : a * i = 1 := by
    rw [hid]
    exact mul_inv_cancel₀ ha0.ne'
  have hi' : a' * i' = 1 := by
    rw [hi'd]
    exact mul_inv_cancel₀ ha'0.ne'
  have hi0 : 0 < i := by
    rw [hid]
    exact inv_pos.mpr ha0
  have hi'0 : 0 < i' := by
    rw [hi'd]
    exact inv_pos.mpr ha'0
  have hiE : i ≤ Real.exp R := by
    have h1 : i * Real.exp (-R) ≤ i * a := mul_le_mul_of_nonneg_left hlo hi0.le
    have h3 : i * Real.exp (-R) ≤ Real.exp R * Real.exp (-R) := by
      rw [hEEn]
      linarith
    exact le_of_mul_le_mul_right h3 hEn
  -- the pointwise bound
  have hpt : ∀ x, |p x * w x * i - p' x * w x * i'| ≤
      Real.exp R * i * |p x - p' x| + |a' - a| * i * i' * (p' x * w x) := by
    intro x
    have e : p x * w x * i - p' x * w x * i' =
        (p x - p' x) * (w x * i) + (a' - a) * i * i' * (p' x * w x) := by
      linear_combination (-(p' x * w x * i)) * hi' + (p' x * w x * i') * hi
    rw [e]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (mul_pos (hw0 x) hi0)]
      have h1 : w x * i ≤ Real.exp R * i := mul_le_mul_of_nonneg_right (hwhi x) hi0.le
      calc |p x - p' x| * (w x * i) ≤ |p x - p' x| * (Real.exp R * i) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = Real.exp R * i * |p x - p' x| := by ring
    · refine le_of_eq ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hi0, abs_of_pos hi'0,
        abs_of_nonneg (mul_nonneg (hp'0 x) (hw0 x).le)]
  -- integrate
  have hfun : (fun x ↦ |p x * w x / a - p' x * w x / a'|) =
      fun x ↦ |p x * w x * i - p' x * w x * i'| := by
    funext x
    rw [hid, hi'd, div_eq_mul_inv, div_eq_mul_inv]
  have hint : Integrable (fun x ↦ Real.exp R * i * |p x - p' x| +
      |a' - a| * i * i' * (p' x * w x)) μ :=
    (iabs.const_mul _).add (ip'w.const_mul _)
  have hN : ∫ x, |p x * w x * i - p' x * w x * i'| ∂μ ≤
      Real.exp R * i * D + |a' - a| * i * i' * a' := by
    have h := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) hint
      (Filter.Eventually.of_forall hpt)
    rw [integral_add (iabs.const_mul _) (ip'w.const_mul _), integral_const_mul,
      integral_const_mul, ← hD, ← ha'] at h
    exact h
  rw [← ha, ← ha', hfun, ← hD]
  unfold rhoW
  rw [hEE]
  have e1 : |a' - a| * i * i' * a' = |a' - a| * i := by
    linear_combination (|a' - a| * i) * hi'
  have h2 : Real.exp R * i * D ≤ Real.exp R * Real.exp R * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hiE hE.le) hD0
  have hosc' : |a' - a| ≤ D / 2 * (Real.exp R - Real.exp (-R)) := by
    rw [abs_sub_comm]
    exact hosc
  have h3 : |a' - a| * i ≤ D / 2 * (Real.exp R - Real.exp (-R)) * Real.exp R :=
    mul_le_mul hosc' hiE hi0.le (le_trans (abs_nonneg _) hosc')
  have key : Real.exp R * Real.exp R * D +
      D / 2 * (Real.exp R - Real.exp (-R)) * Real.exp R =
      (3 * (Real.exp R * Real.exp R) - 1) / 2 * D := by
    linear_combination (-(D / 2)) * hEEn
  rw [e1] at hN
  linarith

/-- **THE SWITCHING ESTIMATE.** On a probability space, for bounded measurable `φ`, `φ'`, `H`, `H'`
with `|H| ≤ R` and `|H' - H| ≤ d`: the `L¹` distance of the laws `∝ exp (φ + H)` and
`∝ exp (φ' + H')` is at most `(3 e^{2R} - 1) / 2` times the `L¹` distance of the laws
`∝ exp φ` and `∝ exp φ'`, plus `d`. -/
theorem switch_l1_le {φ φ' H H' : Ω → ℝ} (hφ : Measurable φ) (hφ' : Measurable φ')
    (hH : Measurable H) (hH' : Measurable H') {Cφ Cφ' R d : ℝ} (hφb : ∀ x, |φ x| ≤ Cφ)
    (hφ'b : ∀ x, |φ' x| ≤ Cφ') (hR : ∀ x, |H x| ≤ R) (hd : ∀ x, |H' x - H x| ≤ d) :
    ∫ x, |Real.exp (φ x + H x) / (∫ y, Real.exp (φ y + H y) ∂μ) -
        Real.exp (φ' x + H' x) / (∫ y, Real.exp (φ' y + H' y) ∂μ)| ∂μ ≤
      rhoW (2 * R) * (∫ x, |Real.exp (φ x) / (∫ y, Real.exp (φ y) ∂μ) -
        Real.exp (φ' x) / (∫ y, Real.exp (φ' y) ∂μ)| ∂μ) + d := by
  obtain ⟨x₀⟩ : Nonempty Ω := inferInstance
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) (hd x₀)
  have hH'b : ∀ x, |H' x| ≤ R + d := fun x ↦ by
    have h1 := abs_add_le (H' x - H x) (H x)
    rw [sub_add_cancel] at h1
    linarith [hR x, hd x]
  -- a bounded measurable exponent has an integrable exponential with a positive integral
  have key : ∀ {ψ : Ω → ℝ} {C : ℝ}, Measurable ψ → (∀ x, |ψ x| ≤ C) →
      Integrable (fun x ↦ Real.exp (ψ x)) μ ∧ 0 < ∫ x, Real.exp (ψ x) ∂μ := by
    intro ψ C hψ hψb
    have hi : Integrable (fun x ↦ Real.exp (ψ x)) μ :=
      integrable_of_bdd hψ.exp (C := Real.exp C) fun x ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hψb x))
    refine ⟨hi, ?_⟩
    have hm := integral_mono (integrable_const (μ := μ) (Real.exp (-C))) hi (fun x ↦
      Real.exp_le_exp.mpr (abs_le.mp (hψb x)).1)
    simp only [integral_const, probReal_univ, one_smul] at hm
    exact lt_of_lt_of_le (Real.exp_pos _) hm
  have hb1 : ∀ x, |φ x + H x| ≤ Cφ + R := fun x ↦
    le_trans (abs_add_le _ _) (add_le_add (hφb x) (hR x))
  have hb2 : ∀ x, |φ' x + H x| ≤ Cφ' + R := fun x ↦
    le_trans (abs_add_le _ _) (add_le_add (hφ'b x) (hR x))
  have hb3 : ∀ x, |φ' x + H' x| ≤ Cφ' + (R + d) := fun x ↦
    le_trans (abs_add_le _ _) (add_le_add (hφ'b x) (hH'b x))
  obtain ⟨-, hZφ⟩ := key hφ hφb
  obtain ⟨-, hZφ'⟩ := key hφ' hφ'b
  have k1 : Integrable (fun x ↦ Real.exp (φ x + H x)) μ ∧
      0 < ∫ x, Real.exp (φ x + H x) ∂μ := key (hφ.add hH) hb1
  have k2 : Integrable (fun x ↦ Real.exp (φ' x + H x)) μ ∧
      0 < ∫ x, Real.exp (φ' x + H x) ∂μ := key (hφ'.add hH) hb2
  have k3 : Integrable (fun x ↦ Real.exp (φ' x + H' x)) μ ∧
      0 < ∫ x, Real.exp (φ' x + H' x) ∂μ := key (hφ'.add hH') hb3
  obtain ⟨i1, hZ1⟩ := k1
  obtain ⟨i2, hZ2⟩ := k2
  obtain ⟨i3, hZ3⟩ := k3
  obtain ⟨Zφ, hZφd⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (φ y) ∂μ := ⟨_, rfl⟩
  obtain ⟨Zφ', hZφ'd⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (φ' y) ∂μ := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1d⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (φ y + H y) ∂μ := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2d⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (φ' y + H y) ∂μ := ⟨_, rfl⟩
  obtain ⟨Z3, hZ3d⟩ : ∃ Z : ℝ, Z = ∫ y, Real.exp (φ' y + H' y) ∂μ := ⟨_, rfl⟩
  rw [← hZφd] at hZφ
  rw [← hZφ'd] at hZφ'
  rw [← hZ1d] at hZ1
  rw [← hZ2d] at hZ2
  rw [← hZ3d] at hZ3
  rw [← hZφd, ← hZφ'd, ← hZ1d, ← hZ3d]
  -- step 1: the exponent `φ` becomes `φ'` under the same tilt
  have step1 : ∫ x, |Real.exp (φ x + H x) / Z1 - Real.exp (φ' x + H x) / Z2| ∂μ ≤
      rhoW (2 * R) * ∫ x, |Real.exp (φ x) / Zφ - Real.exp (φ' x) / Zφ'| ∂μ := by
    have h : ∫ x, |Real.exp (φ x) / Zφ * Real.exp (H x) /
          (∫ y, Real.exp (φ y) / Zφ * Real.exp (H y) ∂μ) -
        Real.exp (φ' x) / Zφ' * Real.exp (H x) /
          (∫ y, Real.exp (φ' y) / Zφ' * Real.exp (H y) ∂μ)| ∂μ ≤
        rhoW (2 * R) * ∫ x, |Real.exp (φ x) / Zφ - Real.exp (φ' x) / Zφ'| ∂μ :=
      tilt_l1_le (μ := μ) (p := fun x ↦ Real.exp (φ x) / Zφ)
      (p' := fun x ↦ Real.exp (φ' x) / Zφ') (w := fun x ↦ Real.exp (H x))
      (hφ.exp.div_const _) (hφ'.exp.div_const _) hH.exp
      (Cp := Real.exp Cφ / Zφ) (Cp' := Real.exp Cφ' / Zφ')
      (fun x ↦ div_nonneg (Real.exp_pos _).le hZφ.le)
      (fun x ↦ div_nonneg (Real.exp_pos _).le hZφ'.le)
      (fun x ↦ div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hφb x))) hZφ.le)
      (fun x ↦ div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hφ'b x))) hZφ'.le)
      (by rw [integral_div, ← hZφd, div_self hZφ.ne'])
      (by rw [integral_div, ← hZφ'd, div_self hZφ'.ne'])
      (R := R) (fun x ↦ Real.exp_le_exp.mpr (abs_le.mp (hR x)).1)
      (fun x ↦ Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hR x)))
    have ea : ∫ y, Real.exp (φ y) / Zφ * Real.exp (H y) ∂μ = Z1 / Zφ := by
      have hfun : (fun y ↦ Real.exp (φ y) / Zφ * Real.exp (H y)) =
          fun y ↦ Real.exp (φ y + H y) / Zφ := by
        funext y
        rw [Real.exp_add, div_mul_eq_mul_div]
      rw [hfun, integral_div, ← hZ1d]
    have ea' : ∫ y, Real.exp (φ' y) / Zφ' * Real.exp (H y) ∂μ = Z2 / Zφ' := by
      have hfun : (fun y ↦ Real.exp (φ' y) / Zφ' * Real.exp (H y)) =
          fun y ↦ Real.exp (φ' y + H y) / Zφ' := by
        funext y
        rw [Real.exp_add, div_mul_eq_mul_div]
      rw [hfun, integral_div, ← hZ2d]
    have hfun : (fun x ↦ |Real.exp (φ x) / Zφ * Real.exp (H x) /
          (∫ y, Real.exp (φ y) / Zφ * Real.exp (H y) ∂μ) -
        Real.exp (φ' x) / Zφ' * Real.exp (H x) /
          (∫ y, Real.exp (φ' y) / Zφ' * Real.exp (H y) ∂μ)|) =
        fun x ↦ |Real.exp (φ x + H x) / Z1 - Real.exp (φ' x + H x) / Z2| := by
      funext x
      rw [ea, ea', Real.exp_add, Real.exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_div_div_cancel_right₀ hZφ.ne', div_div_div_cancel_right₀ hZφ'.ne']
    rw [hfun] at h
    exact h
  -- step 2: the tilt `H` becomes `H'`
  have step2 : ∫ x, |Real.exp (φ' x + H x) / Z2 - Real.exp (φ' x + H' x) / Z3| ∂μ ≤ d := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hc : 0 < Z2 / Z3 := div_pos hZ2 hZ3
    have hZ2i := mul_inv_cancel₀ hZ2.ne'
    refine Aperanton.OneLinkDobrushinColdWindow4D.integral_abs_sub_le_of_ratio μ
      (i2.div_const Z2) (i3.div_const Z3)
      (by rw [integral_div, ← hZ2d, div_self hZ2.ne'])
      (by rw [integral_div, ← hZ3d, div_self hZ3.ne']) hc (by linarith : 0 < d + ε) ?_ ?_
    · intro x
      have h1 : Real.exp (-(d + ε)) * Real.exp (φ' x + H x) ≤ Real.exp (φ' x + H' x) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith [(abs_le.mp (hd x)).1]
      have e : Z2 / Z3 * Real.exp (-(d + ε)) * (Real.exp (φ' x + H x) / Z2) =
          Real.exp (-(d + ε)) * Real.exp (φ' x + H x) / Z3 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        linear_combination (Z3⁻¹ * Real.exp (-(d + ε)) * Real.exp (φ' x + H x)) * hZ2i
      rw [e]
      exact div_le_div_of_nonneg_right h1 hZ3.le
    · intro x
      have h1 : Real.exp (φ' x + H' x) ≤ Real.exp (d + ε) * Real.exp (φ' x + H x) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith [(abs_le.mp (hd x)).2]
      have e : Z2 / Z3 * Real.exp (d + ε) * (Real.exp (φ' x + H x) / Z2) =
          Real.exp (d + ε) * Real.exp (φ' x + H x) / Z3 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        linear_combination (Z3⁻¹ * Real.exp (d + ε) * Real.exp (φ' x + H x)) * hZ2i
      rw [e]
      exact div_le_div_of_nonneg_right h1 hZ3.le
  -- the triangle inequality
  have j1 : Integrable (fun x ↦ Real.exp (φ x + H x) / Z1) μ := i1.div_const Z1
  have j2 : Integrable (fun x ↦ Real.exp (φ' x + H x) / Z2) μ := i2.div_const Z2
  have j3 : Integrable (fun x ↦ Real.exp (φ' x + H' x) / Z3) μ := i3.div_const Z3
  have k12 : Integrable (fun x ↦ |Real.exp (φ x + H x) / Z1 - Real.exp (φ' x + H x) / Z2|) μ :=
    (j1.sub j2).abs
  have k23 : Integrable
      (fun x ↦ |Real.exp (φ' x + H x) / Z2 - Real.exp (φ' x + H' x) / Z3|) μ := (j2.sub j3).abs
  have k13 : Integrable
      (fun x ↦ |Real.exp (φ x + H x) / Z1 - Real.exp (φ' x + H' x) / Z3|) μ := (j1.sub j3).abs
  have htri : ∫ x, |Real.exp (φ x + H x) / Z1 - Real.exp (φ' x + H' x) / Z3| ∂μ ≤
      ∫ x, (|Real.exp (φ x + H x) / Z1 - Real.exp (φ' x + H x) / Z2| +
        |Real.exp (φ' x + H x) / Z2 - Real.exp (φ' x + H' x) / Z3|) ∂μ :=
    integral_mono k13 (k12.add k23) (fun x ↦ abs_sub_le _ _ _)
  rw [integral_add k12 k23] at htri
  linarith

end Switch

section SwitchSU2

open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SwapDefectEnlargement
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)

lemma one_le_rhoW {ω : ℝ} (hω : 0 ≤ ω) : 1 ≤ rhoW ω := by
  unfold rhoW
  have := Real.one_le_exp hω
  linarith

lemma rhoW_mono {ω ω' : ℝ} (h : ω ≤ ω') : rhoW ω ≤ rhoW ω' := by
  unfold rhoW
  have := Real.exp_le_exp.mpr h
  linarith

/-- **THE SWITCHING ESTIMATE ON SU(2).** For matrices `K`, `K'` of the shape and measurable
`H`, `H'` with `|H| ≤ R` and `|H' - H| ≤ d`: the laws `∝ exp (pr K + H)` and `∝ exp (pr K' + H')`
differ in `L¹` by at most `(3 e^{2R} - 1)/2 · (8 / (3π)) √(qn (K' - K)) + d`. -/
theorem su2_switch {K K' : Matrix (Fin 2) (Fin 2) ℂ} (hK : QShape K) (hK' : QShape K')
    {H H' : SU2Group → ℝ} (hH : Measurable H) (hH' : Measurable H') {R d : ℝ}
    (hR : ∀ g, |H g| ≤ R) (hd : ∀ g, |H' g - H g| ≤ d) :
    ∫ g, |Real.exp (pr K g + H g) / (∫ g', Real.exp (pr K g' + H g') ∂(probHaar SU2Group)) -
        Real.exp (pr K' g + H' g) /
          (∫ g', Real.exp (pr K' g' + H' g') ∂(probHaar SU2Group))| ∂(probHaar SU2Group) ≤
      rhoW (2 * R) * (8 / (3 * Real.pi) * Real.sqrt (qn (K' - K))) + d := by
  obtain ⟨CK, hCK⟩ := exists_abs_pr_le K
  obtain ⟨CK', hCK'⟩ := exists_abs_pr_le K'
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 1)
  have h := switch_l1_le (μ := probHaar SU2Group) (continuous_pr K).measurable
    (continuous_pr K').measurable hH hH' hCK hCK' hR hd
  have hsharp := su2_l1_sharp hK (qShape_sub hK' hK) (t := 1) zero_le_one
  have e1 : ∀ g : SU2Group, pr K g + pr (K' - K) g = pr K' g := fun g ↦ by
    rw [pr_sub]
    ring
  simp only [one_mul, e1] at hsharp
  have hρ : 0 ≤ rhoW (2 * R) := le_trans zero_le_one (one_le_rhoW (by linarith))
  have h2 := mul_le_mul_of_nonneg_left hsharp hρ
  linarith

end SwitchSU2

/-! ## The constants of the decimated row, and the numerical statement -/

section Numerics

/-- The entry of the decimated row for two kept links of one plaquette. -/
def cDir (t : ℝ) : ℝ :=
  rhoW (12 * etaD t) * (8 / (3 * Real.pi) * (t * mbar (10 * t))) + etaD t

/-- The entry of the decimated row for two kept links in two plaquettes of one cover link. -/
def cMed (t : ℝ) : ℝ :=
  rhoW (12 * etaD t) * (4 / (3 * Real.pi) * t ^ 2) + etaD t

/-- The bound of the row sums of the decimated row: twelve entries of the first kind and ninety of
the second. -/
def alphaD (t : ℝ) : ℝ := 12 * cDir t + 90 * cMed t

lemma etaD_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ etaD t := by
  unfold etaD
  have h1 := mbar_nonneg (by linarith : (0 : ℝ) ≤ 12 * t)
  exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht 3)) h1)

lemma etaD_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') : etaD t ≤ etaD t' := by
  have ht' : 0 ≤ t' := le_trans ht htt
  have hm10 := mbar_mono (by linarith : (0 : ℝ) ≤ 10 * t) (by linarith : 10 * t ≤ 10 * t')
  have hm12 := mbar_mono (by linarith : (0 : ℝ) ≤ 12 * t) (by linarith : 12 * t ≤ 12 * t')
  have h10 := mbar_nonneg (by linarith : (0 : ℝ) ≤ 10 * t)
  have h12 := mbar_nonneg (by linarith : (0 : ℝ) ≤ 12 * t)
  have a1 : t ^ 2 ≤ t' ^ 2 := pow_le_pow_left₀ ht htt 2
  have a2 : mbar (10 * t) ^ 2 ≤ mbar (10 * t') ^ 2 := pow_le_pow_left₀ h10 hm10 2
  have a3 : t ^ 3 ≤ t' ^ 3 := pow_le_pow_left₀ ht htt 3
  have b1 : t ^ 2 * mbar (10 * t) ^ 2 ≤ t' ^ 2 * mbar (10 * t') ^ 2 :=
    mul_le_mul a1 a2 (sq_nonneg _) (sq_nonneg _)
  have b2 : t ^ 3 * mbar (12 * t) ≤ t' ^ 3 * mbar (12 * t') :=
    mul_le_mul a3 hm12 h12 (pow_nonneg ht' 3)
  unfold etaD
  linarith

lemma rhoW_etaD_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    rhoW (12 * etaD t) ≤ rhoW (12 * etaD t') :=
  rhoW_mono (by have := etaD_mono ht htt; linarith)

lemma rhoW_etaD_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rhoW (12 * etaD t) :=
  le_trans zero_le_one (one_le_rhoW (by have := etaD_nonneg ht; linarith))

lemma cDir_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') : cDir t ≤ cDir t' := by
  have ht' : 0 ≤ t' := le_trans ht htt
  have he := etaD_mono ht htt
  have hρ := rhoW_etaD_mono ht htt
  have hρ0 := rhoW_etaD_nonneg ht
  have hm := mbar_mono (by linarith : (0 : ℝ) ≤ 10 * t) (by linarith : 10 * t ≤ 10 * t')
  have hm0 := mbar_nonneg (by linarith : (0 : ℝ) ≤ 10 * t)
  have h1 : t * mbar (10 * t) ≤ t' * mbar (10 * t') := mul_le_mul htt hm hm0 ht'
  have hπ : (0 : ℝ) ≤ 8 / (3 * Real.pi) := by positivity
  have h2 : 8 / (3 * Real.pi) * (t * mbar (10 * t)) ≤
      8 / (3 * Real.pi) * (t' * mbar (10 * t')) := mul_le_mul_of_nonneg_left h1 hπ
  have h3 : rhoW (12 * etaD t) * (8 / (3 * Real.pi) * (t * mbar (10 * t))) ≤
      rhoW (12 * etaD t') * (8 / (3 * Real.pi) * (t' * mbar (10 * t'))) :=
    mul_le_mul hρ h2 (mul_nonneg hπ (mul_nonneg ht hm0)) (le_trans hρ0 hρ)
  unfold cDir
  linarith

lemma cMed_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') : cMed t ≤ cMed t' := by
  have he := etaD_mono ht htt
  have hρ := rhoW_etaD_mono ht htt
  have hρ0 := rhoW_etaD_nonneg ht
  have h1 : t ^ 2 ≤ t' ^ 2 := pow_le_pow_left₀ ht htt 2
  have hπ : (0 : ℝ) ≤ 4 / (3 * Real.pi) := by positivity
  have h2 : 4 / (3 * Real.pi) * t ^ 2 ≤ 4 / (3 * Real.pi) * t' ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hπ
  have h3 : rhoW (12 * etaD t) * (4 / (3 * Real.pi) * t ^ 2) ≤
      rhoW (12 * etaD t') * (4 / (3 * Real.pi) * t' ^ 2) :=
    mul_le_mul hρ h2 (mul_nonneg hπ (sq_nonneg t)) (le_trans hρ0 hρ)
  unfold cMed
  linarith

lemma cDir_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cDir t := by
  unfold cDir
  have hπ : (0 : ℝ) ≤ 8 / (3 * Real.pi) := by positivity
  exact add_nonneg (mul_nonneg (rhoW_etaD_nonneg ht) (mul_nonneg hπ
    (mul_nonneg ht (mbar_nonneg (by linarith))))) (etaD_nonneg ht)

lemma cMed_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cMed t := by
  unfold cMed
  have hπ : (0 : ℝ) ≤ 4 / (3 * Real.pi) := by positivity
  exact add_nonneg (mul_nonneg (rhoW_etaD_nonneg ht) (mul_nonneg hπ (sq_nonneg t)))
    (etaD_nonneg ht)

lemma alphaD_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') : alphaD t ≤ alphaD t' := by
  have h1 := cDir_mono ht htt
  have h2 := cMed_mono ht htt
  unfold alphaD
  linarith

/-- **NUM, THE NUMERICAL STATEMENT.** At the coupling `241/2000` (which is `0.241` where the
plaquette term is normalised to `[-1, 1]`) the bound of the row sums of the decimated row is at
most `0.9973`. -/
theorem alphaD_le : alphaD (241 / 2000) ≤ 9973 / 10000 := by
  have hm10 : mbar (10 * (241 / 2000)) ≤ 28495 / 100000 := by
    unfold mbar
    have hs : (22289 / 10000 : ℝ) ≤ Real.sqrt (4 + 2 / 3 * (10 * (241 / 2000)) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hm12 : mbar (12 * (241 / 2000)) ≤ 33455 / 100000 := by
    unfold mbar
    have hs : (23224 / 10000 : ℝ) ≤ Real.sqrt (4 + 2 / 3 * (12 * (241 / 2000)) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hm10' := mbar_nonneg (by norm_num : (0 : ℝ) ≤ 10 * (241 / 2000))
  have hm12' := mbar_nonneg (by norm_num : (0 : ℝ) ≤ 12 * (241 / 2000))
  have he0 := etaD_nonneg (by norm_num : (0 : ℝ) ≤ 241 / 2000)
  have he : etaD (241 / 2000) ≤ 784 / 1000000 := by
    have h1 : mbar (10 * (241 / 2000)) ^ 2 ≤ (28495 / 100000) ^ 2 :=
      pow_le_pow_left₀ hm10' hm10 2
    unfold etaD
    linarith
  have hρ : rhoW (12 * etaD (241 / 2000)) ≤ 101425 / 100000 := by
    unfold rhoW
    have hx0 : 0 ≤ 12 * etaD (241 / 2000) := by linarith
    have hx1 : 12 * etaD (241 / 2000) ≤ 9408 / 1000000 := by linarith
    have hexp := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
    have h2 : 1 / (1 - 12 * etaD (241 / 2000)) ≤ 1 / (1 - 9408 / 1000000) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 : (1 : ℝ) / (1 - 9408 / 1000000) ≤ 100950 / 100000 := by norm_num
    linarith
  have hpi := Real.pi_gt_d4
  have hπ8 : 8 / (3 * Real.pi) ≤ 8 / 3 * (31832 / 100000) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hπ4 : 4 / (3 * Real.pi) ≤ 4 / 3 * (31832 / 100000) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hπ80 : (0 : ℝ) ≤ 8 / (3 * Real.pi) := by positivity
  have hπ40 : (0 : ℝ) ≤ 4 / (3 * Real.pi) := by positivity
  -- the two products
  have hA1 : 8 / (3 * Real.pi) * (241 / 2000 * mbar (10 * (241 / 2000))) ≤
      8 / 3 * (31832 / 100000) * (241 / 2000 * (28495 / 100000)) :=
    mul_le_mul hπ8 (mul_le_mul_of_nonneg_left hm10 (by norm_num))
      (mul_nonneg (by norm_num) hm10') (by norm_num)
  have hA : rhoW (12 * etaD (241 / 2000)) *
      (8 / (3 * Real.pi) * (241 / 2000 * mbar (10 * (241 / 2000)))) ≤
      101425 / 100000 * (8 / 3 * (31832 / 100000) * (241 / 2000 * (28495 / 100000))) :=
    mul_le_mul hρ hA1 (mul_nonneg hπ80 (mul_nonneg (by norm_num) hm10')) (by norm_num)
  have hB1 : 4 / (3 * Real.pi) * (241 / 2000 : ℝ) ^ 2 ≤
      4 / 3 * (31832 / 100000) * (241 / 2000) ^ 2 :=
    mul_le_mul_of_nonneg_right hπ4 (by norm_num)
  have hB : rhoW (12 * etaD (241 / 2000)) * (4 / (3 * Real.pi) * (241 / 2000 : ℝ) ^ 2) ≤
      101425 / 100000 * (4 / 3 * (31832 / 100000) * (241 / 2000) ^ 2) :=
    mul_le_mul hρ hB1 (mul_nonneg hπ40 (by norm_num)) (by norm_num)
  unfold alphaD cDir cMed
  have hnum : 12 * (101425 / 100000 * (8 / 3 * (31832 / 100000) *
        (241 / 2000 * (28495 / 100000))) + 784 / 1000000) +
      90 * (101425 / 100000 * (4 / 3 * (31832 / 100000) * (241 / 2000) ^ 2) +
        784 / 1000000) ≤ (9973 / 10000 : ℝ) := by norm_num
  linarith

end Numerics

#print axioms variance_le
#print axioms tilt_l1_le_of_mad
#print axioms tilt_l1_le_of_variance
#print axioms single_crossing
#print axioms second_moment_comparison
#print axioms mad_of_axis
#print axioms axis_bound
#print axioms chord_rotation
#print axioms mad_core
#print axioms su2_variance_le
#print axioms pair_law
#print axioms su2_mad_le
#print axioms su2_l1_sharp
#print axioms su2_l1_le
#print axioms su2_wilson_interdep_sharp
#print axioms su2_wilson_interdep_one
#print axioms su2_cold_window_lt_pi_div_48
#print axioms su2_cold_window_lt_18
#print axioms turan_lower
#print axioms turan_upper
#print axioms aniso_nonpos
#print axioms aniso_ge
#print axioms vm_le_mbar
#print axioms mbar_mono
#print axioms vm_sub_le
#print axioms var_gap
#print axioms third_cumulant_bound
#print axioms taylor_two_abs
#print axioms tilt_log_taylor
#print axioms normalised_bounds
#print axioms sqrt_qn_add_le
#print axioms class_moments_exact
#print axioms su2_cumulants
#print axioms su2_logZ_expansion
#print axioms meanMat_sub_le
#print axioms tilt_l1_le
#print axioms switch_l1_le
#print axioms su2_switch
#print axioms alphaD_mono
#print axioms alphaD_le

end

end Aperanton.Su2OneLinkSharpRow4D
