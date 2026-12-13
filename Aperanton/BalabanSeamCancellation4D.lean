/-
  Aperanton/BalabanSeamCancellation4D.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track I.2:
    Non-Winding Fluctuation Determinant and Bulk Polymer Cancellation in `swapDefect4D`:
    1. `two_mul_sub_double_cancels_linear_and_doubling_terms`: an identity of real numbers.  For a
       function `logZ` DEFINED in the statement as a term linear in the time, plus terms whose
       multiplicities double with the time, plus a remainder `W`:
       `2 logZ(L') - logZ(2L') = 2 W(L') - W(2L')`.  That the logarithm of a partition function of
       the lattice theory has that form is not proved in the library (corrected 2026-11-20; this
       line said that all bulk and polymer terms cancel in `2 ln Z(L') - ln Z(2L')`);
    2. `axial_tree_13_winding_walk_bound`: with Bałaban's 13-ary axial-tree fluctuation rate
       `cosh κ_{13} = 113 / 56 > 2` (`exp(κ_{13}) > 15 / 4`), temporal-winding random walks satisfy
       `4 * exp(-2 * κ_{13} * L') < 1 / 10000` (`< 9.8 × 10^{-5}`) for all `L' ≥ 4`.

    3. `chainDefect_bounds`, `chainDefect_unbounded_in_volume`,
       `chainDefect_aspect_locked_tendsto_zero` (lane `katorthoma`, 2026-11-18): the winding
       remainder keeps the spatial volume.  On `V` decoupled two-level chains the defect is
       between `V q^{L'} / 2` and `2 V q^{L'}`: unbounded in `V` at a fixed time, tending to zero
       with the sides locked.  Item 2 bounds ONE walk; it is not a bound of the remainder.
    4. `exactAxis0Defect_eq_axisLog`, `exactAxis0Defect_antitone` (the same lane): ΠΑΝΠΛΕΥΡΟΝ's
       law (`SwapDefectEverySide.dfc_anti`, 2026-11-15: the defect does not increase in its own
       side) read on `exactAxis0Defect`, at every slice, every continuous unitary representation
       and every `β ≥ 0`.  Not a new law: a restatement, by that module's exchange law.  It does
       not reach the field `hone_step_defect` of `UVDriftConeOnBetaStar`.
    5. `B_sharp_le_sq`, `exactAxis0Defect_dyadic_decay`, `exactAxis0Defect_decay_from` (the same
       lane): one reading `D ≤ 2/5` of the exact defect at a time `L` bounds it at every time
       from `2^k L` on by `(32/27) ((27/32) D)^{2^k}` (the kernel's doubling bound, iterated).
    6. `exactAxis0Defect_long_rpow`, `exactAxis0Defect_tendsto_zero`, `cold_box_time_decay`,
       `cold_box_spectral_gap`, `cold_box_top_simple`, `log_hundred_sevenths_gt` (the same lane):
       THE LONG LAW AT THE EXACT POWER, `D(m) ≤ 2 (exp(D(n)) - 1)^{m/n}` for `0 < n ≤ m`, at
       every slice and every `β ≥ 0`, with no smallness asked.  Where the box of side `N` is cold
       the exact defect over the slice `(4N)³` is at most `2 (7/100)^{L'/N}` at every time
       `L' ≥ N` (the rate `log(100/7)/N > 2.65/N`), and for every large truncation the largest
       eigenvalue `λ₀` of the Gram slice is simple and every other one has `100 λ^N ≤ 7 λ₀^N`.
    7. `timeFreeEnergy`, `timeExcitation`, `tendsto_axisLog_div`, `timeExcitation_bounds`,
       `cold_box_timeExcitation_le` (the same lane): `log Z(n | M) / n` tends to its infimum `f`,
       and `D(a)/2 ≤ log Z(a | M) - a f ≤ D(a)` at every time `a ≥ 1`; over the slice of a cold
       box `0 ≤ log Z(L') - L' f ≤ 2 (7/100)^{L'/N}`.
    8. `strong_coupling_time_gap`, `strong_coupling_spectral_gap` (the same lane): items 6 and 7
       with no hypothesis of coldness, at `0 ≤ β`, `15360 d β ≤ 1` and `N ≥ 64` (the cold box is
       ΠΑΝΠΛΕΥΡΟΝ's `cold_every_side_strong_coupling`).  A bounded band of couplings, and a rate
       that falls like `1/N`.
    9. `torusKernel_eq_double_add_odd`, `oddImageTail_le`, `oddImageTail_zero` (the same lane):
       the kernel `e^{-m|y|}` of the circle `L` is that of the circle `2L` plus the odd images,
       which are at most `2 e^{-m(L - |x|)} / (1 - e^{-2mL})`, with equality at `x = 0`.
   10. `gramEig_pow_le_of_normTrace`, `gramTop_unique_of_normTrace`, `coldCube_time_decay`,
       `coldCube_timeExcitation_le`, `coldCube_excited_trace_eventually`, `coldCube_spectral_gap`,
       `strong_coupling_uniform_gap` (the same lane): ONE COLD BOX, A RATE THAT DOES NOT DEPEND ON
       THE SLICE.  The doubling chain of the swap defect (`Psychrotes.dyadic_decay`, read on the
       cube by `ColdCubeVarianceRate4D`, CR1 to CR3) joined to the long law of item 6: where the
       box of side `N₀` is cold, over every slice `(2M)³`, `M = 2^k N₀`, the exact defect and the
       excitation part of `log Z` are at most `2 (17/20)^{L'/N₀}` at every time `L' ≥ M`, and
       for every large truncation the largest eigenvalue `λ₀` of the Gram slice is simple and
       every other one has `20 λ^{N₀} ≤ 17 λ₀^{N₀}`.  With no hypothesis of coldness at
       `15360 d β ≤ 1`, `N₀ = 64`.  The slices are the doubled cubes of one cold side, the times
       are at least `M`, and the truncation from which the gap holds may depend on the slice.
    One coupling in items 4 to 10: no statement here compares two couplings.  Items 4 to 8 are
    at one slice; item 10 is uniform along the doubled cubes of one cold side and in nothing
    else.  The four-dimensional continuum gap is not proved.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.PerturbativeUVDriftCone4D
import Aperanton.SwapDefectTraceRung4D
import Aperanton.ColdCubeVarianceRate4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.BalabanSeamCancellation4D

open Finset Aperanton.PerturbativeUVDriftCone4D

/-- **An identity of real numbers.**  With
    `logZ T := f_bulk * (N^3 * T) + ∑_{γ ∈ nonWind} (mult T γ) * K γ + W T` and
    `mult (2 * L') γ = 2 * mult L' γ` on `nonWind`:
    `2 * logZ L' - logZ (2 * L') = 2 * W L' - W (2 * L')`.
    WHAT IT IS NOT.  `logZ` is DEFINED in the statement by that formula from free data.  That the
    logarithm of a partition function of the lattice theory has this form (an expansion with
    multiplicities that double) is not proved in the library, and `swapDefect4D` is not an object
    of the statement.  Named `non_winding_bulk_and_polymer_cancel_in_swapDefect` until
    2026-11-20. -/
theorem two_mul_sub_double_cancels_linear_and_doubling_terms
    {ι : Type*} (nonWind : Finset ι)
    (N L' : ℕ) (f_bulk : ℝ)
    (mult : ℕ → ι → ℕ) (K : ι → ℝ) (W : ℕ → ℝ)
    (h_mult_dbl : ∀ γ ∈ nonWind, mult (2 * L') γ = 2 * mult L' γ) :
    let logZ := fun T : ℕ ↦
      f_bulk * ((N ^ 3 * T : ℕ) : ℝ) +
        (∑ γ ∈ nonWind, (mult T γ : ℝ) * K γ) + W T
    2 * logZ L' - logZ (2 * L') = 2 * W L' - W (2 * L') := by
  intro logZ
  dsimp [logZ]
  have hsum_dbl :
      (∑ γ ∈ nonWind, (mult (2 * L') γ : ℝ) * K γ) =
        2 * ∑ γ ∈ nonWind, (mult L' γ : ℝ) * K γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [h_mult_dbl γ hγ]
    push_cast
    ring
  rw [hsum_dbl]
  push_cast
  ring

/-- **13-Ary Axial-Tree Winding-Walk Super-Exponential Suppression
    (`axial_tree_13_winding_walk_bound`):**
    1. `((15 / 4) + (4 / 15)) / 2 = 241 / 120 < 113 / 56 = fibreCosh13`, certifying that any `κ_{13}`
       with `cosh κ_{13} ≥ 113 / 56` (`κ_{13} > 0`) satisfies `exp(κ_{13}) > 15 / 4`
       (`exp(-κ_{13}) < 4 / 15`);
    2. Consequently, for every coarse temporal extent `L' ≥ 4`, the winding-walk determinant
       remainder satisfies `4 * exp(-2 * κ_{13} * L') < 4 * (4 / 15)^8 < 11 / 100000` (`< 1.1 × 10^{-4}`)! -/
theorem axial_tree_13_winding_walk_bound
    {κ13 : ℝ} (hκ_pos : 0 < κ13)
    (hcosh : (fibreCosh13 : ℝ) ≤ (Real.exp κ13 + Real.exp (-κ13)) / 2)
    {L' : ℕ} (hL' : 4 ≤ L') :
    (15 / 4 : ℝ) < Real.exp κ13 ∧
    Real.exp (-κ13) < (4 / 15 : ℝ) ∧
    4 * Real.exp (-2 * κ13 * (L' : ℝ)) < (11 : ℝ) / 100000 := by
  unfold fibreCosh13 at hcosh
  push_cast at hcosh
  set x : ℝ := Real.exp κ13
  have hx_gt1 : 1 < x := Real.one_lt_exp_iff.mpr hκ_pos
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hinv : Real.exp (-κ13) = x⁻¹ := Real.exp_neg κ13
  rw [hinv] at hcosh
  have hquad : 0 ≤ 28 * x ^ 2 - 113 * x + 28 := by
    have hmul : (113 / 56 : ℝ) * (2 * x) ≤ ((x + x⁻¹) / 2) * (2 * x) :=
      mul_le_mul_of_nonneg_right hcosh (by positivity)
    have hsimp : ((x + x⁻¹) / 2) * (2 * x) = x ^ 2 + 1 := by field_simp [hx_pos.ne']
    rw [hsimp] at hmul
    linarith
  have hx_gt : (15 / 4 : ℝ) < x := by
    by_contra! hle
    -- On `[1, 15/4]`, `28 x^2 - 113 x + 28 = (x - 1)(28 x - 85) - ... < 0`!
    have hneg : 28 * x ^ 2 - 113 * x + 28 < 0 := by nlinarith
    linarith
  have hinv_lt : Real.exp (-κ13) < 4 / 15 := by
    rw [hinv]
    have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 15 / 4) hx_gt
    simpa using h1
  refine ⟨hx_gt, hinv_lt, ?_⟩
  have hexp_eq : Real.exp (-2 * κ13 * (L' : ℝ)) = (Real.exp (-κ13)) ^ (2 * L') := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp_eq]
  have h2L_ge : 8 ≤ 2 * L' := by omega
  have hpow_le : (Real.exp (-κ13)) ^ (2 * L') ≤ (4 / 15 : ℝ) ^ 8 := by
    calc (Real.exp (-κ13)) ^ (2 * L')
        ≤ (4 / 15 : ℝ) ^ (2 * L') := pow_le_pow_left₀ (Real.exp_pos _).le hinv_lt.le _
      _ ≤ (4 / 15 : ℝ) ^ 8 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2L_ge
  have hnum : 4 * (4 / 15 : ℝ) ^ 8 < (11 : ℝ) / 100000 := by norm_num
  linarith

/-! ### The spatial volume in the winding remainder

`two_mul_sub_double_cancels_linear_and_doubling_terms` leaves `2 * W L' - W (2 * L')`.  Pinning a
polymer at a site bounds that remainder per site; the sum over the sites of the spatial torus
keeps the spatial volume.  The model below has the remainder exactly: `V` chains with no coupling
between them, each with the two levels `1` and `q`, so `log Z(T) = V log(1 + q^T)`.  Its defect
is between `V q^{L'} / 2` and `2 V q^{L'}` (`chainDefect_bounds`).  At a fixed temporal side it is
unbounded in the volume (`chainDefect_unbounded_in_volume`); per unit of volume it does not depend
on the volume (`chainDefect_eq_volume_mul`); with the sides locked, `V = (c L')³`, it tends to zero
(`chainDefect_aspect_locked_tendsto_zero`).  The kernel's `swapDefect4D` is of the locked kind by
its definition: `boxHalf4D L = (L, 2L, 2L, 2L)` and `boxFull4D L = (2L, 2L, 2L, 2L)`.  So a bound
of the winding remainder of `swapDefect4D` owes the factor `(2L)³`, and `4 * exp(-2 κ L')` of
`axial_tree_13_winding_walk_bound` is a bound of one walk, not of the remainder. -/

/-- The defect `2 log Z(L') − log Z(2L')` of `V` decoupled two-level chains,
    `log Z(T) = V log(1 + q^T)`. -/
noncomputable def chainDefect (q : ℝ) (V L' : ℕ) : ℝ :=
  2 * ((V : ℝ) * Real.log (1 + q ^ L')) - (V : ℝ) * Real.log (1 + q ^ (2 * L'))

/-- The defect of `V` chains is `V` times the defect of one. -/
theorem chainDefect_eq_volume_mul (q : ℝ) (V L' : ℕ) :
    chainDefect q V L' = (V : ℝ) * chainDefect q 1 L' := by
  unfold chainDefect
  push_cast
  ring

/-- The closed form: `V log(1 + 2x/(1 + x²))` at `x = q^{L'}`. -/
theorem chainDefect_eq {q : ℝ} (hq0 : 0 < q) (V L' : ℕ) :
    chainDefect q V L' = (V : ℝ) * Real.log (1 + 2 * q ^ L' / (1 + (q ^ L') ^ 2)) := by
  unfold chainDefect
  have hx : 0 < q ^ L' := pow_pos hq0 L'
  have h1 : (0 : ℝ) < 1 + q ^ L' := by linarith
  have h2 : (0 : ℝ) < 1 + (q ^ L') ^ 2 := by positivity
  have hpow : q ^ (2 * L') = (q ^ L') ^ 2 := by ring
  have hfrac : 1 + 2 * q ^ L' / (1 + (q ^ L') ^ 2) =
      (1 + q ^ L') * (1 + q ^ L') / (1 + (q ^ L') ^ 2) := by
    field_simp
    ring
  rw [hpow, hfrac, Real.log_div (mul_pos h1 h1).ne' h2.ne', Real.log_mul h1.ne' h1.ne']
  ring

/-- **The defect of the decoupled chains is the volume times `q^{L'}`, up to the factors `1/2`
    and `2` (`chainDefect_bounds`).** -/
theorem chainDefect_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (V L' : ℕ) :
    (V : ℝ) * (q ^ L' / 2) ≤ chainDefect q V L' ∧
    chainDefect q V L' ≤ (V : ℝ) * (2 * q ^ L') := by
  rw [chainDefect_eq hq0]
  have hx0 : 0 < q ^ L' := pow_pos hq0 L'
  have hx1 : q ^ L' ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hx2 : (q ^ L') ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
  have hden : (0 : ℝ) < 1 + (q ^ L') ^ 2 := by positivity
  have hy_lo : q ^ L' ≤ 2 * q ^ L' / (1 + (q ^ L') ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx2)]
  have hy_hi : 2 * q ^ L' / (1 + (q ^ L') ^ 2) ≤ 2 * q ^ L' := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hx0.le (sq_nonneg (q ^ L'))]
  have hy1 : 2 * q ^ L' / (1 + (q ^ L') ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith [sq_nonneg (q ^ L' - 1)]
  have hy0 : 0 < 2 * q ^ L' / (1 + (q ^ L') ^ 2) := lt_of_lt_of_le hx0 hy_lo
  have h1y : (0 : ℝ) < 1 + 2 * q ^ L' / (1 + (q ^ L') ^ 2) := by linarith
  have hlog_hi : Real.log (1 + 2 * q ^ L' / (1 + (q ^ L') ^ 2)) ≤
      2 * q ^ L' / (1 + (q ^ L') ^ 2) := by
    have h := Real.log_le_sub_one_of_pos h1y
    linarith
  have hinv : (1 + 2 * q ^ L' / (1 + (q ^ L') ^ 2))⁻¹ ≤
      1 - 2 * q ^ L' / (1 + (q ^ L') ^ 2) / 2 := by
    rw [← one_div, div_le_iff₀ h1y]
    nlinarith [mul_nonneg hy0.le (sub_nonneg.mpr hy1)]
  have hlog_lo : 2 * q ^ L' / (1 + (q ^ L') ^ 2) / 2 ≤
      Real.log (1 + 2 * q ^ L' / (1 + (q ^ L') ^ 2)) := by
    have h := Real.one_sub_inv_le_log_of_pos h1y
    linarith
  have hV : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hV, mul_le_mul_of_nonneg_left (by linarith) hV⟩

/-- **At a fixed temporal side the defect of the decoupled chains is unbounded in the volume
    (`chainDefect_unbounded_in_volume`).** -/
theorem chainDefect_unbounded_in_volume {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (L' : ℕ) (B : ℝ) :
    ∃ V : ℕ, B < chainDefect q V L' := by
  have hx : 0 < q ^ L' / 2 := div_pos (pow_pos hq0 L') two_pos
  obtain ⟨V, hV⟩ := exists_nat_gt (B / (q ^ L' / 2))
  refine ⟨V, lt_of_lt_of_le ?_ (chainDefect_bounds hq0 hq1 V L').1⟩
  rwa [div_lt_iff₀ hx] at hV

/-- **With the sides locked, `V = (c L')³`, the defect of the decoupled chains tends to zero
    (`chainDefect_aspect_locked_tendsto_zero`).** -/
theorem chainDefect_aspect_locked_tendsto_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℕ) :
    Filter.Tendsto (fun L' : ℕ ↦ chainDefect q ((c * L') ^ 3) L') Filter.atTop (nhds 0) := by
  have habs : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have h3 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 habs
  have hup : Filter.Tendsto (fun L' : ℕ ↦ (2 * (c : ℝ) ^ 3) * ((L' : ℝ) ^ 3 * q ^ L'))
      Filter.atTop (nhds 0) := by
    simpa using h3.const_mul (2 * (c : ℝ) ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun L' ↦ ?_) (fun L' ↦ ?_)
  · have h := (chainDefect_bounds hq0 hq1 ((c * L') ^ 3) L').1
    have h0 : (0 : ℝ) ≤ (((c * L') ^ 3 : ℕ) : ℝ) * (q ^ L' / 2) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg hq0.le L') zero_le_two)
    exact le_trans h0 h
  · have h := (chainDefect_bounds hq0 hq1 ((c * L') ^ 3) L').2
    refine le_trans h (le_of_eq ?_)
    push_cast
    ring

/-! ### The time side: the defect along the first axis does not increase with the time

This is ΠΑΝΠΛΕΥΡΟΝ's law (`SwapDefectEverySide.dfc_anti`, 2026-11-15: the defect does not
increase when its own side grows), read here on `exactAxis0Defect`, the form in which
`TraceRung` and the doubling bound state the defect.  The proof is that module's exchange law of
one direction (`SwapDefectEverySide.axis_ineqs`), used twice.  A first form of this section
(elaborated on the host 2026-11-18 07:57 EST, not landed) proved the same statement from the
log-convexity of the moments of the Gram matrix of a slice, before this seat had read
ΠΑΝΠΛΕΥΡΟΝ; it is withdrawn for the kernel's law.  The statement gives the conclusion of
`TraceRung.exactAxis0Defect_double_le_self` without its hypothesis `≤ 2/5`, at every later time
and not the double only.  It compares two boxes with the same three other sides at one coupling.
The field `hone_step_defect` of `UVDriftConeOnBetaStar` compares two boxes whose four sides
differ by the factor `13`, at two couplings: this does not reach it. -/

open Aperanton.LatticeGaugeModel4D in
/-- The exact defect in the words of ΠΑΝΠΛΕΥΡΟΝ: `2 F(L) − F(2L)` with `F = axisLog`. -/
theorem exactAxis0Defect_eq_axisLog
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero L := ⟨hL.ne'⟩
    exactAxis0Defect G R β L M =
      2 * SwapDefectEverySide.axisLog G R β M L -
        SwapDefectEverySide.axisLog G R β M (2 * L) := by
  have : NeZero L := ⟨hL.ne'⟩
  unfold exactAxis0Defect SwapDefectEverySide.axisLog
  rw [dite_eq_left hL, dite_eq_left (Nat.mul_pos two_pos hL)]

open Aperanton.LatticeGaugeModel4D in
/-- **Every later time (`exactAxis0Defect_antitone`):** for `0 < L ≤ L'` and the same three
    other sides, every continuous unitary representation and every `β ≥ 0`, the exact defect of
    the Wilson measure along the first axis at the time `L'` is at most the exact defect at the
    time `L`. -/
theorem exactAxis0Defect_antitone
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L L' : ℕ) (hL : 0 < L) (hLL' : L ≤ L') (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero L' := ⟨(lt_of_lt_of_le hL hLL').ne'⟩
    exactAxis0Defect G R β L' M ≤ exactAxis0Defect G R β L M := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hLL'
  have hL' : 0 < L + t := Nat.add_pos_left hL t
  have e' := exactAxis0Defect_eq_axisLog G R β (L + t) hL' M
  have e := exactAxis0Defect_eq_axisLog G R β L hL M
  obtain ⟨-, hexch, -⟩ := SwapDefectEverySide.axis_ineqs G R hβ M
  have h1 := hexch L t L hL
  have h2 := hexch L t (L + t) hL
  have e1 : L + L = 2 * L := by ring
  have e2 : L + t + L = L + (L + t) := by ring
  have e3 : L + t + (L + t) = 2 * (L + t) := by ring
  rw [e1, e2] at h1
  rw [e3] at h2
  rw [e', e]
  linarith

/-! ### One reading under `2/5`: the doubling chain

The kernel's doubling bound `D(2L) ≤ B♯(D(L))` (`exactAxis0Defect_bounds`) and `B♯(x) ≤ (27/32) x²`
on `[0, 2/5]`, iterated; the monotonicity above carries the bound from the times `2^k L` to every
later time and discharges the hypothesis of each doubling.  No statement here compares two
couplings. -/

/-- **The doubling map is under `(27/32) x²` up to `2/5` (`B_sharp_le_sq`).**  The kernel's
    `lemma_M_B_sharp` and the rational envelope at `2/5`, as in `TraceRung.B_sharp_le_self`. -/
theorem B_sharp_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 5) :
    SwapDefectSpine.B_sharp x ≤ 27 / 32 * x ^ 2 := by
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · have h := SwapDefectChain.B_sharp_le_B_rat_ub (le_refl (0 : ℝ)) (by norm_num)
    have hz : SwapDefectChain.B_rat_ub 0 = 0 := by norm_num [SwapDefectChain.B_rat_ub]
    rw [← h0]
    norm_num
    linarith
  · have hM := SwapDefectChain.lemma_M_B_sharp hpos hx SwapDefectChain.two_fifths_lt_log_two
    have hcap : SwapDefectSpine.B_sharp (2 / 5) ≤ 135 / 1000 :=
      le_trans (SwapDefectChain.B_sharp_le_B_rat_ub (by norm_num) le_rfl)
        (by norm_num [SwapDefectChain.B_rat_ub])
    have hx2 : 0 < x ^ 2 := by positivity
    rw [div_le_iff₀ hx2] at hM
    have h2 : SwapDefectSpine.B_sharp (2 / 5) / (2 / 5 : ℝ) ^ 2 ≤ 27 / 32 := by
      rw [div_le_iff₀ (by norm_num)]
      have e : (27 / 32 : ℝ) * (2 / 5) ^ 2 = 135 / 1000 := by norm_num
      rw [e]
      exact hcap
    exact le_trans hM (mul_le_mul_of_nonneg_right h2 hx2.le)

open Aperanton.LatticeGaugeModel4D in
/-- **One reading under `2/5`, and the times `2^k L` (`exactAxis0Defect_dyadic_decay`).**  With
    `D` the exact defect at the time `L` over the slice `M`, `D ≤ 2/5`: the exact defect at the
    time `2^k L` is at most `(32/27) ((27/32) D)^{2^k}`.  The doubling bound of the kernel is
    applied `k` times; the hypothesis `≤ 2/5` of each application is the monotonicity above. -/
theorem exactAxis0Defect_dyadic_decay
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hD : letI : NeZero L := ⟨hL.ne'⟩; exactAxis0Defect G R β L M ≤ 2 / 5) (k : ℕ) :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero (2 ^ k * L) := ⟨(Nat.mul_pos (pow_pos two_pos k) hL).ne'⟩
    exactAxis0Defect G R β (2 ^ k * L) M ≤
      32 / 27 * (27 / 32 * exactAxis0Defect G R β L M) ^ 2 ^ k := by
  have : NeZero L := ⟨hL.ne'⟩
  induction k with
  | zero =>
    have e : 2 ^ 0 * L = L := by simp
    have : NeZero (2 ^ 0 * L) := ⟨by rw [e]; exact hL.ne'⟩
    rw [exactAxis0Defect_congr G R β e rfl]
    have e2 : (32 / 27 : ℝ) * (27 / 32 * exactAxis0Defect G R β L M) ^ 2 ^ 0 =
        exactAxis0Defect G R β L M := by
      rw [pow_zero, pow_one]; ring
    rw [e2]
  | succ k ih =>
    have hpos : 0 < 2 ^ k * L := Nat.mul_pos (pow_pos two_pos k) hL
    have : NeZero (2 ^ k * L) := ⟨hpos.ne'⟩
    have e : 2 ^ (k + 1) * L = 2 * (2 ^ k * L) := by ring
    have : NeZero (2 * (2 ^ k * L)) := ⟨(Nat.mul_pos two_pos hpos).ne'⟩
    have : NeZero (2 ^ (k + 1) * L) := ⟨(Nat.mul_pos (pow_pos two_pos (k + 1)) hL).ne'⟩
    rw [exactAxis0Defect_congr G R β e rfl]
    obtain ⟨h0, hdbl⟩ := exactAxis0Defect_bounds G R hβ (2 ^ k * L) hpos M
    have hle : exactAxis0Defect G R β (2 ^ k * L) M ≤ exactAxis0Defect G R β L M :=
      exactAxis0Defect_antitone G R hβ L (2 ^ k * L) hL
        (Nat.le_mul_of_pos_left L (pow_pos two_pos k)) M
    have h25 : exactAxis0Defect G R β (2 ^ k * L) M ≤ 2 / 5 := le_trans hle hD
    have h1 := hdbl (le_trans h25 SwapDefectChain.two_fifths_lt_log_two.le)
    have h2 := B_sharp_le_sq h0 h25
    have h3 : (exactAxis0Defect G R β (2 ^ k * L) M) ^ 2 ≤
        (32 / 27 * (27 / 32 * exactAxis0Defect G R β L M) ^ 2 ^ k) ^ 2 :=
      pow_le_pow_left₀ h0 ih 2
    calc exactAxis0Defect G R β (2 * (2 ^ k * L)) M
        ≤ SwapDefectSpine.B_sharp (exactAxis0Defect G R β (2 ^ k * L) M) := h1
      _ ≤ 27 / 32 * (exactAxis0Defect G R β (2 ^ k * L) M) ^ 2 := h2
      _ ≤ 27 / 32 * (32 / 27 * (27 / 32 * exactAxis0Defect G R β L M) ^ 2 ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 32 / 27 * (27 / 32 * exactAxis0Defect G R β L M) ^ 2 ^ (k + 1) := by
          rw [pow_succ 2 k, pow_mul]; ring

open Aperanton.LatticeGaugeModel4D in
/-- **Every time from `2^k L` on (`exactAxis0Defect_decay_from`).**  The bound of the time
    `2^k L` holds at every time `L' ≥ 2^k L`. -/
theorem exactAxis0Defect_decay_from
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hD : letI : NeZero L := ⟨hL.ne'⟩; exactAxis0Defect G R β L M ≤ 2 / 5)
    (k L' : ℕ) (hk : 2 ^ k * L ≤ L') :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero L' := ⟨(lt_of_lt_of_le (Nat.mul_pos (pow_pos two_pos k) hL) hk).ne'⟩
    exactAxis0Defect G R β L' M ≤
      32 / 27 * (27 / 32 * exactAxis0Defect G R β L M) ^ 2 ^ k := by
  have hpos : 0 < 2 ^ k * L := Nat.mul_pos (pow_pos two_pos k) hL
  exact le_trans (exactAxis0Defect_antitone G R hβ (2 ^ k * L) L' hpos hk M)
    (exactAxis0Defect_dyadic_decay G R hβ L hL M hD k)

/-! ### The long law at the exact power, and the time gap of a cold slice

At a truncation degree the partition function over a slice is a power sum of the eigenvalues of
the Gram slice (`TraceRung.normTrace`: one plus the excited trace).  For nonnegative reals a sum of
`p`-th powers is at most the `p`-th power of the sum (`p ≥ 1`), so the excited trace at a time
`m ≥ n` is at most the `(m/n)`-th power of the excited trace at the time `n`.  The bound is neutral
to the truncation, so the exact defect keeps it (`exactAxis0Defect_long_rpow`).
`SwapDefectEnlargement.exact_long` is this law at the exponent one and `exact_long_sharp` at the
exponent `3/2`; `TransferClusterBound.rsum_mul_le` is the power law of the excited trace at the
integer multiples of a time, for a matrix.  The tools are those modules' (positivity of the
transfer matrix, monotonicity of power sums): `W = 0`; what is added is the exponent `m/n` on the
exact defect, and its reading on a cold box.

At the times `2^k L` the doubling chain above is the sharper of the two (its base is `(27/32) D`
against `exp(D) - 1 ≥ D`); at every other time the long law is, the chain losing a factor two in
the exponent between two of its times.

One coupling and one slice throughout.  The rate of `cold_box_time_decay` is `log(100/7)/N` for
the slice `(4N)³`: it falls like the inverse of the cold side.  That a side is cold at a large
coupling is not proved here or in the kernel ((UNB)); `ColdCubeVarianceRate4D` (CR4) is the
statement of this kind for observables on the cubic torus. -/

/-- A sum of `p`-th powers of nonnegative reals is at most the `p`-th power of the sum, for a
    real `p ≥ 1`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {p : ℝ} (hp : 1 ≤ p) : ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h1 := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
    have h2 := Real.add_rpow_le_rpow_add (ha j (Finset.mem_insert_self j s))
      (Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)) hp
    linarith

/-- `log(100/7) > 53/20`: the rate `log(100/7)/N` of `cold_box_time_decay` is above `2.65/N`.
    (`log(100/7) = 2.659…`.) -/
theorem log_hundred_sevenths_gt : (53 : ℝ) / 20 < Real.log (100 / 7) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (53 / 20) ^ 20 = Real.exp 1 ^ 53 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h2 : Real.exp 1 ^ 53 < (100 / 7 : ℝ) ^ 20 :=
    calc Real.exp 1 ^ 53 < (2.7182818286 : ℝ) ^ 53 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < (100 / 7 : ℝ) ^ 20 := by norm_num
  rw [← h1] at h2
  exact lt_of_pow_lt_pow_left₀ 20 (by norm_num) h2

section TimeGap

open Aperanton.LatticeGaugeModel4D Aperanton.TraceRung Filter Topology

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The excited trace of a truncation at a later time (`normTrace_sub_one_le_rpow`).**  For
    `0 < n ≤ m`: the excited trace at the time `m` is at most the `(m/n)`-th power of the excited
    trace at the time `n`.  The ratios `(λ_i/λ₀)^n` of the excited levels are nonnegative reals,
    and a sum of `p`-th powers is at most the `p`-th power of the sum (`p = m/n ≥ 1`). -/
theorem normTrace_sub_one_le_rpow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    normTrace G M R β K m - 1 ≤ (normTrace G M R β K n - 1) ^ ((m : ℝ) / (n : ℝ)) := by
  classical
  have hlam := gramTopEig_pos G R hβ M K
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  set q : SliceMode M d K → ℝ := fun i ↦ gramEig G M R β K i / gramTopEig G M R β K with hq
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (gramEig_nonneg G M R β K i) hlam.le
  have hqi₀ : q i₀ = 1 := by
    simp only [hq]
    rw [hi₀, div_self hlam.ne']
  have hT : ∀ k : ℕ, normTrace G M R β K k - 1 = ∑ i ∈ Finset.univ.erase i₀, q i ^ k := by
    intro k
    have h1 : normTrace G M R β K k = ∑ i : SliceMode M d K, q i ^ k :=
      normTrace_eq_sum G M R β K k
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hqi₀, one_pow]
    ring
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnr, one_mul]
    exact_mod_cast hnm
  have hterm : ∀ i, q i ^ m = (q i ^ n) ^ ((m : ℝ) / (n : ℝ)) := by
    intro i
    rw [← Real.rpow_natCast (q i) n, ← Real.rpow_mul (hq0 i), mul_div_cancel₀ _ hnr.ne',
      Real.rpow_natCast]
  rw [hT m, hT n, Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  exact sum_rpow_le_rpow_sum _ _ (fun i _ ↦ pow_nonneg (hq0 i) n) hp

/-- The truncated defect at the time `L` is at most twice the excited trace at that time. -/
theorem polyAxis0Defect_le_two_mul {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K L : ℕ) (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    polyAxis0Defect G R β K L M ≤ 2 * (normTrace G M R β K L - 1) := by
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨hS0, hQ0, -, -⟩ := normTrace_facts G R hβ M K L
  rw [polyAxis0Defect_eq_normTrace G R (K := K) hβ L hL M]
  have h1 : Real.log (normTrace G M R β K L) ≤ normTrace G M R β K L - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have h2 : 0 ≤ Real.log (normTrace G M R β K (2 * L)) := Real.log_nonneg (by linarith)
  linarith

/-- The excited trace of a truncation at the time `L` is at most `exp(defect) - 1`. -/
theorem normTrace_sub_one_le_exp {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K L : ℕ) (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    normTrace G M R β K L - 1 ≤ Real.exp (polyAxis0Defect G R β K L M) - 1 := by
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨hS0, hQ0, hQS, -⟩ := normTrace_facts G R hβ M K L
  have hT1 : 0 < normTrace G M R β K L := by linarith
  have hT2 : 0 < normTrace G M R β K (2 * L) := by linarith
  have hle : Real.log (normTrace G M R β K (2 * L)) ≤ Real.log (normTrace G M R β K L) :=
    Real.log_le_log hT2 (by linarith)
  have hD : Real.log (normTrace G M R β K L) ≤ polyAxis0Defect G R β K L M := by
    rw [polyAxis0Defect_eq_normTrace G R (K := K) hβ L hL M]
    linarith
  have h := Real.exp_le_exp.mpr hD
  rw [Real.exp_log hT1] at h
  linarith

/-- **THE LONG LAW AT THE EXACT POWER (`exactAxis0Defect_long_rpow`).**  For every slice `M`,
    every `β ≥ 0` and all times `0 < n ≤ m`: the exact defect at the time `m` is at most
    `2 (exp(D(n)) - 1)^{m/n}`, `D(n)` the exact defect at the time `n`.  No smallness is asked.
    `SwapDefectEnlargement.exact_long` is the exponent one and `exact_long_sharp` the exponent
    `3/2` (for `3n ≤ 2m`); here the exponent is `m/n` itself. -/
theorem exactAxis0Defect_long_rpow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m) :
    letI : NeZero n := ⟨hn.ne'⟩
    letI : NeZero m := ⟨(lt_of_lt_of_le hn hnm).ne'⟩
    exactAxis0Defect G R β m M ≤
      2 * (Real.exp (exactAxis0Defect G R β n M) - 1) ^ ((m : ℝ) / (n : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have : NeZero m := ⟨hm.ne'⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) := by positivity
  have htm := tendsto_polyAxis0Defect G R hβ m M
  have htn := tendsto_polyAxis0Defect G R hβ n M
  have hcont : Continuous fun x : ℝ ↦ 2 * (Real.exp x - 1) ^ ((m : ℝ) / (n : ℝ)) :=
    continuous_const.mul
      ((Real.continuous_rpow_const hp0).comp (Real.continuous_exp.sub continuous_const))
  have hR := (hcont.tendsto (exactAxis0Defect G R β n M)).comp htn
  refine le_of_tendsto_of_tendsto' htm hR (fun K ↦ ?_)
  have h1 := polyAxis0Defect_le_two_mul G R hβ M K m hm
  have h2 := normTrace_sub_one_le_rpow G R hβ M K hn hnm
  have h3 := normTrace_sub_one_le_exp G R hβ M K n hn
  obtain ⟨hS0, -, -, -⟩ := normTrace_facts G R hβ M K n
  have h4 : (normTrace G M R β K n - 1) ^ ((m : ℝ) / (n : ℝ)) ≤
      (Real.exp (polyAxis0Defect G R β K n M) - 1) ^ ((m : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow hS0 h3 hp0
  simp only [Function.comp_apply]
  linarith

/-- **One reading under `log 2` and the limit of the time (`exactAxis0Defect_tendsto_zero`).**
    If the exact defect at one time `L` is under `log 2`, the exact defects at the times `L + n`
    tend to zero, at least as fast as `2 (exp(D(L)) - 1)^{(L+n)/L}`.  A transfer matrix with two
    equal largest eigenvalues has the defect `log 2` at every time
    (`ClusterTraceInequality.degenerate_top_eigenvalue_breaks_cluster` is that matrix): the
    threshold cannot be raised. -/
theorem exactAxis0Defect_tendsto_zero {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) (hL : 0 < L) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hD : letI : NeZero L := ⟨hL.ne'⟩; exactAxis0Defect G R β L M < Real.log 2) :
    Tendsto
      (fun n : ℕ ↦
        letI : NeZero (L + n) := ⟨(Nat.add_pos_left hL n).ne'⟩
        exactAxis0Defect G R β (L + n) M)
      atTop (𝓝 0) := by
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨h0, -⟩ := exactAxis0Defect_bounds G R hβ L hL M
  set D := exactAxis0Defect G R β L M with hDdef
  have hb0 : 0 ≤ Real.exp D - 1 := by linarith [Real.add_one_le_exp D]
  have hb1 : Real.exp D - 1 < 1 := by
    have h : Real.exp D < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hD
    rw [Real.exp_log (by norm_num)] at h
    linarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hexp : Tendsto (fun n : ℕ ↦ ((L + n : ℕ) : ℝ) / (L : ℝ)) atTop atTop := by
    apply Tendsto.atTop_div_const hLr
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n L) tendsto_id)
  have hbound : Tendsto
      (fun n : ℕ ↦ 2 * (Real.exp D - 1) ^ (((L + n : ℕ) : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_atTop_of_base_lt_one (Real.exp D - 1) (by linarith) hb1).comp hexp
    simpa using h.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun n ↦ ?_)
    (fun n ↦ ?_)
  · have : NeZero (L + n) := ⟨(Nat.add_pos_left hL n).ne'⟩
    exact (exactAxis0Defect_bounds G R hβ (L + n) (Nat.add_pos_left hL n) M).1
  · exact exactAxis0Defect_long_rpow G R hβ M L (L + n) hL (Nat.le_add_right L n)

/-- **A cold box, and every later time over its slice (`cold_box_time_decay`).**  At a coupling
    `β ≥ 0` at which the box of side `N` is cold (`swapDefect4D ≤ 1/80`), the exact defect over
    the slice `(4N)³` at every time `L' ≥ N` is at most `2 (7/100)^{L'/N}`: it falls by the
    factor `e^{-μ}` per lattice unit of time, `μ = log(100/7)/N > 2.65/N`
    (`log_hundred_sevenths_gt`).  The excited trace at the time `N` is the kernel's
    (`TraceRung.halfTime_trace_eventually_le`: at most `7/100` at every large truncation); the
    later times are the power law of the excited trace. -/
theorem cold_box_time_decay {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80)
    (L' : ℕ) (hNL' : N ≤ L') :
    letI : NeZero L' := ⟨(lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne N)) hNL').ne'⟩
    exactAxis0Defect G R β L' (slice4 N) ≤ 2 * (7 / 100 : ℝ) ^ ((L' : ℝ) / (N : ℝ)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hL' : 0 < L' := lt_of_lt_of_le hN hNL'
  have : NeZero L' := ⟨hL'.ne'⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : (0 : ℝ) ≤ (L' : ℝ) / (N : ℝ) := by positivity
  have ht := tendsto_polyAxis0Defect G R hβ L' (slice4 N)
  refine le_of_tendsto ht ?_
  filter_upwards [(halfTime_trace_eventually_le G R hβ N hA).2] with K hK
  have h1 := polyAxis0Defect_le_two_mul G R hβ (slice4 N) K L' hL'
  have h2 := normTrace_sub_one_le_rpow G R hβ (slice4 N) K hN hNL'
  obtain ⟨hS0, -, -, -⟩ := normTrace_facts G R hβ (slice4 N) K N
  have h3 : (normTrace G (slice4 N) R β K N - 1) ^ ((L' : ℝ) / (N : ℝ)) ≤
      (7 / 100 : ℝ) ^ ((L' : ℝ) / (N : ℝ)) := Real.rpow_le_rpow hS0 hK hp0
  linarith

/-- **An excited trace under a bar bounds every excited eigenvalue
    (`gramEig_pow_le_of_normTrace`).**  If the excited trace of a truncation at the time `n` is at
    most `ε` and `i₀` is an index of the largest eigenvalue `λ₀` of the Gram slice, every other
    index `i` has `λ_i^n ≤ ε λ₀^n`: one term of a sum of nonnegative terms. -/
theorem gramEig_pow_le_of_normTrace {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K n : ℕ) {ε : ℝ}
    (hε : normTrace G M R β K n - 1 ≤ ε) (i₀ i : SliceMode M d K)
    (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K) (hne : i ≠ i₀) :
    gramEig G M R β K i ^ n ≤ ε * gramTopEig G M R β K ^ n := by
  classical
  have hlam := gramTopEig_pos G R hβ M K
  have hsum : normTrace G M R β K n - 1 =
      ∑ j ∈ Finset.univ.erase i₀, (gramEig G M R β K j / gramTopEig G M R β K) ^ n := by
    rw [normTrace_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
      div_self hlam.ne', one_pow]
    ring
  have hterm : (gramEig G M R β K i / gramTopEig G M R β K) ^ n ≤
      normTrace G M R β K n - 1 := by
    rw [hsum]
    exact Finset.single_le_sum
      (f := fun j ↦ (gramEig G M R β K j / gramTopEig G M R β K) ^ n)
      (fun j _ ↦ pow_nonneg (div_nonneg (gramEig_nonneg G M R β K j) hlam.le) n)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
  have h7 := le_trans hterm hε
  rwa [div_pow, div_le_iff₀ (pow_pos hlam n)] at h7

/-- **An excited trace under one: the largest eigenvalue is simple
    (`gramTop_unique_of_normTrace`).** -/
theorem gramTop_unique_of_normTrace {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K n : ℕ) {ε : ℝ} (hε1 : ε < 1)
    (hε : normTrace G M R β K n - 1 ≤ ε) :
    ∃! i₀ : SliceMode M d K, gramEig G M R β K i₀ = gramTopEig G M R β K := by
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have h := gramEig_pow_le_of_normTrace G R hβ M K n hε i₀ i hi₀ hne
  have hlam := gramTopEig_pos G R hβ M K
  rw [hi] at h
  nlinarith [pow_pos hlam n, mul_pos (sub_pos.mpr hε1) (pow_pos hlam n)]

/-- **The gap of the truncated transfer matrices of a cold slice (`cold_box_spectral_gap`).**
    At a coupling `β ≥ 0` at which the box of side `N` is cold, for every large truncation `K`:
    if `i₀` is an index of the largest eigenvalue `λ₀` of the Gram slice of the slice `(4N)³`,
    every other index `i` has `100 λ_i^N ≤ 7 λ₀^N`.  So every other eigenvalue is at most
    `(7/100)^{1/N} λ₀`: a gap of at least `log(100/7)/N` between the two lowest levels of `-log`
    of the transfer matrix of the truncation. -/
theorem cold_box_spectral_gap {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    ∀ᶠ K : ℕ in atTop, ∀ i₀ i : SliceMode (slice4 N) d K,
      gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K → i ≠ i₀ →
      100 * gramEig G (slice4 N) R β K i ^ N ≤ 7 * gramTopEig G (slice4 N) R β K ^ N := by
  filter_upwards [(halfTime_trace_eventually_le G R hβ N hA).2] with K hK
  intro i₀ i hi₀ hne
  have h := gramEig_pow_le_of_normTrace G R hβ (slice4 N) K N hK i₀ i hi₀ hne
  linarith

/-- **The vacuum of a cold slice is simple (`cold_box_top_simple`).**  For every large
    truncation the largest eigenvalue of the Gram slice of the slice `(4N)³` is attained at
    exactly one index. -/
theorem cold_box_top_simple {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    ∀ᶠ K : ℕ in atTop, ∃! i₀ : SliceMode (slice4 N) d K,
      gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K := by
  filter_upwards [(halfTime_trace_eventually_le G R hβ N hA).2] with K hK
  exact gramTop_unique_of_normTrace G R hβ (slice4 N) K N (by norm_num) hK

end TimeGap

/-! ### The free energy of the time

`log Z(n | M) / n` does not increase with the time `n` (ΠΑΝΠΛΕΥΡΟΝ's `norm` law) and is bounded
below (its `mult` law), so it has a limit `f`, the free energy of the slice per unit of time.  The
excitation part `log Z(a | M) - a f` is between half the exact defect and the exact defect at the
time `a` (`timeExcitation_bounds`).  In the words of a transfer operator with the levels
`λ₀ ≥ λ₁ ≥ …` the excitation part is `log (1 + Σ_{i ≥ 1} (λ_i/λ₀)^a)`; no operator is built
here, the statements are about the partition functions of Wilson's measure.
`WilsonExcitedTrace4D.excited_trace_eventually_window` is the window of the excited trace of a
truncation, up to an `ε`; this is the exact form, with no truncation. -/

section FreeEnergy

open Aperanton.LatticeGaugeModel4D Aperanton.TraceRung Aperanton.SwapDefectEverySide
open Filter Topology

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The free energy of the slice `M` per unit of time: the infimum over the times `n ≥ 1` of
    `log Z(n | M) / n`. -/
noncomputable def timeFreeEnergy {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] : ℝ :=
  ⨅ n : ℕ, axisLog G R β M (n + 1) / ((n : ℝ) + 1)

/-- The excitation part of `log Z` at the time `a`: what `log Z(a | M)` has above `a` times the
    free energy per unit of time. -/
noncomputable def timeExcitation {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] (a : ℕ) : ℝ :=
  axisLog G R β M a - (a : ℝ) * timeFreeEnergy G R β M

/-- `log Z(k | M) / k` is at least `(log Z(2a | M) - log Z(a | M)) / a`, for all `a, k ≥ 1`:
    ΠΑΝΠΛΕΥΡΟΝ's `norm` and `mult` laws. -/
theorem axisLog_div_ge {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    (axisLog G R β M (2 * a) - axisLog G R β M a) / (a : ℝ) ≤ axisLog G R β M k / (k : ℝ) := by
  obtain ⟨hnorm, -, hmult⟩ := axis_ineqs G R hβ M
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := hnorm k (k * a) hk (Nat.le_mul_of_pos_right k ha)
  have h2 := hmult a k ha hk
  push_cast at h1
  have h3 : axisLog G R β M (k * a) ≤ (a : ℝ) * axisLog G R β M k := by
    have : (k : ℝ) * axisLog G R β M (k * a) ≤ (k : ℝ) * ((a : ℝ) * axisLog G R β M k) := by
      linarith
    exact le_of_mul_le_mul_left this hkr
  rw [div_le_div_iff₀ har hkr]
  nlinarith

/-- `log Z(n | M) / n` does not increase with the time `n`. -/
theorem axisLog_div_antitone {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    Antitone fun n : ℕ ↦ axisLog G R β M (n + 1) / ((n : ℝ) + 1) := by
  obtain ⟨hnorm, -, -⟩ := axis_ineqs G R hβ M
  intro n n' hnn'
  have h := hnorm (n + 1) (n' + 1) (Nat.succ_pos n) (Nat.succ_le_succ hnn')
  push_cast at h
  change axisLog G R β M (n' + 1) / ((n' : ℝ) + 1) ≤ axisLog G R β M (n + 1) / ((n : ℝ) + 1)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- `log Z(n | M) / n` is bounded below, by `log Z(2 | M) - log Z(1 | M)`. -/
theorem axisLog_div_bddBelow {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    BddBelow (Set.range fun n : ℕ ↦ axisLog G R β M (n + 1) / ((n : ℝ) + 1)) := by
  refine ⟨(axisLog G R β M (2 * 1) - axisLog G R β M 1) / ((1 : ℕ) : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := axisLog_div_ge G R hβ M (a := 1) (k := n + 1) one_pos (Nat.succ_pos n)
  push_cast at h ⊢
  exact h

/-- **The free energy per unit of time is the limit (`tendsto_axisLog_div`).**  `log Z(n | M) / n`
    tends to `timeFreeEnergy` as the time `n` grows. -/
theorem tendsto_axisLog_div {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    Tendsto (fun n : ℕ ↦ axisLog G R β M (n + 1) / ((n : ℝ) + 1)) atTop
      (𝓝 (timeFreeEnergy G R β M)) :=
  tendsto_atTop_ciInf (axisLog_div_antitone G R hβ M) (axisLog_div_bddBelow G R hβ M)

/-- **The excitation part is pinned by the defect (`timeExcitation_bounds`).**  At every time
    `a ≥ 1`, over every slice and at every `β ≥ 0`:
    `D(a)/2 ≤ log Z(a | M) - a f ≤ D(a)`, with `f` the free energy per unit of time and `D(a)` the
    exact defect at the time `a`.  In particular the excitation part is nonnegative. -/
theorem timeExcitation_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (a : ℕ) (ha : 0 < a) :
    letI : NeZero a := ⟨ha.ne'⟩
    0 ≤ timeExcitation G R β M a ∧
      exactAxis0Defect G R β a M / 2 ≤ timeExcitation G R β M a ∧
      timeExcitation G R β M a ≤ exactAxis0Defect G R β a M := by
  have : NeZero a := ⟨ha.ne'⟩
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hbdd := axisLog_div_bddBelow G R hβ M
  have hle : ∀ b : ℕ, 0 < b → (b : ℝ) * timeFreeEnergy G R β M ≤ axisLog G R β M b := by
    intro b hb
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    have h := ciInf_le hbdd n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h' : timeFreeEnergy G R β M ≤ axisLog G R β M (n + 1) / ((n : ℝ) + 1) := h
    rw [le_div_iff₀ hpos] at h'
    push_cast
    linarith
  have hge : (axisLog G R β M (2 * a) - axisLog G R β M a) / (a : ℝ) ≤
      timeFreeEnergy G R β M := by
    refine le_ciInf fun n ↦ ?_
    have h := axisLog_div_ge G R hβ M (a := a) (k := n + 1) ha (Nat.succ_pos n)
    push_cast at h
    exact h
  rw [div_le_iff₀ har] at hge
  have e := exactAxis0Defect_eq_axisLog G R β a ha M
  have h1 := hle a ha
  have h2 := hle (2 * a) (Nat.mul_pos two_pos ha)
  push_cast at h2
  unfold timeExcitation
  rw [e]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **A cold box: `log Z` over its slice reaches `L' f` exponentially fast
    (`cold_box_timeExcitation_le`).**  At a coupling `β ≥ 0` at which the box of side `N` is cold,
    over the slice `(4N)³` and at every time `L' ≥ N`:
    `0 ≤ log Z(L') - L' f ≤ 2 (7/100)^{L'/N}`. -/
theorem cold_box_timeExcitation_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80)
    (L' : ℕ) (hNL' : N ≤ L') :
    0 ≤ timeExcitation G R β (slice4 N) L' ∧
      timeExcitation G R β (slice4 N) L' ≤ 2 * (7 / 100 : ℝ) ^ ((L' : ℝ) / (N : ℝ)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hL' : 0 < L' := lt_of_lt_of_le hN hNL'
  obtain ⟨h0, -, h1⟩ := timeExcitation_bounds G R hβ (slice4 N) L' hL'
  exact ⟨h0, le_trans h1 (cold_box_time_decay G R hβ N hA L' hNL')⟩

/-- **The hypothesis is met: strong coupling (`strong_coupling_time_gap`).**  For every compact
    group with the tree's instances, every continuous unitary representation of dimension `d`,
    every `β ≥ 0` with `15360 d β ≤ 1` and every side `N ≥ 64`, over the slice `(4N)³` and at
    every time `L' ≥ N`: the exact defect and the excitation part of `log Z` are at most
    `2 (7/100)^{L'/N}`.  The cold box is ΠΑΝΠΛΕΥΡΟΝ's `cold_every_side_strong_coupling`.  The
    band of couplings is bounded and the rate falls like `1/N`; `strong_coupling_uniform_gap`
    has a rate that does not depend on the slice, `log(20/17)/64`.  Neither is the gap of the
    cluster expansion, which grows without bound as `β → 0`. -/
theorem strong_coupling_time_gap {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : 15360 * (d : ℝ) * β ≤ 1) (N : ℕ) [NeZero N] (hN : 64 ≤ N)
    (L' : ℕ) (hNL' : N ≤ L') :
    letI : NeZero L' := ⟨(lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne N)) hNL').ne'⟩
    exactAxis0Defect G R β L' (slice4 N) ≤ 2 * (7 / 100 : ℝ) ^ ((L' : ℝ) / (N : ℝ)) ∧
      0 ≤ timeExcitation G R β (slice4 N) L' ∧
      timeExcitation G R β (slice4 N) L' ≤ 2 * (7 / 100 : ℝ) ^ ((L' : ℝ) / (N : ℝ)) := by
  have hA := cold_every_side_strong_coupling G R hsmall hN
  obtain ⟨h0, h1⟩ := cold_box_timeExcitation_le G R hβ N hA L' hNL'
  exact ⟨cold_box_time_decay G R hβ N hA L' hNL', h0, h1⟩

/-- **Strong coupling: the gap of the truncated transfer matrices
    (`strong_coupling_spectral_gap`).**  On the same band, for every large truncation the largest
    eigenvalue `λ₀` of the Gram slice of the slice `(4N)³` is attained at exactly one index, and
    every other eigenvalue `λ` has `100 λ^N ≤ 7 λ₀^N`. -/
theorem strong_coupling_spectral_gap {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : 15360 * (d : ℝ) * β ≤ 1) (N : ℕ) [NeZero N] (hN : 64 ≤ N) :
    ∀ᶠ K : ℕ in atTop,
      (∃! i₀ : SliceMode (slice4 N) d K,
        gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K) ∧
      ∀ i₀ i : SliceMode (slice4 N) d K,
        gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K → i ≠ i₀ →
        100 * gramEig G (slice4 N) R β K i ^ N ≤ 7 * gramTopEig G (slice4 N) R β K ^ N := by
  have hA := cold_every_side_strong_coupling G R hsmall hN
  filter_upwards [cold_box_top_simple G R hβ N hA, cold_box_spectral_gap G R hβ N hA]
    with K h1 h2
  exact ⟨h1, h2⟩

end FreeEnergy

/-! ### One cold box: a rate that does not depend on the slice

`cold_box_time_decay` reads one cold box of side `N` on the slice `(4N)³` and its rate
`log(100/7)/N` falls like the inverse of the slice.  The doubling chain of the swap defect
(`Psychrotes.dyadic_decay`, read on the cube by `ColdCubeVarianceRate4D`: CR1, CR2, CR3) makes the
cubes of side `2^k N₀` colder at the rate of ONE box: `exp(A(β, 2^k N₀)) - 1 ≤ (17/20)^{2^k}`.
Joined to the long law at the exact power this gives, over the slice `(2M)³`, `M = 2^k N₀`, at
every time `L' ≥ M`, a defect at most `2 (17/20)^{L'/N₀}`, and for every large truncation every
excited eigenvalue `λ` of the Gram slice has `20 λ^{N₀} ≤ 17 λ₀^{N₀}`: the same rate
`log(20/17)/N₀` on every one of these slices.  `ColdCubeVarianceRate4D.coldCube_slab_variance_cluster`
(CR4) is the reading of the same chain on the variance of slab observables of the cubic torus; this
is its reading on the partition functions and on the spectrum of the truncations, at every time. -/

section ColdCube

open Aperanton.LatticeGaugeModel4D Aperanton.TraceRung Aperanton.SwapDefectEverySide
open Aperanton.ColdCubeVarianceRate4D
open Filter Topology

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **One cold box, every doubled cube, every later time (`coldCube_time_decay`).**  At a coupling
    `β ≥ 0` at which the box of side `N₀` is cold, over the slice `(2M)³` with `M = 2^k N₀` and at
    every time `L' ≥ M`, the exact defect is at most `2 (17/20)^{L'/N₀}`.  The rate
    `log(20/17)/N₀` is the cold box's, whatever `k`. -/
theorem coldCube_time_decay {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (L' : ℕ) (hML' : M ≤ L') :
    letI : NeZero L' := ⟨(lt_of_lt_of_le (NeZero.pos M) hML').ne'⟩
    exactAxis0Defect G R β L' (fun _ : Fin 3 ↦ 2 * M) ≤
      2 * (17 / 20 : ℝ) ^ ((L' : ℝ) / (N₀ : ℝ)) := by
  have hlong := exactAxis0Defect_long_rpow G R hβ (fun _ : Fin 3 ↦ 2 * M) M L' (NeZero.pos M) hML'
  obtain ⟨h0, -, hexp⟩ := coldCube_defect_le G R hcold k
  rw [← hM, swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ M] at h0 hexp
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 := by
    have := Real.add_one_le_exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M))
    linarith
  have hrate := rpow_rate_le hN₀ k hM hη0 hexp (Nat.cast_nonneg L')
  linarith

/-- **The excitation part of `log Z` over the doubled cubes (`coldCube_timeExcitation_le`).**
    `0 ≤ log Z(L' | (2M)³) - L' f ≤ 2 (17/20)^{L'/N₀}` at every time `L' ≥ M = 2^k N₀`. -/
theorem coldCube_timeExcitation_le {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (L' : ℕ) (hML' : M ≤ L') :
    0 ≤ timeExcitation G R β (fun _ : Fin 3 ↦ 2 * M) L' ∧
      timeExcitation G R β (fun _ : Fin 3 ↦ 2 * M) L' ≤
        2 * (17 / 20 : ℝ) ^ ((L' : ℝ) / (N₀ : ℝ)) := by
  have hL' : 0 < L' := lt_of_lt_of_le (NeZero.pos M) hML'
  obtain ⟨h0, -, h1⟩ := timeExcitation_bounds G R hβ (fun _ : Fin 3 ↦ 2 * M) L' hL'
  exact ⟨h0, le_trans h1 (coldCube_time_decay G R hβ hN₀ hcold k M hM L' hML')⟩

/-- **The excited trace of the doubled cube at its own time (`coldCube_excited_trace_eventually`).**
    For every large truncation the excited trace over the slice `(2M)³` at the time `M = 2^k N₀`
    is at most `(17/20)^{2^k}`. -/
theorem coldCube_excited_trace_eventually {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) :
    ∀ᶠ K : ℕ in atTop,
      normTrace G (fun _ : Fin 3 ↦ 2 * M) R β K M - 1 ≤ (17 / 20 : ℝ) ^ (2 ^ k) := by
  obtain ⟨h0, h80, -⟩ := coldCube_defect_le G R hcold k
  have IC : InterfaceICrit (swapDefect4D G (charPlaq G R)) := interfaceICrit_swapDefect4D_char G R
  have hd := Aperanton.Psychrotes.dyadic_decay IC hcold k
  rw [← hM] at h0 h80 hd
  rw [swapDefect4D_eq_exactAxis0Defect_cubeRep G R hβ M] at h0 h80 hd
  have hpow : (0 : ℝ) < (17 / 20 : ℝ) ^ (2 ^ k) := by positivity
  have hlt : Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1 <
      (17 / 20 : ℝ) ^ (2 ^ k) := by
    have h := Real.add_one_le_exp (-(exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)))
    have hpos := Real.exp_pos (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M))
    have hexp : Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) *
        Real.exp (-(exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hE : Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) ≤ 80 / 79 := by
      nlinarith
    nlinarith
  have ht := tendsto_polyAxis0Defect G R hβ M (fun _ : Fin 3 ↦ 2 * M)
  have hcont : Tendsto
      (fun K : ℕ ↦ Real.exp (polyAxis0Defect G R β K M (fun _ : Fin 3 ↦ 2 * M)) - 1) atTop
      (𝓝 (Real.exp (exactAxis0Defect G R β M (fun _ : Fin 3 ↦ 2 * M)) - 1)) :=
    ((Real.continuous_exp.tendsto _).comp ht).sub_const 1
  filter_upwards [hcont.eventually_lt_const hlt] with K hK
  have h1 := normTrace_sub_one_le_exp G R hβ (fun _ : Fin 3 ↦ 2 * M) K M (NeZero.pos M)
  linarith

/-- **The gap of the truncated transfer matrices does not close along the doubled cubes
    (`coldCube_spectral_gap`).**  At a coupling `β ≥ 0` at which the box of side `N₀` is cold, for
    every `k`, over the slice `(2M)³` with `M = 2^k N₀`, for every large truncation: the largest
    eigenvalue `λ₀` of the Gram slice is attained at exactly one index, and every other eigenvalue
    `λ` has `20 λ^{N₀} ≤ 17 λ₀^{N₀}`.  The ratio `(17/20)^{1/N₀}` is the same on every one of
    these slices. -/
theorem coldCube_spectral_gap {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) :
    ∀ᶠ K : ℕ in atTop,
      (∃! i₀ : SliceMode (fun _ : Fin 3 ↦ 2 * M) d K,
        gramEig G (fun _ : Fin 3 ↦ 2 * M) R β K i₀ =
          gramTopEig G (fun _ : Fin 3 ↦ 2 * M) R β K) ∧
      ∀ i₀ i : SliceMode (fun _ : Fin 3 ↦ 2 * M) d K,
        gramEig G (fun _ : Fin 3 ↦ 2 * M) R β K i₀ =
          gramTopEig G (fun _ : Fin 3 ↦ 2 * M) R β K → i ≠ i₀ →
        20 * gramEig G (fun _ : Fin 3 ↦ 2 * M) R β K i ^ N₀ ≤
          17 * gramTopEig G (fun _ : Fin 3 ↦ 2 * M) R β K ^ N₀ := by
  filter_upwards [coldCube_excited_trace_eventually G R hβ hcold k M hM] with K hK
  have hbar : (17 / 20 : ℝ) ^ (2 ^ k) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (pow_ne_zero k two_ne_zero)
  refine ⟨gramTop_unique_of_normTrace G R hβ _ K M hbar hK, fun i₀ i hi₀ hne ↦ ?_⟩
  have h := gramEig_pow_le_of_normTrace G R hβ _ K M hK i₀ i hi₀ hne
  have hx := gramEig_nonneg G (fun _ : Fin 3 ↦ 2 * M) R β K i
  have hy := (gramTopEig_pos G R hβ (fun _ : Fin 3 ↦ 2 * M) K).le
  have hpowM : ∀ z : ℝ, z ^ M = (z ^ N₀) ^ (2 ^ k) := fun z ↦ by rw [hM, mul_comm, pow_mul]
  rw [hpowM, hpowM, ← mul_pow] at h
  have hroot := le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
    (mul_nonneg (by norm_num) (pow_nonneg hy N₀)) h
  linarith

/-- **Strong coupling: a gap that does not depend on the slice (`strong_coupling_uniform_gap`).**
    For every compact group with the tree's instances, every continuous unitary representation of
    dimension `d`, every `β ≥ 0` with `15360 d β ≤ 1` and every `k`, over the slice `(2M)³` with
    `M = 2^k · 64`: at every time `L' ≥ M` the exact defect and the excitation part of `log Z` are
    at most `2 (17/20)^{L'/64}`, and for every large truncation the largest eigenvalue of the Gram
    slice is simple and every other eigenvalue `λ` has `20 λ^64 ≤ 17 λ₀^64`.  The cold box is
    ΠΑΝΠΛΕΥΡΟΝ's `cold_every_side_strong_coupling` at the side `64`. -/
theorem strong_coupling_uniform_gap {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : 15360 * (d : ℝ) * β ≤ 1) (k : ℕ) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * 64) :
    (∀ L' : ℕ, ∀ hML' : M ≤ L',
        letI : NeZero L' := ⟨(lt_of_lt_of_le (NeZero.pos M) hML').ne'⟩
        exactAxis0Defect G R β L' (fun _ : Fin 3 ↦ 2 * M) ≤
            2 * (17 / 20 : ℝ) ^ ((L' : ℝ) / 64) ∧
          0 ≤ timeExcitation G R β (fun _ : Fin 3 ↦ 2 * M) L' ∧
          timeExcitation G R β (fun _ : Fin 3 ↦ 2 * M) L' ≤
            2 * (17 / 20 : ℝ) ^ ((L' : ℝ) / 64)) ∧
      ∀ᶠ K : ℕ in atTop,
        (∃! i₀ : SliceMode (fun _ : Fin 3 ↦ 2 * M) d K,
          gramEig G (fun _ : Fin 3 ↦ 2 * M) R β K i₀ =
            gramTopEig G (fun _ : Fin 3 ↦ 2 * M) R β K) ∧
        ∀ i₀ i : SliceMode (fun _ : Fin 3 ↦ 2 * M) d K,
          gramEig G (fun _ : Fin 3 ↦ 2 * M) R β K i₀ =
            gramTopEig G (fun _ : Fin 3 ↦ 2 * M) R β K → i ≠ i₀ →
          20 * gramEig G (fun _ : Fin 3 ↦ 2 * M) R β K i ^ 64 ≤
            17 * gramTopEig G (fun _ : Fin 3 ↦ 2 * M) R β K ^ 64 := by
  have hA : swapDefect4D G (charPlaq G R) β 64 ≤ 1 / 80 :=
    cold_every_side_strong_coupling G R hsmall (le_refl 64)
  refine ⟨fun L' hML' ↦ ?_, coldCube_spectral_gap G R hβ hA k M hM⟩
  have h1 := coldCube_time_decay G R hβ (by norm_num : 0 < 64) hA k M hM L' hML'
  obtain ⟨h2, h3⟩ := coldCube_timeExcitation_le G R hβ (by norm_num : 0 < 64) hA k M hM L' hML'
  rw [Nat.cast_ofNat] at h1 h3
  exact ⟨h1, h2, h3⟩

end ColdCube

/-! ### The images of the circle

The kernel `e^{-m|y|}` on the circle of length `L` is the sum over the images `y + nL`.  The even
images are the images of the circle of length `2L`; the odd ones are what the two circles differ
by, and they are of the order `e^{-m(L - |x|)}`, with equality in the bound at `x = 0`.  This is
the one-dimensional identity behind the difference of the propagators of the tori `L'` and `2L'`:
the walks that wind an odd number of times.  It is a statement about one kernel on one circle;
the lattice propagator of a four-dimensional torus is not treated. -/

/-- A sum over the integers is the sum over the even ones plus the sum over the odd ones. -/
theorem hasSum_int_even_add_odd {f : ℤ → ℝ} {a b : ℝ}
    (he : HasSum (fun k : ℤ ↦ f (2 * k)) a) (ho : HasSum (fun k : ℤ ↦ f (2 * k + 1)) b) :
    HasSum f (a + b) := by
  have h2 : Function.Injective (fun k : ℤ ↦ 2 * k) := mul_right_injective₀ (two_ne_zero' ℤ)
  replace ho := ((add_left_injective (1 : ℤ)).comp h2).hasSum_range_iff.2 ho
  refine (h2.hasSum_range_iff.2 he).add_isCompl ?_ ho
  simpa [Function.comp_def] using Int.isCompl_even_odd

/-- The image number `n` of the kernel `e^{-m|y|}` on the circle of length `L`, at the
    separation `x`: `e^{-m|x + nL|}`. -/
noncomputable def imageTerm (m L x : ℝ) (n : ℤ) : ℝ := Real.exp (-m * |x + n * L|)

theorem imageTerm_nonneg (m L x : ℝ) (n : ℤ) : 0 ≤ imageTerm m L x n := (Real.exp_pos _).le

/-- Every image is under `e^{m|x|} (e^{-mL})^{|n|}`. -/
theorem imageTerm_le {m L : ℝ} (hm : 0 ≤ m) (hL : 0 ≤ L) (x : ℝ) (n : ℤ) :
    imageTerm m L x n ≤ Real.exp (m * |x|) * Real.exp (-m * L) ^ n.natAbs := by
  unfold imageTerm
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : |(n : ℝ) * L| - |x| ≤ |x + n * L| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-x)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    exact this
  have h2 : |(n : ℝ) * L| = (n.natAbs : ℝ) * L := by
    rw [abs_mul, abs_of_nonneg hL, Nat.cast_natAbs, Int.cast_abs]
  rw [h2] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 hm]

/-- The images are summable. -/
theorem summable_imageTerm {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : ℝ) :
    Summable (imageTerm m L x) := by
  have hr0 : 0 ≤ Real.exp (-m * L) := (Real.exp_pos _).le
  have hr1 : Real.exp (-m * L) < 1 := by
    have h : Real.exp (-m * L) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    rwa [Real.exp_zero] at h
  have hgeo : Summable (fun k : ℕ ↦ Real.exp (m * |x|) * Real.exp (-m * L) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun k ↦ imageTerm_nonneg m L x _) (fun k ↦ ?_) hgeo
    simpa using imageTerm_le hm.le hL.le x (k : ℤ)
  · refine Summable.of_nonneg_of_le (fun k ↦ imageTerm_nonneg m L x _) (fun k ↦ ?_) hgeo
    simpa using imageTerm_le hm.le hL.le x (-(k : ℤ))

/-- The kernel of the circle of length `L`: the sum of all the images. -/
noncomputable def torusKernel (m L x : ℝ) : ℝ := ∑' n : ℤ, imageTerm m L x n

/-- The odd images of the circle of length `L`. -/
noncomputable def oddImageTail (m L x : ℝ) : ℝ := ∑' n : ℤ, imageTerm m L x (2 * n + 1)

/-- **The circle of length `L` and the circle of length `2L` (`torusKernel_eq_double_add_odd`).**
    The kernel of the circle `L` is the kernel of the circle `2L` plus the odd images: the two
    kernels differ, at every separation, by the sum of the images that wind an odd number of
    times. -/
theorem torusKernel_eq_double_add_odd {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : ℝ) :
    torusKernel m L x = torusKernel m (2 * L) x + oddImageTail m L x := by
  have hs := summable_imageTerm hm hL x
  have h2 : Function.Injective (fun k : ℤ ↦ 2 * k) := mul_right_injective₀ (two_ne_zero' ℤ)
  have heven : (fun k : ℤ ↦ imageTerm m L x (2 * k)) = imageTerm m (2 * L) x := by
    funext k
    unfold imageTerm
    push_cast
    ring_nf
  have he : HasSum (fun k : ℤ ↦ imageTerm m L x (2 * k)) (torusKernel m (2 * L) x) := by
    rw [heven]
    exact (summable_imageTerm hm (by positivity) x).hasSum
  have ho : HasSum (fun k : ℤ ↦ imageTerm m L x (2 * k + 1)) (oddImageTail m L x) :=
    (hs.comp_injective ((add_left_injective (1 : ℤ)).comp h2)).hasSum
  exact (hasSum_int_even_add_odd he ho).tsum_eq

theorem oddImageTail_nonneg (m L x : ℝ) : 0 ≤ oddImageTail m L x :=
  tsum_nonneg fun _ ↦ imageTerm_nonneg m L x _

/-- **The odd images are of the order `e^{-m(L - |x|)}` (`oddImageTail_le`).** -/
theorem oddImageTail_le {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : ℝ) :
    oddImageTail m L x ≤
      2 * Real.exp (-m * (L - |x|)) / (1 - Real.exp (-(2 * m * L))) := by
  have hr0 : 0 ≤ Real.exp (-(2 * m * L)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * m * L)) < 1 := by
    have h : Real.exp (-(2 * m * L)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    rwa [Real.exp_zero] at h
  set C := Real.exp (-m * (L - |x|)) with hC
  have hgeo : Summable (fun k : ℕ ↦ C * Real.exp (-(2 * m * L)) ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hterm : ∀ j : ℤ, ∀ k : ℕ, |(j : ℝ)| = 2 * (k : ℝ) + 1 →
      imageTerm m L x j ≤ C * Real.exp (-(2 * m * L)) ^ k := by
    intro j k hj
    unfold imageTerm
    rw [hC, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : |(j : ℝ) * L| - |x| ≤ |x + j * L| := by
      have := abs_sub_abs_le_abs_sub ((j : ℝ) * L) (-x)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      exact this
    rw [abs_mul, abs_of_nonneg hL.le, hj] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]
  have hs := summable_imageTerm hm hL x
  have h2 : Function.Injective (fun k : ℤ ↦ 2 * k) := mul_right_injective₀ (two_ne_zero' ℤ)
  have hodd : Summable (fun k : ℤ ↦ imageTerm m L x (2 * k + 1)) :=
    hs.comp_injective ((add_left_injective (1 : ℤ)).comp h2)
  have hpos : Summable (fun k : ℕ ↦ imageTerm m L x (2 * (k : ℤ) + 1)) :=
    hodd.comp_injective Nat.cast_injective
  have hneg : Summable (fun k : ℕ ↦ imageTerm m L x (2 * (-((k : ℤ) + 1)) + 1)) :=
    hodd.comp_injective (fun a b h ↦ by simpa using h)
  have e1 : ∑' k : ℕ, imageTerm m L x (2 * (k : ℤ) + 1) ≤ C / (1 - Real.exp (-(2 * m * L))) := by
    have h := hpos.tsum_le_tsum (fun k : ℕ ↦ hterm (2 * ((k : ℕ) : ℤ) + 1) k (by
      push_cast
      rw [abs_of_nonneg (by positivity)])) hgeo
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at h
  have e2 : ∑' k : ℕ, imageTerm m L x (2 * (-((k : ℤ) + 1)) + 1) ≤
      C / (1 - Real.exp (-(2 * m * L))) := by
    have h := hneg.tsum_le_tsum (fun k : ℕ ↦ hterm (2 * (-(((k : ℕ) : ℤ) + 1)) + 1) k (by
      push_cast
      have : (2 * (-((k : ℝ) + 1)) + 1 : ℝ) = -(2 * (k : ℝ) + 1) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)])) hgeo
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at h
  unfold oddImageTail
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ imageTerm m L x (2 * n + 1)) hpos hneg]
  have : 2 * C / (1 - Real.exp (-(2 * m * L))) =
      C / (1 - Real.exp (-(2 * m * L))) + C / (1 - Real.exp (-(2 * m * L))) := by ring
  rw [this]
  exact add_le_add e1 e2

/-- **At the separation zero the bound is an equality (`oddImageTail_zero`).**  The odd images
    at `x = 0` sum to `2 e^{-mL} / (1 - e^{-2mL})`, the right side of `oddImageTail_le`: the bound
    cannot be lowered. -/
theorem oddImageTail_zero {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    oddImageTail m L 0 = 2 * Real.exp (-m * L) / (1 - Real.exp (-(2 * m * L))) := by
  have hr0 : 0 ≤ Real.exp (-(2 * m * L)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * m * L)) < 1 := by
    have h : Real.exp (-(2 * m * L)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    rwa [Real.exp_zero] at h
  have hval : ∀ j : ℤ, ∀ k : ℕ, |(j : ℝ)| = 2 * (k : ℝ) + 1 →
      imageTerm m L 0 j = Real.exp (-m * L) * Real.exp (-(2 * m * L)) ^ k := by
    intro j k hj
    unfold imageTerm
    rw [zero_add, abs_mul, abs_of_nonneg hL.le, hj, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hs := summable_imageTerm hm hL 0
  have h2 : Function.Injective (fun k : ℤ ↦ 2 * k) := mul_right_injective₀ (two_ne_zero' ℤ)
  have hodd : Summable (fun k : ℤ ↦ imageTerm m L 0 (2 * k + 1)) :=
    hs.comp_injective ((add_left_injective (1 : ℤ)).comp h2)
  have hpos : Summable (fun k : ℕ ↦ imageTerm m L 0 (2 * (k : ℤ) + 1)) :=
    hodd.comp_injective Nat.cast_injective
  have hneg : Summable (fun k : ℕ ↦ imageTerm m L 0 (2 * (-((k : ℤ) + 1)) + 1)) :=
    hodd.comp_injective (fun a b h ↦ by simpa using h)
  have e1 : ∑' k : ℕ, imageTerm m L 0 (2 * (k : ℤ) + 1) =
      Real.exp (-m * L) / (1 - Real.exp (-(2 * m * L))) := by
    rw [tsum_congr (fun k : ℕ ↦ hval (2 * ((k : ℕ) : ℤ) + 1) k (by
      push_cast
      rw [abs_of_nonneg (by positivity)])), tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
  have e2 : ∑' k : ℕ, imageTerm m L 0 (2 * (-((k : ℤ) + 1)) + 1) =
      Real.exp (-m * L) / (1 - Real.exp (-(2 * m * L))) := by
    rw [tsum_congr (fun k : ℕ ↦ hval (2 * (-(((k : ℕ) : ℤ) + 1)) + 1) k (by
      push_cast
      have : (2 * (-((k : ℝ) + 1)) + 1 : ℝ) = -(2 * (k : ℝ) + 1) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)])), tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv]
  unfold oddImageTail
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ imageTerm m L 0 (2 * n + 1)) hpos hneg, e1, e2]
  ring

end Aperanton.BalabanSeamCancellation4D
