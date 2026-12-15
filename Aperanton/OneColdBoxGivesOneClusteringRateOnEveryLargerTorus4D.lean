/-
  Aperanton.OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D
  One cold box fixes one rate of exponential clustering on every larger cubic torus at the same
  coupling, whether or not the side of the torus is a doubling of the side of the box.
-/
import Aperanton.InfiniteVolumeCoherent4D
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.SwapDefectEnlargement
import Aperanton.SlabPolynomialAlgebra4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# One cold box gives one clustering rate on every larger torus

## What it binds
The swap defect `swapDefect4D` of Wilson's weight of a gauge carrier; the contraction of the
defect under a doubling of the side (root 680); the enlargement `carrier_far` (a cold side gives
every side from thirty-two times it on); the slab clustering of the cubic torus read at the
torus' own defect (`ymExpect4D_axis_slabSum_cluster_exact`); the variance form of the cluster bound
for the polynomials of a time window (`wilson_slabPoly_variance_cluster`).

## What it proves
* `OCB1` (`forty_mul_swapDefect4D_dyadic_le`): FROM a box of side `N₀` with defect at most
  `1 / 80`: forty times the defect at the side `2 ^ k N₀` is at most `(1 / 2) ^ (2 ^ k)`.
* `OCB2` (`forty_mul_swapDefect4D_le_of_far`): the same bound at every side `N` with
  `32 (2 ^ k N₀) ≤ N`.
* `OCB3` (`ymExpect4D_axis_slabSum_cluster_of_one_cold_box`): FROM the cold box, on the cubic
  torus of side `2 N` with `32 (2 ^ k N₀) ≤ N < 64 (2 ^ k N₀)`, along every axis, for two slab
  sums at the distance `d`: the covariance is at most
  `W₁ W₂ ((1 / 2) ^ ((d + 1) / (64 N₀)) + (3 / 10) (1 / 2) ^ (2 ^ k))`.
  The rate `log 2 / (64 N₀)` names the side of the cold box and no side of the torus; the second
  term is the passage round the torus and tends to zero with the side.
* `OCB4` (`forty_mul_swapDefect4D_le_half_rpow`): at every side `N` with `32 N₀ ≤ N`, forty times
  the defect is at most `(1 / 2) ^ (N / (64 N₀))`, a real power.
* `OCB5` (`winPoly_variance_cluster_of_one_cold_box`): FROM the cold box, on the torus of side
  `2 N` with `32 N₀ ≤ N`, for a polynomial `F` of a time window with the constant `K`: the
  reflected pair of `F` at the shift `j`, less the square of its mean, is in absolute value at most
  `(1 / 2) ^ (j / (64 N₀))` times the reflected pair at the shift `0` less the square of the mean,
  plus `(3 / 5) K ^ 2 (1 / 2) ^ (N / (64 N₀))`. The first term is normalised by the reflected
  variance of `F` and by no supremum of `F`.

## From which hypotheses
One cold box at the coupling, `0 ≤ β` for `OCB3`. No hypothesis on Wilson's weight beyond it.

## The domain
Every compact second countable Hausdorff group with a gauge carrier, every coupling, every side.
-/

namespace Aperanton.OneColdBoxClusteringRate4D

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.InfiniteVolumeCoherent4D Aperanton.WilsonSlabCluster4D
open Aperanton.OptimalFourDimSymBoxContraction4D Aperanton.SwapDefectEnlargement
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.WordVarianceCluster4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem half_pow_two_pow_le_half (k : ℕ) : (1 / 2 : ℝ) ^ (2 ^ k) ≤ 1 / 2 := by
  calc (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
    _ = 1 / 2 := pow_one _

/-- **`OCB1`.** The defect along the doublings of a cold box. -/
theorem forty_mul_swapDefect4D_dyadic_le {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) {N₀ : ℕ} (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80) (k : ℕ) :
    40 * swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    linarith
  | succ k ih =>
    have hnn : 0 ≤ swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀) :=
      C.interfaceICrit_swapDefect4D.hA_nonneg β _
    have hhalf := half_pow_two_pow_le_half k
    have h60 : swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀) ≤ 1 / 60 := by linarith
    have hstep : swapDefect4D G C.wilsonPlaq β (2 * (2 ^ k * N₀)) ≤
        40 * (swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀)) ^ 2 :=
      swapDefect4D_double_le_sq_of_le_one_sixtieth G C.rep β (2 ^ k * N₀) h60
    have hidx : 2 ^ (k + 1) * N₀ = 2 * (2 ^ k * N₀) := by ring
    rw [hidx]
    have hsq : (40 * swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀)) ^ 2 ≤
        ((1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ih 2
    have hpow : ((1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 = (1 / 2 : ℝ) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    calc 40 * swapDefect4D G C.wilsonPlaq β (2 * (2 ^ k * N₀))
        ≤ 40 * (40 * (swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀)) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = (40 * swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀)) ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) ^ (2 ^ k)) ^ 2 := hsq
      _ = (1 / 2 : ℝ) ^ (2 ^ (k + 1)) := hpow

/-- **`OCB2`.** The same bound at every side from thirty-two times a doubling on. -/
theorem forty_mul_swapDefect4D_le_of_far {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    (k : ℕ) {N : ℕ} (hN : 32 * (2 ^ k * N₀) ≤ N) :
    40 * swapDefect4D G C.wilsonPlaq β N ≤ (1 / 2 : ℝ) ^ (2 ^ k) := by
  have hk := forty_mul_swapDefect4D_dyadic_le C β hcold k
  have hhalf := half_pow_two_pow_le_half k
  have hcoldk : swapDefect4D G C.wilsonPlaq β (2 ^ k * N₀) ≤ 1 / 80 := by linarith
  have hpos : 0 < 2 ^ k * N₀ := Nat.mul_pos (pow_pos two_pos k) hN₀
  have hfar := (carrier_far C β hpos hcoldk hN).1
  linarith

/-- **`OCB3`.** ONE COLD BOX GIVES ONE CLUSTERING RATE ON EVERY LARGER TORUS. -/
theorem ymExpect4D_axis_slabSum_cluster_of_one_cold_box
    {d_rep : ℕ} (C : CompactNonAbelianGaugeCarrier G d_rep) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    (k : ℕ) (N : ℕ) [NeZero N] (hlo : 32 * (2 ^ k * N₀) ≤ N) (hhi : N < 64 * (2 ^ k * N₀))
    (μ : Fin 4) (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (d g' : ℕ)
    (hL : s₁ + d + s₂ + g' = 2 * N) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ}
    {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁)
    (h₂ : IsSlabSum (p + ((s₁ + d : ℕ) : ZMod (2 * N))) s₂ W₂ F₂) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    |ymExpect4D G C.wilsonPlaq β (cube4 (2 * N))
        (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * N)) (axisSlabObs μ F₁) *
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * N)) (axisSlabObs μ F₂)| ≤
      W₁ * W₂ * ((1 / 2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / (64 * (N₀ : ℝ))) +
        (3 / 10) * (1 / 2 : ℝ) ^ (2 ^ k)) := by
  let _ : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hNpos : 0 < N := NeZero.pos N
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN0R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  set D : ℝ := swapDefect4D G C.wilsonPlaq β N with hD
  set ε : ℝ := (1 / 2 : ℝ) ^ (2 ^ k) with hε
  have h40 : 40 * D ≤ ε := forty_mul_swapDefect4D_le_of_far C β hN₀ hcold k hlo
  have hεhalf : ε ≤ 1 / 2 := half_pow_two_pow_le_half k
  have hε0 : 0 < ε := by positivity
  have hD0 : 0 ≤ D := C.interfaceICrit_swapDefect4D.hA_nonneg β N
  have hD80 : D ≤ 1 / 80 := by linarith
  have hlog : D < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hexact := ymExpect4D_axis_slabSum_cluster_exact G C hβ N μ hlog p hs₁ hs₂ d g' hL hg'
    h₁ h₂
  set η : ℝ := Real.exp D - 1 with hη
  have hη0 : 0 ≤ η := by
    have := Real.add_one_le_exp D
    linarith
  have hη2 : η ≤ 2 * D := by
    have h2 : 1 - D ≤ Real.exp (-D) := by
      have := Real.add_one_le_exp (-D)
      linarith
    have h3 : Real.exp D * Real.exp (-D) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : Real.exp D * (1 - D) ≤ 1 := by
      calc Real.exp D * (1 - D) ≤ Real.exp D * Real.exp (-D) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos D).le
        _ = 1 := h3
    have hpos := Real.exp_pos D
    nlinarith
  have hηε20 : η ≤ ε / 20 := by linarith
  have hηε : η ≤ ε := by linarith
  have hη1 : η ≤ 1 := by linarith
  set r : ℝ := ((d + 1 : ℕ) : ℝ) / (N : ℝ) with hr
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hNR.le
  have hterm1 : η ^ r ≤ (1 / 2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / (64 * (N₀ : ℝ))) := by
    have h1 : η ^ r ≤ ε ^ r := Real.rpow_le_rpow hη0 hηε hr0
    have h2 : ε ^ r = (1 / 2 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * r) := by
      rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hhiR : (N : ℝ) ≤ 64 * (((2 ^ k : ℕ) : ℝ) * (N₀ : ℝ)) := by
      exact_mod_cast hhi.le
    have hd0 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hexp : ((d + 1 : ℕ) : ℝ) / (64 * (N₀ : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) * r := by
      rw [hr, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hNR]
      nlinarith [mul_le_mul_of_nonneg_left hhiR hd0]
    have h3 : (1 / 2 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * r) ≤
        (1 / 2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / (64 * (N₀ : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
    calc η ^ r ≤ ε ^ r := h1
      _ = (1 / 2 : ℝ) ^ (((2 ^ k : ℕ) : ℝ) * r) := h2
      _ ≤ _ := h3
  have hq1 : 1 ≤ (g' + 1) / N := (Nat.le_div_iff_mul_le hNpos).mpr (by omega)
  have hpow_le : η ^ ((g' + 1) / N) ≤ η := by
    calc η ^ ((g' + 1) / N) ≤ η ^ 1 := pow_le_pow_of_le_one hη0 hη1 hq1
      _ = η := pow_one η
  have hsum : η ^ r + 6 * η ^ ((g' + 1) / N) ≤
      (1 / 2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / (64 * (N₀ : ℝ))) + (3 / 10) * ε := by
    linarith
  have hW : 0 ≤ W₁ * W₂ := mul_nonneg h₁.weight_nonneg h₂.weight_nonneg
  calc _ ≤ W₁ * W₂ * (η ^ r + 6 * η ^ ((g' + 1) / N)) := hexact
    _ ≤ W₁ * W₂ * ((1 / 2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / (64 * (N₀ : ℝ))) + (3 / 10) * ε) :=
        mul_le_mul_of_nonneg_left hsum hW

/-- **`OCB4`.** The defect at every side from thirty-two cold sides on, as a real power of one
half. -/
theorem forty_mul_swapDefect4D_le_half_rpow {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    {N : ℕ} (hN : 32 * N₀ ≤ N) :
    40 * swapDefect4D G C.wilsonPlaq β N ≤ (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) := by
  have h32 : 0 < 32 * N₀ := by omega
  have hx1 : 1 ≤ N / (32 * N₀) := (Nat.le_div_iff_mul_le h32).mpr (by omega)
  have hk1 : 2 ^ Nat.log 2 (N / (32 * N₀)) ≤ N / (32 * N₀) :=
    Nat.pow_log_le_self 2 (by omega)
  have hk2 : N / (32 * N₀) < 2 ^ (Nat.log 2 (N / (32 * N₀)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hlo : 32 * (2 ^ Nat.log 2 (N / (32 * N₀)) * N₀) ≤ N := by
    calc 32 * (2 ^ Nat.log 2 (N / (32 * N₀)) * N₀)
        = 2 ^ Nat.log 2 (N / (32 * N₀)) * (32 * N₀) := by ring
      _ ≤ N / (32 * N₀) * (32 * N₀) := Nat.mul_le_mul_right _ hk1
      _ ≤ N := Nat.div_mul_le_self N (32 * N₀)
  have hhi : N < 64 * (2 ^ Nat.log 2 (N / (32 * N₀)) * N₀) := by
    have h1 : N < 32 * N₀ * (N / (32 * N₀) + 1) := Nat.lt_mul_div_succ N h32
    calc N < 32 * N₀ * (N / (32 * N₀) + 1) := h1
      _ ≤ 32 * N₀ * 2 ^ (Nat.log 2 (N / (32 * N₀)) + 1) := Nat.mul_le_mul_left _ hk2
      _ = 64 * (2 ^ Nat.log 2 (N / (32 * N₀)) * N₀) := by ring
  have h40 := forty_mul_swapDefect4D_le_of_far C β hN₀ hcold (Nat.log 2 (N / (32 * N₀))) hlo
  have hN0R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hexp : (N : ℝ) / (64 * (N₀ : ℝ)) ≤ ((2 ^ Nat.log 2 (N / (32 * N₀)) : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have e : ((2 ^ Nat.log 2 (N / (32 * N₀)) : ℕ) : ℝ) * (64 * (N₀ : ℝ)) =
        ((64 * (2 ^ Nat.log 2 (N / (32 * N₀)) * N₀) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    exact_mod_cast hhi.le
  have hpow : (1 / 2 : ℝ) ^ (2 ^ Nat.log 2 (N / (32 * N₀))) ≤
      (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  linarith

theorem exp_sub_one_le_two_mul {D : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 1 / 40) :
    Real.exp D - 1 ≤ 2 * D := by
  have h2 : 1 - D ≤ Real.exp (-D) := by
    have := Real.add_one_le_exp (-D)
    linarith
  have h3 : Real.exp D * Real.exp (-D) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp D * (1 - D) ≤ 1 := by
    calc Real.exp D * (1 - D) ≤ Real.exp D * Real.exp (-D) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos D).le
      _ = 1 := h3
  by_contra hcon
  have hcon2 : 2 * D < Real.exp D - 1 := lt_of_not_ge hcon
  have hpos : 0 < (Real.exp D - 1 - 2 * D) * (1 - D) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ 1 - 2 * D)]

/-- The arithmetic of the variance form: a rate and a remainder read at the defect of the torus
are at most the rate and the remainder read at the cold side. -/
theorem variance_step_bound {η q V S K X : ℝ} {N j g' N₀ : ℕ} (hNpos : 0 < N) (hN₀ : 0 < N₀)
    (hη0 : 0 ≤ η) (hq : q = (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ)))) (hηq20 : η ≤ q / 20)
    (hS0 : 0 ≤ S) (hSK : S ≤ K) (hg' : N ≤ g' + 1)
    (h : X ≤ η ^ ((j : ℝ) / (N : ℝ)) * V + 12 * S ^ 2 * η ^ ((g' + 1) / N)) :
    X ≤ (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) * max V 0 + (3 / 5) * K ^ 2 * q := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN0R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hNne : (N : ℝ) ≠ 0 := hNR.ne'
  have hN0ne : (N₀ : ℝ) ≠ 0 := hN0R.ne'
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q ≤ 1 := by
    rw [hq]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hηq : η ≤ q := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNR.le
  have hrate : η ^ ((j : ℝ) / (N : ℝ)) ≤ (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) := by
    have h1 : η ^ ((j : ℝ) / (N : ℝ)) ≤ q ^ ((j : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow hη0 hηq hr0
    have h2 : q ^ ((j : ℝ) / (N : ℝ)) = (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) := by
      rw [hq, ← Real.rpow_mul (by norm_num)]
      congr 1
      field_simp
    linarith
  have hpow0 : 0 ≤ η ^ ((j : ℝ) / (N : ℝ)) := Real.rpow_nonneg hη0 _
  have hterm1 : η ^ ((j : ℝ) / (N : ℝ)) * V ≤
      (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) * max V 0 :=
    calc η ^ ((j : ℝ) / (N : ℝ)) * V ≤ η ^ ((j : ℝ) / (N : ℝ)) * max V 0 :=
          mul_le_mul_of_nonneg_left (le_max_left V 0) hpow0
      _ ≤ (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) * max V 0 :=
          mul_le_mul_of_nonneg_right hrate (le_max_right V 0)
  have hq1' : 1 ≤ (g' + 1) / N := (Nat.le_div_iff_mul_le hNpos).mpr (by omega)
  have hpow_le : η ^ ((g' + 1) / N) ≤ η := by
    calc η ^ ((g' + 1) / N) ≤ η ^ 1 := pow_le_pow_of_le_one hη0 hη1 hq1'
      _ = η := pow_one η
  have hsq : S ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hS0 hSK 2
  have hterm2 : 12 * S ^ 2 * η ^ ((g' + 1) / N) ≤ (3 / 5) * K ^ 2 * q := by
    have h1 : 12 * S ^ 2 * η ^ ((g' + 1) / N) ≤ 12 * K ^ 2 * (q / 20) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (hpow_le.trans hηq20)
        (pow_nonneg hη0 _) (by positivity)
    linarith
  linarith

/-- **`OCB5`.** ONE COLD BOX, EVERY LARGER TORUS, THE VARIANCE FORM.  For a polynomial of a time
window that starts at the slice `k₀' + 1`: its reflected pair at the shift `j` against its
reflected pair at the shift `0`, at the rate of the cold side, with a remainder that tends to
zero with the side of the torus. -/
theorem winPoly_variance_cluster_of_one_cold_box {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80)
    (N : ℕ) [NeZero N] (hfar : 32 * N₀ ≤ N) {k₀' w : ℕ} {K : ℝ}
    {F : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (hF : IsWinPoly G C.rep β (k₀' + 1) w K F) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * N) (hg' : N ≤ g' + 1) :
    |ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) F ^ 2| ≤
      (1 / 2 : ℝ) ^ ((j : ℝ) / (64 * (N₀ : ℝ))) *
          max (ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N))
              (fun U ↦ F (reflLinkConfig0 U) * F U) -
            ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) F ^ 2) 0 +
        (3 / 5) * K ^ 2 * (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) := by
  have hNpos : 0 < N := NeZero.pos N
  have h40 : 40 * swapDefect4D G C.wilsonPlaq β N ≤
      (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) :=
    forty_mul_swapDefect4D_le_half_rpow C β hN₀ hcold hfar
  have hq1 : (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hD0 : 0 ≤ swapDefect4D G C.wilsonPlaq β N :=
    C.interfaceICrit_swapDefect4D.hA_nonneg β N
  have hD40 : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 40 := by linarith
  have hlog : swapDefect4D G C.wilsonPlaq β N < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hdef : exactAxis0Defect G C.rep β N (fun _ : Fin 3 ↦ 2 * N) =
      swapDefect4D G C.wilsonPlaq β N :=
    (swapDefect4D_eq_exactAxis0Defect_cube C hβ N).symm
  have hA : exactAxis0Defect G C.rep β N (fun _ : Fin 3 ↦ 2 * N) < Real.log 2 := by
    rw [hdef]
    exact hlog
  have hη0 : 0 ≤ Real.exp (swapDefect4D G C.wilsonPlaq β N) - 1 := by
    have := Real.add_one_le_exp (swapDefect4D G C.wilsonPlaq β N)
    linarith
  have hη2 := exp_sub_one_le_two_mul hD0 hD40
  have hηq20 : Real.exp (swapDefect4D G C.wilsonPlaq β N) - 1 ≤
      (1 / 2 : ℝ) ^ ((N : ℝ) / (64 * (N₀ : ℝ))) / 20 := by linarith
  obtain ⟨ι, _, sl, a, hw, hS, hFU⟩ := hF
  have hFfun : F = fun U ↦ slabPoly G C.rep β sl a (shift0Conf ((k₀' + 1 : ℕ) : ℤ) U) :=
    funext hFU
  have hmean : ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) F =
      ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N))
        (slabPoly G C.rep β sl a) := by
    rw [hFfun]
    exact ymExpect4D_shift0Conf G (charPlaq G C.rep) β _ _ (slabPoly G C.rep β sl a)
  have hpair : ∀ i : ℕ,
      ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) (fun U ↦
          F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
        ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) (fun U ↦
          slabPoly G C.rep β sl a (reflLinkConfig0 U) *
            slabPoly G C.rep β sl a (shift0Conf ((2 * (k₀' + 1) + i : ℕ) : ℤ) U)) := by
    intro i
    have hfun : (fun U : Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G ↦
        F (reflLinkConfig0 U) * F (shift0Conf (i : ℤ) U)) =
        fun U ↦ slabPoly G C.rep β sl a
            (shift0Conf ((k₀' + 1 : ℕ) : ℤ) (reflLinkConfig0 U)) *
          slabPoly G C.rep β sl a
            (shift0Conf ((k₀' + 1 : ℕ) : ℤ) (shift0Conf (i : ℤ) U)) := by
      funext U
      rw [hFU, hFU]
    rw [hfun]
    exact ymExpect4D_pair_at G (charPlaq G C.rep) β _ (slabPoly G C.rep β sl a) (k₀' + 1) i
  have hpair0 : ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N))
        (fun U ↦ F (reflLinkConfig0 U) * F U) =
      ymExpect4D G (charPlaq G C.rep) β (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) (fun U ↦
        slabPoly G C.rep β sl a (reflLinkConfig0 U) *
          slabPoly G C.rep β sl a (shift0Conf ((2 * (k₀' + 1) : ℕ) : ℤ) U)) := by
    have h0 := hpair 0
    have hfun0 : (fun U : Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G ↦
        F (reflLinkConfig0 U) * F (shift0Conf ((0 : ℕ) : ℤ) U)) =
        fun U ↦ F (reflLinkConfig0 U) * F U := by
      funext U
      rw [Nat.cast_zero, shift0Conf_zero]
    rw [hfun0, Nat.add_zero] at h0
    exact h0
  have hcl := wilson_slabPoly_variance_cluster G C.rep hβ N hA sl a w hw
    (2 * k₀' + 1) j g' hL hg'
  have e1 : 2 * k₀' + 1 + j + 1 = 2 * (k₀' + 1) + j := by ring
  have e2 : 2 * k₀' + 1 + 1 = 2 * (k₀' + 1) := by ring
  rw [e1, e2, hdef] at hcl
  rw [hpair j, hpair0, hmean]
  have hS0 : 0 ≤ ∑ i, |a i| * slabC β d (sl i).1 (sl i).2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (slabC_nonneg hβ d _ _)
  exact variance_step_bound hNpos hN₀ hη0 rfl hηq20 hS0 hS hg' hcl

end Aperanton.OneColdBoxClusteringRate4D
