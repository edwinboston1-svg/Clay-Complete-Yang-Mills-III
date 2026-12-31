/-
  Aperanton/HilbertSchmidtWeightedSlabAndBandWeld4D.lean -- THE SLOPE BOUND OF THE SWAP DEFECT FOR
  ANY REAL WEIGHTS ON A PILE OF CONSECUTIVE LAYERS (THE SLAB FORM IS THE WEIGHTS ALL EQUAL), AND
  THE WALK FROM THAT BOUND ON BOUNDED COUPLING RANGES (WS1 TO WS5).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DL (staked before this module, commit b7f8253b99).  2026-12-05.

  `s = charPlaq G R`; the side is `2N`, the slice `slice4 N`.  THE PILE: for `q : ℕ` the index
  `Fin q × (Link3D ⊕ Plaquette3D)`; the slab `shiftSlab q (i, x)` has `q + 1` steps and carries
  the one plaquette variable of the layer index `x` at the step `i`.  THE WEIGHTS: any
  `α : Fin q → ℝ`; the coefficient of `(i, x)` is `α i`.

    WS1 `meanWord_shiftSlab`: the word of `shiftSlab q (i, x)` followed by `m` empty steps is the
        word of length `q + 1 + m` with its one step at the time `i`; `shiftSlab_length`.
    WS3 `meanE_shiftSlab`: `meanE(n; pile, α) = (Σ α) · meanE(n; one layer)` for `β ≥ 0`,
        `m + (q + 1) = n`, `s + 2 = n`.
    WS4 `sq_sum_mul_defectSlope_le`: for `β > 0` and `b + (q + 1) + c = N`,
        `((Σ α) · β · defectSlope s β (2N))^2 ≤ (4N)^2 (exp(swapDefect4D G s β (2N)) - 1)
           (pairE(2N; pile, α; 2b, 2c) - meanE(2N; pile, α)^2)`.
    WS4' `sq_card_mul_defectSlope_le_slab`: the weights all `1` (the slab form).
    WS5 `unboundedCold_of_weighted_pile_covariance_on_bands`: a sufficient form on bounded
        coupling ranges, from WS4 and the library's
        `unboundedCold_iff_compact_ceiling_divergent_slopes`.

  WHAT THIS IS NOT.  WS4 bounds the slope by a covariance; it does not bound a covariance.
  WS5 is conditional on its hypothesis, which nothing here proves.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.PlaquetteWordTrace4D
open Aperanton.WilsonSlabCluster4D Aperanton.WordVarianceCluster4D
open Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.ExactAxis0DefectFeynmanHellmannAndTwoLoopRung4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

noncomputable section

/-! ## Part 0. Facts about real numbers and lists -/

/-- The algebra of WS4. -/
lemma wslope_sq_real {β s E1 E2 m1 m2 p c1 c2 n pref eD dd A : ℝ}
    (hs : s = 2 * E1 - E2) (h1 : β * E1 = 2 * n * m1 - β * dd * c1)
    (h2 : β * E2 = 2 * (2 * n) * m2 - β * dd * c2) (hc : c2 = 2 * c1)
    (hHS : (A * m2 - A * m1) ^ 2 ≤ pref * (p - (A * m1) ^ 2)) (hcov : (A * m1) ^ 2 ≤ p)
    (hp : pref ≤ eD) :
    (A * (β * s)) ^ 2 ≤ (4 * n) ^ 2 * eD * (p - (A * m1) ^ 2) := by
  have hbs : β * s = -(4 * n) * (m2 - m1) := by
    rw [hs]
    have e : β * (2 * E1 - E2) = 2 * (β * E1) - β * E2 := by ring
    rw [e, h1, h2, hc]
    ring
  rw [hbs]
  have hcov' : 0 ≤ p - (A * m1) ^ 2 := sub_nonneg.mpr hcov
  calc (A * (-(4 * n) * (m2 - m1))) ^ 2 = (4 * n) ^ 2 * (A * m2 - A * m1) ^ 2 := by ring
    _ ≤ (4 * n) ^ 2 * (pref * (p - (A * m1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hHS (sq_nonneg _)
    _ ≤ (4 * n) ^ 2 * (eD * (p - (A * m1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hcov') (sq_nonneg _)
    _ = (4 * n) ^ 2 * eD * (p - (A * m1) ^ 2) := by ring

/-- Two runs of zeros, joined. -/
lemma replicate_zero_append {γ : Type*} [Zero γ] (a m : ℕ) :
    List.replicate a (0 : γ) ++ List.replicate m 0 = List.replicate (a + m) 0 := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.add_right_comm]
    change (0 : γ) :: (List.replicate a 0 ++ List.replicate m 0) = 0 :: List.replicate (a + m) 0
    rw [ih]

/-! ## Part 1. A layer moved up inside a pile (WS1) -/

/-- An empty step put before a slab. -/
def padL {Ms : Fin 3 → ℕ} (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  ((0, sl.2) :: sl.1, 0)

/-- An empty step put after a slab. -/
def padR {Ms : Fin 3 → ℕ} (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  (sl.1 ++ [(0, 0)], sl.2)

lemma slabWord_padL {Ms : Fin 3 → ℕ} (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    slabWord (padL sl).1 (padL sl).2 = 0 :: slabWord sl.1 sl.2 := rfl

lemma slabWord_snoc {Ms : Fin 3 → ℕ} (l : SlabTail Ms) (o : Plaquette3D Ms → ℕ) :
    slabWord (l ++ [(0, 0)]) o = slabWord l o ++ [0] := by
  induction l generalizing o with
  | nil => rfl
  | cons p l ih =>
    change (o, p.1) :: slabWord (l ++ [(0, 0)]) p.2 = ((o, p.1) :: slabWord l p.2) ++ [0]
    rw [ih]
    rfl

lemma slabWord_padR {Ms : Fin 3 → ℕ} (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    slabWord (padR sl).1 (padR sl).2 = slabWord sl.1 sl.2 ++ [0] :=
  slabWord_snoc sl.1 sl.2

lemma slabWord_padL_iterate {Ms : Fin 3 → ℕ} (k : ℕ)
    (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    slabWord (padL^[k] sl).1 (padL^[k] sl).2 = List.replicate k 0 ++ slabWord sl.1 sl.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', slabWord_padL, ih]
    rfl

lemma slabWord_padR_iterate {Ms : Fin 3 → ℕ} (k : ℕ)
    (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    slabWord (padR^[k] sl).1 (padR^[k] sl).2 = slabWord sl.1 sl.2 ++ List.replicate k 0 := by
  induction k generalizing sl with
  | zero => exact (List.append_nil _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (padR sl), slabWord_padR, List.append_assoc]
    rfl

lemma padL_iterate_length {Ms : Fin 3 → ℕ} (k : ℕ) (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    (padL^[k] sl).1.length = sl.1.length + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (padL^[k] sl).1.length + 1 = sl.1.length + (k + 1)
    rw [ih]
    rfl

lemma padR_iterate_length {Ms : Fin 3 → ℕ} (k : ℕ) (sl : SlabTail Ms × (Plaquette3D Ms → ℕ)) :
    (padR^[k] sl).1.length = sl.1.length + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((padR^[k] sl).1 ++ [(0, 0)]).length = sl.1.length + (k + 1)
    rw [List.length_append, ih]
    rfl

/-- The layer of the index `p.2`, moved `p.1` steps up inside a pile of `q + 1` steps. -/
def shiftSlab {Ms : Fin 3 → ℕ} (q : ℕ) (p : Fin q × (Link3D Ms ⊕ Plaquette3D Ms)) :
    SlabTail Ms × (Plaquette3D Ms → ℕ) :=
  padR^[q - 1 - (p.1 : ℕ)] (padL^[(p.1 : ℕ)] (layerSlab p.2))

lemma shiftSlab_length {Ms : Fin 3 → ℕ} (q : ℕ) (p : Fin q × (Link3D Ms ⊕ Plaquette3D Ms)) :
    (shiftSlab q p).1.length = q := by
  unfold shiftSlab
  rw [padR_iterate_length, padL_iterate_length, layerSlab_length]
  have := p.1.isLt
  omega

/-- **WS1.** The word of a moved layer followed by empty steps is the word with one step. -/
lemma meanWord_shiftSlab {Ms : Fin 3 → ℕ} (q : ℕ) (i : Fin q)
    (x : Link3D Ms ⊕ Plaquette3D Ms) (m : ℕ) :
    meanWord (shiftSlab q) (i, x) m = stepAt (q + 1 + m) (i : ℕ) (oneStep x) := by
  have hl : slabWord (layerSlab x).1 (layerSlab x).2 = [oneStep x, 0] := by
    rcases x with e | f <;> rfl
  have hk : q + 1 + m - 1 - (i : ℕ) = (q - 1 - (i : ℕ) + m) + 1 := by
    have := i.isLt
    omega
  change slabWord (padR^[q - 1 - (i : ℕ)] (padL^[(i : ℕ)] (layerSlab x))).1
        (padR^[q - 1 - (i : ℕ)] (padL^[(i : ℕ)] (layerSlab x))).2 ++ List.replicate m 0 =
      List.replicate (i : ℕ) 0 ++ oneStep x :: List.replicate (q + 1 + m - 1 - (i : ℕ)) 0
  rw [slabWord_padR_iterate, slabWord_padL_iterate, hl, hk]
  simp only [List.append_assoc]
  congr 1
  rw [replicate_zero_append]
  rfl

/-! ## Part 2. The mean of a weighted pile (WS3) -/

/-- **WS3.** On a torus the mean of a weighted pile of layers is the sum of the weights times
the mean of one layer. -/
theorem meanE_shiftSlab (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (q : ℕ) (α : Fin q → ℝ) (m s n : ℕ) [NeZero n]
    (hm : m + (q + 1) = n) (hs : s + 2 = n) :
    meanE G R β n Ms (shiftSlab q) (fun p ↦ α p.1) m =
      (∑ i, α i) * meanE G R β n Ms layerSlab (fun _ ↦ 1) s := by
  unfold meanE
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have e1 : q + 1 + m = n := by omega
  have hi : (i : ℕ) < n := by
    have := i.isLt
    omega
  change α i * _ = α i * (1 * _)
  rw [one_mul, meanWord_shiftSlab q i x m, meanWord_layerSlab x s, e1, hs,
    expect_stepAt_time G R hβ Ms n (i : ℕ) hi (oneStep x)]

/-! ## Part 3. The slope of the swap defect for a weighted pile (WS4) and the slab form -/

/-- **WS4.** For `β > 0`, a side `2N`, any real weights `α` on a pile of `q` layers and gaps
`b + (q + 1) + c = N`: the square of the sum of the weights times `β` times the slope of the
swap defect is at most `(4N)^2 (exp(defect) - 1)` times the reflected covariance of the weighted
pile on the circle `2N`. -/
theorem sq_sum_mul_defectSlope_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))]
    (q : ℕ) (α : Fin q → ℝ) (b c : ℕ) (hN : b + (q + 1) + c = N) :
    ((∑ i, α i) * (β * defectSlope (charPlaq G R) β (2 * N))) ^ 2 ≤
      (4 * (N : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) *
        (pairE G R β (2 * N) (slice4 N) (shiftSlab q) (fun p ↦ α p.1) (2 * b) (2 * c) -
          meanE G R β (2 * N) (slice4 N) (shiftSlab q) (fun p ↦ α p.1)
            ((q + 1) + 2 * b + 2 * c) ^ 2) := by
  have hL : 2 * (b + (q + 1) + c) = 2 * N := by omega
  have hslope : defectSlope (charPlaq G R) β (2 * N) =
      2 * ymExpect4D G (charPlaq G R) β (cons4 (2 * N) (slice4 N)) (plaqSum (charPlaq G R)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * (2 * N)) (slice4 N))
          (plaqSum (charPlaq G R)) := by
    have h1 := hasDerivAt_swapDefect4D (G := G) (continuous_charPlaq G R) hβ
      (NeZero.pos (2 * N))
    have h2 := (hasDerivAt_exactAxis0Defect_and_meanPlaq_diff G R β (2 * N) (slice4 N)).1
    have hev : (fun x : ℝ ↦ swapDefect4D G (charPlaq G R) x (2 * N)) =ᶠ[𝓝 β]
        fun x : ℝ ↦ exactAxis0Defect G R x (2 * N) (slice4 N) := by
      filter_upwards [Ioi_mem_nhds hβ] with x hx
      exact (kernel_box_facts G R (le_of_lt hx) N).1
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hHS := wilson_hilbertSchmidt_shift G R hβ.le (slice4 N) (shiftSlab q)
    (fun p ↦ α p.1) q (shiftSlab_length q) b c (2 * N) hL
  have hcov := wilson_reflected_cov_nonneg G R hβ.le (slice4 N) (shiftSlab q)
    (fun p ↦ α p.1) q (shiftSlab_length q) b c (2 * N) hL
  have hpref := purity_factor_le_exp G R hβ.le (slice4 N) N (2 * N) rfl
  rw [← (kernel_box_facts G R hβ.le N).1] at hpref
  have hM1 := meanE_shiftSlab G R hβ.le (slice4 N) q α ((q + 1) + 2 * b + 2 * c)
    (2 * q + 2 * b + 2 * c) (2 * N) (by omega) (by omega)
  have hM2 := meanE_shiftSlab G R hβ.le (slice4 N) q α (3 * (q + 1) + 4 * b + 4 * c)
    (4 * q + 2 + 4 * b + 4 * c) (2 * (2 * N)) (by omega) (by omega)
  have hE1 := mul_expect_plaqSum_eq_layer G R hβ.le (slice4 N) (2 * q + 2 * b + 2 * c)
    (2 * N) (by omega)
  have hE2 := mul_expect_plaqSum_eq_layer G R hβ.le (slice4 N) (4 * q + 2 + 4 * b + 4 * c)
    (2 * (2 * N)) (by omega)
  have hcard := card_plaquette_time_mul 2 (2 * N) (slice4 N)
  rw [hM1, hM2] at hHS
  rw [hM1] at hcov ⊢
  refine wslope_sq_real (dd := (d : ℝ) + 1)
    (c1 := (Fintype.card (Plaquette4D (cons4 (2 * N) (slice4 N))) : ℝ))
    (c2 := (Fintype.card (Plaquette4D (cons4 (2 * (2 * N)) (slice4 N))) : ℝ))
    hslope ?_ ?_ ?_ hHS hcov hpref
  · rw [hE1, Nat.cast_mul, Nat.cast_ofNat]
  · rw [hE2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  · rw [hcard, Nat.cast_ofNat]

/-- **WS4'.** The slab form: the weights all `1` on a pile of `q` whole layers. -/
theorem sq_card_mul_defectSlope_le_slab (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] [NeZero (3 * (2 * N))]
    (q b c : ℕ) (hN : b + (q + 1) + c = N) :
    ((q : ℝ) * (β * defectSlope (charPlaq G R) β (2 * N))) ^ 2 ≤
      (4 * (N : ℝ)) ^ 2 * (Real.exp (swapDefect4D G (charPlaq G R) β (2 * N)) - 1) *
        (pairE G R β (2 * N) (slice4 N) (shiftSlab q) (fun _ ↦ 1) (2 * b) (2 * c) -
          meanE G R β (2 * N) (slice4 N) (shiftSlab q) (fun _ ↦ 1)
            ((q + 1) + 2 * b + 2 * c) ^ 2) := by
  have h := sq_sum_mul_defectSlope_le G R hβ N q (fun _ ↦ 1) b c hN
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact h

/-! ## Part 4. The walk on bounded coupling ranges (WS5) -/

/-- **WS5.** A sufficient form: the walk from a bound of the reflected covariance of some
weighted pile, asked on bounded coupling ranges and at a set of scales whose reciprocal bounds
have a divergent sum. -/
theorem unboundedCold_of_weighted_pile_covariance_on_bands (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hband : ∀ {B : ℝ}, 0 < B →
      ∃ (J : Set ℕ) (K : ℕ → ℝ),
        (∀ k ∈ J, 0 < K k) ∧
        (∀ k ∈ J, ∀ [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
          lastColdOf G L₀ (2 ^ k * (2 * M)) ≤ β → β ≤ B →
          swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * (2 * M)) ≤ 1 / 75 →
          ∃ (q : ℕ) (α : Fin q → ℝ) (b c : ℕ),
            ∑ i, α i = 1 ∧ b + (q + 1) + c = 2 ^ k * M ∧
            pairE G L₀.carrier.rep β (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) (shiftSlab q)
                (fun p ↦ α p.1) (2 * b) (2 * c) -
              meanE G L₀.carrier.rep β (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) (shiftSlab q)
                (fun p ↦ α p.1) ((q + 1) + 2 * b + 2 * c) ^ 2 ≤
              37 / 8 * (β * K k / ((2 ^ k * M : ℕ) : ℝ)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) := by
  rw [unboundedCold_iff_compact_ceiling_divergent_slopes G L₀ (Nat.mul_pos two_pos hM)]
  intro B hB
  obtain ⟨J, K, hK, hcov, hdiv⟩ := hband hB
  refine ⟨J, K, hK, fun k hk β hlast hhi h75 ↦ ?_, hdiv⟩
  have hNk : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have h2Nk : 0 < 2 ^ k * (2 * M) :=
    Nat.mul_pos (pow_pos two_pos k) (Nat.mul_pos two_pos hM)
  have hβ : 0 < β := lt_of_lt_of_le (lastColdOf_pos G L₀ h2Nk) hlast
  have i1 : NeZero (2 ^ k * M) := ⟨hNk.ne'⟩
  have i2 : NeZero (2 * (2 ^ k * M)) := ⟨mul_ne_zero two_ne_zero hNk.ne'⟩
  have i3 : NeZero (2 * (2 * (2 ^ k * M))) :=
    ⟨mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hNk.ne')⟩
  have i4 : NeZero (3 * (2 * (2 ^ k * M))) :=
    ⟨mul_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hNk.ne')⟩
  obtain ⟨q, α, b, c, hsum, hbc, hbound⟩ := hcov k hk β hlast hhi h75
  have hside : 2 ^ k * (2 * M) = 2 * (2 ^ k * M) := by ring
  have hplaq : L₀.carrier.wilsonPlaq = charPlaq G L₀.carrier.rep := rfl
  rw [hside, hplaq] at h75 ⊢
  have hS := sq_sum_mul_defectSlope_le G L₀.carrier.rep hβ (2 ^ k * M) q α b c hbc
  rw [hsum, one_mul] at hS
  have hc0 := wilson_reflected_cov_nonneg G L₀.carrier.rep hβ.le (slice4 (2 ^ k * M))
    (shiftSlab q) (fun p ↦ α p.1) q (shiftSlab_length q) b c (2 * (2 ^ k * M)) (by omega)
  have heD : Real.exp (swapDefect4D G (charPlaq G L₀.carrier.rep) β (2 * (2 ^ k * M))) - 1 ≤
      1 / 74 :=
    (sub_le_sub_right (Real.exp_le_exp.mpr h75) 1).trans exp_one_div_seventyFive_sub_one_le
  have hb1 : pairE G L₀.carrier.rep β (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) (shiftSlab q)
        (fun p ↦ α p.1) (2 * b) (2 * c) -
      meanE G L₀.carrier.rep β (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) (shiftSlab q)
        (fun p ↦ α p.1) ((q + 1) + 2 * b + 2 * c) ^ 2 ≤
      37 / 8 * (β * K k * 1 / ((2 ^ k * M : ℕ) : ℝ)) ^ 2 := by
    rw [mul_one]
    exact hbound
  have h := slope_le_of_cov_real hβ (Nat.cast_pos.mpr hNk) (hK k hk).le
    (zero_le_one : (0 : ℝ) ≤ 1) hS (sub_nonneg.mpr hc0) heD hb1
  rw [mul_one] at h
  exact h

end

end Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D
