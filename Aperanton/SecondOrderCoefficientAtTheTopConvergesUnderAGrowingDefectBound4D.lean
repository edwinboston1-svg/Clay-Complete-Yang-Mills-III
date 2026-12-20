/-
  Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D
  The second-order coefficient of the operator at the top of the Gaussian tower converges as
  the bottom level is taken finer when the one-step defect of root 1517 grows more slowly
  than the maps contract: the three orders of the defect at the level J at most β g^J, the
  zero-amplitude parts of the two maps bounded by ρ₁ and ρ₂, and ρ₁ ρ₂ g < 1. And the defect
  itself, with the cancellation inside the difference: the lack of normalisation of the pair
  of maps read through one propagator, plus the lack of intertwining of the two operators
  read between the two propagators.
-/
import Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

set_option linter.style.header false

/-!
# The second-order coefficient at the top converges under a growing bound of the defect

## What it binds
Root 1517's tower (`descend`, `push`, `topC`, `topCd`, `stepDefect`,
`inv_descend_succ_sub`); root 1518's `LevelNorm`, weighted bound `jn`, `jn_sandwich_le`,
`topInv`, `norm_entry_le`, `floor_topInv`, `tendsto_reForm`,
`tendsto_logDetJet2_of_components`, `exists_tendsto_of_norm_succ_sub_le`, `logDetJet2_inv`;
root 1509's `PosRe`, `isUnit_det_of_c0`, `det_ne_zero_of_posRe`.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step asks, in item 3 of its next
proofs, a bound of the one-step propagator defect of root 1517 uniform in the level, and, if
a uniform defect bound fails, the summability of the composed increments. Root 1518's
`tendsto_logDetJet2_top_of_bounds` takes in its fields `hD0`, `hD1`, `hD2` one bound `β` of
the three orders of the defect at every level.

The three orders were measured in floating point on root 1247's instrument with the centred
block map of the library, for one block step from the side `2M` to the side `M`, the fine
side at half the amplitude of the coarse side, charged family, lowest momentum triple
(`hand_20261210b/centered_1219/defect`; the transcription agrees with the earlier program of
the instrument to `5e-14` and satisfies the gauge identity of the centred map to `8e-13`).
At the sides 4, 8, 12, 16, 24, 32 the operator norm of the zero order is 0.119, 0.175, 0.196,
0.205, 0.217, 0.221; that of the first order divided by `M²` is 0.0686, 0.0648, 0.0637,
0.0633, 0.0630, 0.0628; that of the second order divided by `M³` is 0.121, 0.080, 0.0734,
0.0706, 0.0676, 0.0661. In the amplitude of the top level the first and second orders grow
by the factor 2 at every level. (With the background sampled half a site further on every
level the same two quotients by `M` and `M²` read 0.146 and 0.2615 at the side 32: the growth
comes from the quarter of a coarse spacing between the middle of a block and the site where
the coarse instrument samples the background.)

This module holds the conclusion of root 1518 from the bound `β g^J`:
`tendsto_logDetJet2_top_of_growing_bounds`, under `ρ₁ ρ₂ g < 1`. With the contraction of the
centred map at zero amplitude, `ρ₁ ρ₂ = 17/36` for the maps normalised by `1/√8` (the
library's `sum_normSq_centredP_c0_le`), and `g = 2`, the product is `17/18`.

`stepDefect_eq` writes the defect so that the two cancellations are inside the difference:
for every jet `c`,
`D_J = b_J⁻¹ − G_J⁻¹ (1 − c Q Qd) − G_J⁻¹ (c Q G_{J+1} − G_J Q) G_{J+1}⁻¹ Qd`.
With `c = 4` and the normalised centred map the first bracket vanishes on the constants at
zero amplitude (`Q Qd = 1/4` there) and the second is the difference of the coarse operator
after the map and four times the fine operator before it.

## What it defines and proves
* `DG1` (`sandwich_sub_inv`, `stepDefect_eq`). The defect as a lack of normalisation and a
  lack of intertwining.
* `DG2` (`jn_topInv_succ_sub_le_growing`). The increment of the top propagator is at most
  `B (r g)^J`.
* `DG3` (`tendsto_logDetJet2_top_growing`). THE SECOND-ORDER COEFFICIENT AT THE TOP CONVERGES
  when `r g < 1`.
* `DG4` (`exists_weight_growing`, `tendsto_logDetJet2_top_of_growing_bounds`). The same from
  bounds order by order.

## From which hypotheses
`DG1`: the determinants are units (`sandwich_sub_inv`); a form of positive real part at zero
amplitude of every `G k` (`stepDefect_eq`). `DG2` to `DG4`: as named in each; with `g = 1`
they are root 1518's statements.

## The constants at the values their hypotheses force
`ρ₁ ρ₂ g = 17/18 = 0.944` at `ρ₁ ρ₂ = 17/36`, `g = 2`. A growth of the defect by the factor
`36/17 = 2.118` or more at every level is outside the hypothesis.
-/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D

namespace Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D

/-! ## DG1. The defect as a lack of normalisation and a lack of intertwining -/

/-- `DG1` (`sandwich_sub_inv`). For invertible square matrices `G`, `G'` over a commutative
ring, maps `Q`, `Qd` between their index sets and a scalar `c`:
`Q G'⁻¹ Qd − G⁻¹ = −G⁻¹ (1 − c Q Qd) − G⁻¹ (c Q G' − G Q) G'⁻¹ Qd`. -/
theorem sandwich_sub_inv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {R : Type*} [CommRing R] (G : Matrix m m R) (G' : Matrix n n R) (Q : Matrix m n R)
    (Qd : Matrix n m R) (c : R) (hG : IsUnit G.det) (hG' : IsUnit G'.det) :
    Q * G'⁻¹ * Qd - G⁻¹
      = -(G⁻¹ * (1 - c • (Q * Qd))) - G⁻¹ * (c • (Q * G') - G * Q) * G'⁻¹ * Qd := by
  have e1 : G⁻¹ * (c • (Q * G') - G * Q) * G'⁻¹ * Qd
      = c • (G⁻¹ * (Q * Qd)) - Q * G'⁻¹ * Qd := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left G' Qd hG',
      Matrix.nonsing_inv_mul_cancel_left G (Q * (G'⁻¹ * Qd)) hG]
  rw [e1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  abel

section Tower

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
variable (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
  (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
  (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ))

/-- `DG1` (`stepDefect_eq`). THE ONE-STEP DEFECT OF ROOT 1517 WITH THE CANCELLATION INSIDE THE
DIFFERENCE: for every jet `c`, the defect at the level `J` is `b_J⁻¹`, minus the lack of
normalisation `1 − c Q Qd` of the pair of maps read through the propagator of the level `J`,
minus the lack of intertwining `c Q G(J+1) − G(J) Q` of the two operators read between the
two propagators. -/
theorem stepDefect_eq (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) (c : Jet2 ℂ) :
    stepDefect κ Q Qd b G J
      = constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))
        - (G J)⁻¹ * (1 - c • (Q J * Qd J))
        - (G J)⁻¹ * (c • (Q J * G (J + 1)) - G J * Q J) * (G (J + 1))⁻¹ * Qd J := by
  have h := sandwich_sub_inv (G J) (G (J + 1)) (Q J) (Qd J) c
    (isUnit_det_of_c0 _ (det_ne_zero_of_posRe (hG J)))
    (isUnit_det_of_c0 _ (det_ne_zero_of_posRe (hG (J + 1))))
  unfold stepDefect
  rw [add_sub_assoc, h]
  abel

/-! ## DG2. The increment of the top propagator under a growing bound of the defect -/

/-- `DG2` (`jn_topInv_succ_sub_le_growing`). If the weighted bound of the one-step defect at
the level `J` is at most `B g^J` and the product of the weighted bounds of the two maps of
every level is at most `r`, the increment of the top propagator is at most `B (r g)^J`. -/
theorem jn_topInv_succ_sub_le_growing (N : LevelNorm κ) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ k, 0 < b k) (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {r g B : ℝ}
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hB : ∀ J, jn N t J J (stepDefect κ Q Qd b G J) ≤ B * g ^ J) (J : ℕ) :
    jn N t 0 0 (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) ≤ B * (r * g) ^ J := by
  unfold topInv
  rw [inv_descend_succ_sub κ Q Qd b hb hQd G hG J]
  refine (jn_sandwich_le κ Q Qd N ht J _).trans ?_
  have hr0 : 0 ≤ r :=
    (mul_nonneg (jn_nonneg N ht _) (jn_nonneg N ht _)).trans (hr 0)
  have hP : ∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k)
      ≤ r ^ J := by
    calc ∏ k ∈ Finset.range J, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k)
        ≤ ∏ _k ∈ Finset.range J, r :=
          Finset.prod_le_prod₀
            (fun k _ ↦ mul_nonneg (jn_nonneg N ht _) (jn_nonneg N ht _)) (fun k _ ↦ hr k)
      _ = r ^ J := by rw [Finset.prod_const, Finset.card_range]
  have h1 := mul_le_mul hP (hB J) (jn_nonneg N ht _) (pow_nonneg hr0 J)
  have e : r ^ J * (B * g ^ J) = B * (r * g) ^ J := by
    rw [mul_pow]
    ring
  rw [e] at h1
  exact h1

/-! ## DG3. The second-order coefficient at the top converges -/

/-- `DG3` (`tendsto_logDetJet2_top_growing`). THE SECOND-ORDER COEFFICIENT OF THE OPERATOR AT
THE TOP OF THE TOWER CONVERGES WHEN THE DEFECT GROWS MORE SLOWLY THAN THE MAPS CONTRACT: the
weighted bound of the one-step defect at most `B g^J`, the product of the weighted bounds of
the two maps of every level at most `r`, and `r g < 1`. -/
theorem tendsto_logDetJet2_top_growing (N : LevelNorm κ) {t : ℝ} (ht : 0 < t)
    (hb : ∀ k, 0 < b k) (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {r g B : ℝ} (hrg : r * g < 1)
    (hr : ∀ k, jn N t k (k + 1) (Q k) * jn N t (k + 1) k (Qd k) ≤ r)
    (hB : ∀ J, jn N t J J (stepDefect κ Q Qd b G J) ≤ B * g ^ J) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) := by
  have hinc := fun J ↦ jn_topInv_succ_sub_le_growing κ Q Qd b G N ht.le hb hQd hG hr hB J
  have e0 : ∀ a c, ∃ L : ℂ,
      Tendsto (fun J ↦ (topInv κ Q Qd b G J a c).c0) atTop (𝓝 L) := fun a c ↦
    exists_tendsto_of_norm_succ_sub_le (K := B) hrg fun J ↦ by
      have h := (norm_entry_le N ht
        (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) a c).1
      rw [Matrix.sub_apply, Jet2.sub_c0] at h
      exact h.trans (hinc J)
  have e1 : ∀ a c, ∃ L : ℂ,
      Tendsto (fun J ↦ (topInv κ Q Qd b G J a c).c1) atTop (𝓝 L) := fun a c ↦
    exists_tendsto_of_norm_succ_sub_le (K := B / t) hrg fun J ↦ by
      have h := (norm_entry_le N ht
        (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) a c).2.1
      rw [Matrix.sub_apply, Jet2.sub_c1] at h
      exact (h.trans (div_le_div_of_nonneg_right (hinc J) ht.le)).trans_eq (by ring)
  have e2 : ∀ a c, ∃ L : ℂ,
      Tendsto (fun J ↦ (topInv κ Q Qd b G J a c).c2) atTop (𝓝 L) := fun a c ↦
    exists_tendsto_of_norm_succ_sub_le (K := B / t ^ 2) hrg fun J ↦ by
      have h := (norm_entry_le N ht
        (topInv κ Q Qd b G (J + 1) - topInv κ Q Qd b G J) a c).2.2
      rw [Matrix.sub_apply, Jet2.sub_c2] at h
      exact (h.trans (div_le_div_of_nonneg_right (hinc J) (pow_pos ht 2).le)).trans_eq
        (by ring)
  choose L0 hL0 using e0
  choose L1 hL1 using e1
  choose L2 hL2 using e2
  have hM0 : Tendsto (fun J ↦ (topInv κ Q Qd b G J).map Jet2.c0) atTop
      (𝓝 (Matrix.of L0)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ hL0 a c
  have hM1 : Tendsto (fun J ↦ (topInv κ Q Qd b G J).map Jet2.c1) atTop
      (𝓝 (Matrix.of L1)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ hL1 a c
  have hM2 : Tendsto (fun J ↦ (topInv κ Q Qd b G J).map Jet2.c2) atTop
      (𝓝 (Matrix.of L2)) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun c ↦ hL2 a c
  have hfloor : ∀ w : κ 0 → ℂ, (b 0)⁻¹ * nsq w ≤ reForm (Matrix.of L0) w := fun w ↦
    ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_reForm hM0 w))
      fun n ↦ floor_topInv κ Q Qd b G hb hQd hG n w
  have hpos : PosRe (Matrix.of L0) := fun w hw ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr (hb 0)) (nsq_pos hw)) (hfloor w)
  have hlim := tendsto_logDetJet2_of_components hM0 hM1 hM2 (det_ne_zero_of_posRe hpos)
  have hfun : (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J)))
      = fun J ↦ -logDetJet2 (topInv κ Q Qd b G J) := funext fun J ↦ by
    unfold topInv
    rw [logDetJet2_inv _
      (det_ne_zero_of_posRe (inv_descend κ Q Qd b hb hQd J (G J) (hG J)).1), neg_neg]
  rw [hfun]
  exact ⟨_, hlim.neg⟩

/-! ## DG4. The same from bounds order by order -/

/-- `DG4` (`exists_weight_growing`). If `ρ₁ ρ₂ g < 1`, a weight `t ∈ (0, 1]` keeps
`(ρ₁ + t α + t² α)(ρ₂ + t α + t² α) g` below one. -/
theorem exists_weight_growing {ρ₁ ρ₂ α g : ℝ} (h : ρ₁ * ρ₂ * g < 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1
      ∧ (ρ₁ + t * α + t ^ 2 * α) * (ρ₂ + t * α + t ^ 2 * α) * g < 1 := by
  have hc : Continuous fun t : ℝ ↦
      (ρ₁ + t * α + t ^ 2 * α) * (ρ₂ + t * α + t ^ 2 * α) * g := by fun_prop
  have h0 : (ρ₁ + (0 : ℝ) * α + (0 : ℝ) ^ 2 * α) * (ρ₂ + (0 : ℝ) * α + (0 : ℝ) ^ 2 * α) * g
      < 1 := by
    simpa using h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      (ρ₁ + t * α + t ^ 2 * α) * (ρ₂ + t * α + t ^ 2 * α) * g < 1 :=
    hc.continuousAt.eventually (Iio_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hpos : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  refine ⟨min (ε / 2) 1, hpos, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- `DG4` (`tendsto_logDetJet2_top_of_growing_bounds`). THE SECOND-ORDER COEFFICIENT AT THE TOP
CONVERGES when the zero-amplitude parts of the maps are bounded by `ρ₁` and `ρ₂`, the higher
orders of the maps are bounded, the three orders of the one-step defect at the level `J` are
at most `β g^J`, and `ρ₁ ρ₂ g < 1`. -/
theorem tendsto_logDetJet2_top_of_growing_bounds (N : LevelNorm κ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (hG : ∀ k, PosRe ((G k).map Jet2.c0)) {ρ₁ ρ₂ α β g : ℝ} (hρ : ρ₁ * ρ₂ * g < 1)
    (hQ0 : ∀ k, N.ν k (k + 1) ((Q k).map Jet2.c0) ≤ ρ₁)
    (hQd0 : ∀ k, N.ν (k + 1) k ((Qd k).map Jet2.c0) ≤ ρ₂)
    (hQ1 : ∀ k, N.ν k (k + 1) ((Q k).map Jet2.c1) ≤ α)
    (hQ2 : ∀ k, N.ν k (k + 1) ((Q k).map Jet2.c2) ≤ α)
    (hQd1 : ∀ k, N.ν (k + 1) k ((Qd k).map Jet2.c1) ≤ α)
    (hQd2 : ∀ k, N.ν (k + 1) k ((Qd k).map Jet2.c2) ≤ α)
    (hD0 : ∀ J, N.ν J J ((stepDefect κ Q Qd b G J).map Jet2.c0) ≤ β * g ^ J)
    (hD1 : ∀ J, N.ν J J ((stepDefect κ Q Qd b G J).map Jet2.c1) ≤ β * g ^ J)
    (hD2 : ∀ J, N.ν J J ((stepDefect κ Q Qd b G J).map Jet2.c2) ≤ β * g ^ J) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (descend κ Q Qd b J (G J))) atTop (𝓝 ℓ) := by
  obtain ⟨t, ht0, -, hlt⟩ := exists_weight_growing (α := α) hρ
  refine tendsto_logDetJet2_top_growing κ Q Qd b G N ht0 hb hQd hG hlt (fun k ↦ ?_)
    (B := β + t * β + t ^ 2 * β) (fun J ↦ ?_)
  · have h1 : jn N t k (k + 1) (Q k) ≤ ρ₁ + t * α + t ^ 2 * α := by
      unfold jn
      have e1 := mul_le_mul_of_nonneg_left (hQ1 k) ht0.le
      have e2 := mul_le_mul_of_nonneg_left (hQ2 k) (sq_nonneg t)
      linarith [hQ0 k]
    have h2 : jn N t (k + 1) k (Qd k) ≤ ρ₂ + t * α + t ^ 2 * α := by
      unfold jn
      have e1 := mul_le_mul_of_nonneg_left (hQd1 k) ht0.le
      have e2 := mul_le_mul_of_nonneg_left (hQd2 k) (sq_nonneg t)
      linarith [hQd0 k]
    exact mul_le_mul h1 h2 (jn_nonneg N ht0.le _) ((jn_nonneg N ht0.le _).trans h1)
  · unfold jn
    have e1 := mul_le_mul_of_nonneg_left (hD1 J) ht0.le
    have e2 := mul_le_mul_of_nonneg_left (hD2 J) (sq_nonneg t)
    have e : (β + t * β + t ^ 2 * β) * g ^ J
        = β * g ^ J + t * (β * g ^ J) + t ^ 2 * (β * g ^ J) := by ring
    rw [e]
    linarith [hD0 J]

end Tower

end Aperanton.SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D
