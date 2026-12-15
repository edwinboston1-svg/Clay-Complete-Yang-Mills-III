/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
import Aperanton.GeneralSimpleLieParaSplit4D
import Aperanton.Section5ToIntegralBridge4D

/-!
# The third order of the deficit of a square, and frames as frames of a Lie subalgebra

Namespace `Aperanton.SquareDeficitThirdOrderAndFrames4D`.

## What it proves
* `TO1` (`frobNorm_plaqBaseTransportedLinks`, `wilsonPlaqDeficit_cubic_remainder_le`). The
  transported direction of a plaquette at a position has the norm of the direction at the link
  of that position. For every field `U` of unitary matrices on the links, every field `X` of
  skew-Hermitian matrices and every plaquette `p`, the deficit
  `f_p t = d - Re Tr (P_p (U · exp (t X)))` of root 1332 has
  `|f_p 1 - f_p 0 - ⟨C_p, S_p⟩ - (1/2) (q_curl + q_cos + q_para)| ≤ (√d / 6) (∑ k, ‖X (e_k)‖)³`,
  with `e_k` the four links of the plaquette. The first two orders are those of root 1332
  (`wilsonPlaqDeficit_hasDerivAt_first_and_second_exact`); the bound on the rest is root 1344's
  (`plaquette_exact_cubic_remainder_le`) at the product of four exponentials that root 1332
  gives for the holonomy (`plaqRightExpHolonomy_eq_leftTransport_mul`).
* `TO2` (`trace_conjTranspose_mul_im_eq_zero`, `trace_conjTranspose_mul_of_colorFrame`,
  `sum_sq_bracket_of_colorFrame`, `lieSubalgebraFrame_of_colorFrame`,
  `mixed_block_general_of_colorFrame`). For two skew-Hermitian matrices `Tr (Aᴴ B)` is real. In
  a frame `X` of the traceless skew-Hermitian `n × n` matrices (`ColorFrame`),
  `Tr (X_jᴴ X_i)` is `1` for `i = j` and `0` otherwise, and for every traceless skew-Hermitian
  `B`, `∑ a b, ⟨[X_a, X_b], B⟩² = 2 n ⟨B, B⟩`. Such a frame is a frame of a Lie subalgebra in
  the sense of root 1343 with the constant `2 n`: its commutators are real combinations of its
  members, and `∑ a b, ⟨[X_a, X_b], X_c⟩ ⟨[X_a, X_b], X_e⟩` is `2 n` for `c = e` and `0`
  otherwise. Hence, for two orthonormal bases `Y`, `Z` of its real span and every matrix `S`,
  `∑ i j, ((1/2) ⟨[Y_i, Z_j], S⟩)² = (n / 2) ‖π S‖²`, `π` the projection on the span.
-/

set_option autoImplicit false

namespace Aperanton.SquareDeficitThirdOrderAndFrames4D

open scoped BigOperators Matrix ComplexConjugate
open Matrix
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
open Aperanton.LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D
open Aperanton.ParamagneticBlocks
open Aperanton.GeneralSimpleLieParaSplit4D

noncomputable section

/-! ## `TO1`. The third order of the deficit of a square -/

/-- The transported direction of a plaquette at the position `k` has the norm of the direction
    at the link of that position. -/
theorem frobNorm_plaqBaseTransportedLinks {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (p : Plaquette4D N) (k : Fin 4) :
    frobNorm (plaqBaseTransportedLinks U X p k) = frobNorm (X (plaqFourLinks4D p k)) := by
  have hnn : ∀ j : Fin 4, 0 ≤ frobNorm ((U (plaqFourLinks4D p j)).1 - 1) :=
    fun j ↦ Real.sqrt_nonneg _
  exact (plaqBaseTransportedLinks_sub_flat_le U X p
    (M := ∑ j : Fin 4, frobNorm ((U (plaqFourLinks4D p j)).1 - 1))
    (Finset.sum_nonneg fun j _ ↦ hnn j)
    (fun j ↦ Finset.single_le_sum
      (f := fun j : Fin 4 ↦ frobNorm ((U (plaqFourLinks4D p j)).1 - 1))
      (fun i _ ↦ hnn i) (Finset.mem_univ j)) k).1

/-- **`TO1` (`wilsonPlaqDeficit_cubic_remainder_le`).** The deficit of a plaquette at the further
    turn `t = 1`, less its value at `t = 0`, its first order `⟨C_p, S_p⟩` and half its second
    order `q_curl + q_cos + q_para`, is at most `(√d / 6) (∑ k, ‖X (e_k)‖)³` in absolute value,
    with `e_k` the four links of the plaquette. -/
theorem wilsonPlaqDeficit_cubic_remainder_le {N : Fin 4 → ℕ} {d : ℕ}
    (U : Link4D N → Matrix.unitaryGroup (Fin d) ℂ)
    (X : Link4D N → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ e, (X e)ᴴ = -X e)
    (p : Plaquette4D N) :
    |wilsonPlaqDeficitCurve U X hX p 1 - wilsonPlaqDeficitCurve U X hX p 0 -
        frobInner (plaqCovCurlExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1) -
        (1 / 2 : ℝ) * (wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p +
          wilsonPlaqQuadPara U X p)| ≤
      (Real.sqrt (d : ℝ) / 6) * (∑ k : Fin 4, frobNorm (X (plaqFourLinks4D p k))) ^ 3 := by
  obtain ⟨hD1, hD1_0, hD2, -⟩ := wilsonPlaqDeficit_hasDerivAt_first_and_second_exact U X hX p
  have hcurve : wilsonPlaqDeficitCurve U X hX p = fun t : ℝ ↦ (d : ℝ) -
      ((NormedSpace.exp (t • plaqBaseTransportedLinks U X p 0) *
        NormedSpace.exp (t • plaqBaseTransportedLinks U X p 1) *
        NormedSpace.exp (t • plaqBaseTransportedLinks U X p 2) *
        NormedSpace.exp (t • plaqBaseTransportedLinks U X p 3)) *
        (plaquetteHolonomy4D U p).1).trace.re := by
    funext t
    unfold wilsonPlaqDeficitCurve
    rw [plaqRightExpHolonomy_eq_leftTransport_mul U X hX t p]
  have hUp : ((plaquetteHolonomy4D U p).1)ᴴ * (plaquetteHolonomy4D U p).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self (plaquetteHolonomy4D U p)
  obtain ⟨f1, f2, f3, hd1, hd2, -, -, hrem⟩ :=
    Aperanton.Section5ToIntegralBridge4D.plaquette_exact_cubic_remainder_le
      (plaqBaseTransportedLinks U X p) (fun k ↦ plaqBaseTransportedLinks_skew U hX p k)
      (plaquetteHolonomy4D U p).1 hUp
  have hd1' : ∀ t : ℝ, HasDerivAt (wilsonPlaqDeficitCurve U X hX p) (f1 t) t := by
    intro t
    rw [hcurve]
    exact hd1 t
  have hf1 : f1 = wilsonPlaqDeficitDeriv1Curve U X p :=
    funext fun t ↦ (hd1' t).unique (hD1 t)
  have hf1_0 : f1 0 =
      frobInner (plaqCovCurlExact U X p) (unitarySinPart (plaquetteHolonomy4D U p).1) := by
    rw [hf1, hD1_0]
  have hf2_0 : f2 0 = wilsonPlaqQuadCurl U X p + wilsonPlaqQuadCos U X p +
      wilsonPlaqQuadPara U X p := by
    have h2 := hd2 0
    rw [hf1] at h2
    exact h2.unique hD2
  have key : |wilsonPlaqDeficitCurve U X hX p 1 - wilsonPlaqDeficitCurve U X hX p 0 - f1 0 -
      (1 / 2 : ℝ) * f2 0| ≤ (Real.sqrt (d : ℝ) / 6) *
        (∑ k : Fin 4, frobNorm (plaqBaseTransportedLinks U X p k)) ^ 3 := by
    rw [hcurve]
    exact hrem
  have hsumeq : (∑ k : Fin 4, frobNorm (plaqBaseTransportedLinks U X p k)) =
      ∑ k : Fin 4, frobNorm (X (plaqFourLinks4D p k)) :=
    Finset.sum_congr rfl fun k _ ↦ frobNorm_plaqBaseTransportedLinks U X p k
  rw [hf1_0, hf2_0, hsumeq] at key
  exact key

/-! ## `TO2`. A frame of the traceless skew-Hermitian matrices is a frame of a Lie subalgebra -/

variable {n k : ℕ}

/-- For two skew-Hermitian matrices, `Tr (Aᴴ B)` is real. -/
theorem trace_conjTranspose_mul_im_eq_zero {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) : (trace (Aᴴ * B)).im = 0 := by
  have h : star (trace (Aᴴ * B)) = trace (Aᴴ * B) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, hB, hA,
      Matrix.neg_mul, Matrix.neg_mul, trace_neg, trace_neg, trace_mul_comm]
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- In a frame of the traceless skew-Hermitian matrices, `Tr (X_jᴴ X_i)` is `1` for `i = j` and
    `0` otherwise. -/
theorem trace_conjTranspose_mul_of_colorFrame {X : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hx : ColorFrame X) (i j : Fin k) :
    trace ((X j)ᴴ * X i) = if j = i then 1 else 0 := by
  apply Complex.ext
  · have h := hx.orth j i
    unfold frobInner at h
    rw [h]
    split_ifs <;> simp
  · rw [trace_conjTranspose_mul_im_eq_zero (hx.skew j) (hx.skew i)]
    split_ifs <;> simp

/-- In a frame `X` of the traceless skew-Hermitian `n × n` matrices, for every traceless
    skew-Hermitian `B`: `∑ a b, ⟨[X_a, X_b], B⟩² = 2 n ⟨B, B⟩`. -/
theorem sum_sq_bracket_of_colorFrame {X : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hx : ColorFrame X) (B : Matrix (Fin n) (Fin n) ℂ) (hs : Bᴴ = -B) (ht : trace B = 0) :
    ∑ a, ∑ b, (frobInner (X a * X b - X b * X a) B) ^ 2 = 2 * (n : ℝ) * frobInner B B := by
  have h := mixed_block hx hx B hs ht 0
  rw [zero_smul, add_zero] at h
  have h2 : ∑ a, ∑ b, ((1 / 2 : ℝ) * frobInner (X a * X b - X b * X a) B) ^ 2 =
      (1 / 4 : ℝ) * ∑ a, ∑ b, (frobInner (X a * X b - X b * X a) B) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [h2] at h
  linarith

/-- **`TO2` (`lieSubalgebraFrame_of_colorFrame`).** A frame of the traceless skew-Hermitian
    `n × n` matrices is a frame of a Lie subalgebra with the constant `2 n`. -/
def lieSubalgebraFrame_of_colorFrame {X : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hx : ColorFrame X) : LieSubalgebraFrame n k (2 * (n : ℝ)) where
  T := X
  skew := hx.skew
  orth := fun a b ↦ hx.orth a b
  comm_closed := fun a b ↦ by
    have hZs : (X a * X b - X b * X a)ᴴ = -(X a * X b - X b * X a) := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hx.skew a, hx.skew b,
        neg_mul_neg, neg_mul_neg, neg_sub]
    have hZt : trace (X a * X b - X b * X a) = 0 := by
      rw [trace_sub, trace_mul_comm, sub_self]
    obtain ⟨u, hu⟩ := hx.span _ hZt
    have huc : ∀ c, u c = trace ((X c)ᴴ * (X a * X b - X b * X a)) := by
      intro c
      rw [hu, Finset.mul_sum, trace_sum, Finset.sum_eq_single c]
      · have h1 := trace_conjTranspose_mul_of_colorFrame hx c c
        rw [Matrix.mul_smul, trace_smul, h1]
        simp
      · intro i _ hic
        have h1 := trace_conjTranspose_mul_of_colorFrame hx i c
        rw [Matrix.mul_smul, trace_smul, h1]
        simp [Ne.symm hic]
      · intro h
        exact absurd (Finset.mem_univ c) h
    refine ⟨fun c ↦ frobInner (X c) (X a * X b - X b * X a), ?_⟩
    calc X a * X b - X b * X a = ∑ c, u c • X c := hu
      _ = ∑ c, ((frobInner (X c) (X a * X b - X b * X a) : ℝ) : ℂ) • X c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hre : u c = ((frobInner (X c) (X a * X b - X b * X a) : ℝ) : ℂ) := by
            rw [huc c]
            apply Complex.ext
            · rw [Complex.ofReal_re]
              rfl
            · rw [Complex.ofReal_im]
              exact trace_conjTranspose_mul_im_eq_zero (hx.skew c) hZs
          rw [hre]
  killing_bilin := fun c e ↦ by
    change ∑ a, ∑ b, frobInner (X a * X b - X b * X a) (X c) *
      frobInner (X a * X b - X b * X a) (X e) = if c = e then 2 * (n : ℝ) else 0
    have h11 : ∀ i : Fin k, frobInner (X i) (X i) = 1 := by
      intro i
      have h := hx.orth i i
      simpa using h
    have hc := sum_sq_bracket_of_colorFrame hx (X c) (hx.skew c) (hx.traceless c)
    rw [h11 c, mul_one] at hc
    rcases eq_or_ne c e with rfl | hce
    · have hsq : ∑ a, ∑ b, frobInner (X a * X b - X b * X a) (X c) *
          frobInner (X a * X b - X b * X a) (X c) =
          ∑ a, ∑ b, (frobInner (X a * X b - X b * X a) (X c)) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hsq, hc]
      simp
    · have he := sum_sq_bracket_of_colorFrame hx (X e) (hx.skew e) (hx.traceless e)
      rw [h11 e, mul_one] at he
      have hs : (X c + X e)ᴴ = -(X c + X e) := by
        rw [conjTranspose_add, hx.skew c, hx.skew e, neg_add]
      have ht : trace (X c + X e) = 0 := by
        rw [trace_add, hx.traceless c, hx.traceless e, add_zero]
      have hsum := sum_sq_bracket_of_colorFrame hx (X c + X e) hs ht
      have h0ce : frobInner (X c) (X e) = 0 := by
        have h := hx.orth c e
        simpa [hce] using h
      have h0ec : frobInner (X e) (X c) = 0 := by
        have h := hx.orth e c
        simpa [Ne.symm hce] using h
      have hnorm : frobInner (X c + X e) (X c + X e) = 2 := by
        rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, h11 c, h11 e, h0ce,
          h0ec]
        norm_num
      rw [hnorm] at hsum
      have hexp : ∑ a, ∑ b, (frobInner (X a * X b - X b * X a) (X c + X e)) ^ 2 =
          (∑ a, ∑ b, (frobInner (X a * X b - X b * X a) (X c)) ^ 2) +
          2 * (∑ a, ∑ b, frobInner (X a * X b - X b * X a) (X c) *
            frobInner (X a * X b - X b * X a) (X e)) +
          (∑ a, ∑ b, (frobInner (X a * X b - X b * X a) (X e)) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [frobInner_add_right]
        ring
      have hzero : (if c = e then 2 * (n : ℝ) else 0) = 0 := by simp [hce]
      rw [hzero]
      linarith [hexp, hc, he, hsum]

/-- For a frame `X` of the traceless skew-Hermitian `n × n` matrices, two orthonormal bases `Y`,
    `Z` of its real span and every matrix `S`:
    `∑ i j, ((1/2) ⟨[Y_i, Z_j], S⟩)² = (n / 2) ‖π S‖²`, `π` the projection on the span. -/
theorem mixed_block_general_of_colorFrame {X : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hx : ColorFrame X) {Y Z : Fin k → Matrix (Fin n) (Fin n) ℂ}
    (hY : IsOrthBasisOf (lieSubalgebraFrame_of_colorFrame hx) Y)
    (hZ : IsOrthBasisOf (lieSubalgebraFrame_of_colorFrame hx) Z)
    (S : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i : Fin k, ∑ j : Fin k, ((1 / 2 : ℝ) * frobInnerC (Y i * Z j - Z j * Y i) S) ^ 2 =
      ((n : ℝ) / 2) * frobNormSqC (projLie (lieSubalgebraFrame_of_colorFrame hx) S) := by
  rw [mixed_block_general (lieSubalgebraFrame_of_colorFrame hx) hY hZ S]
  ring

end

end Aperanton.SquareDeficitThirdOrderAndFrames4D
