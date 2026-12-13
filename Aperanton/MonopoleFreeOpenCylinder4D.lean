/-
  Aperanton/MonopoleFreeOpenCylinder4D.lean -- Blueprint Module 2:
    1. Exact SO(3) Z_2-Monopole Cube Action Minimum ((23 - 5*sqrt 5)/8 = 1 + 5*sin^2(pi/10)),
       3D non-Abelian cube Bianchi identity, SU(2) ~ S^3 geodesic triangle inequality,
       exact weak-monopole attainment, strict-monopole strict lower bound & exact infimum,
       and Wilson 4/3-normalized convention bridge ((23 - 5*sqrt 5)/6);
    2. Open/Free 4D Cylinder [0, T] x [0, L_x] x [0, L_y] x [0, L_z] Cubical Cochain Complex
       C^0 -> C^1 -> C^2 -> C^3 over any abelian group Z (Z_m, Z_2 x Z_2), d^2 = 0, explicit
       discrete Poincare homotopy retractions s_1, s_2, s_3 proving H^0 = Z, H^1 = 0, H^2 = 0
       and Betti numbers (b_0, b_1, b_2) = (1, 0, 0), AND two-sided periodic 4-torus contrast
       H^2(T^4; Z) != 0 (|H^2(T^4; Z)| >= |Z|^6, |H^2(T^4; Z_2)| >= 64);
    3. Mack-Petkova / de Forcrand-Jahn Monopole-Suppressed Site-RP G = G_tilde/Z Lattice Action:
       full G = G_tilde/Z gauge & center-flip invariance, site reflection positivity across t = T,
       exact symmetry & positive semidefiniteness T >= 0 of the 1-step transfer operator for both
       hard and soft Z_2 monopole weights, three explicit two-sided refusals, exact G vs G_tilde
       observable equality on the open cylinder, genuine F2 cocycle-class Haar partition giving
       fluxEntropy = 0, F3 free-end vs periodic-time monotonicity & log-convexity sign laws, and
       periodic-time / open-space cylinder S^1_{N_0} x B^3(Ms) cohomology (H^2 = 0, H^1 != 0);
    4. Audit Finding F4 -- Volume-Uniform Periodic-Torus SO(3) Monopole-Cube Peierls Exponential
       Suppression Bound on the actual periodic-torus SU(2)/SO(3) Wilson measure ymExpect4D via
       4D chessboard site reflection positivity: rate (23 - 5*sqrt 5)/16 - eps (normalized) and
       (23 - 5*sqrt 5)/12 - eps (Wilson adjoint), with volume- and beta-independent prefactor;
    5. Kanazawa-Tomboulis-Yaffe Blueprint Theorem L Law of Total Covariance & Variance (general
       sigma-algebra MeasureTheory.condExp AND exact periodic-torus Haar/Boltzmann sector equality
       upgrading ColdBoxSectorMeans4D), conditional weld to ColdBoxCompanionSpecs4D &
       ColdCubeVarianceRate4D, concrete SliceSlowFunction4D.RPShift weld on the Mack-Petkova
       open-cylinder transfer operator, and open-cylinder purely dynamical variance.

  Preregistration (committed FIRST at d6020ed136, Law 1):
    DOCS/III-MONOPOLE-FREE-OPEN-CYLINDER-4D-PREREGISTRATION.md

  Honest Scope Boundary (Law 51):
    All results are proved unconditionally from [propext, Classical.choice, Quot.sound].
    Section 1 distinguishes the unit-normalized SO(3) action 1 - (1/2 Re Tr_2)^2 (minimum
    (23 - 5*sqrt 5)/8) from the standard 4/3-rescaled Wilson adjoint action 1 - (1/3) Tr_3(Ad)
    (minimum (23 - 5*sqrt 5)/6). Section 5 explicitly uses "Blueprint Theorem L" (Kanazawa-
    Tomboulis-Yaffe) to avoid confusion with ColdBoxSectorMeans4D's ClaySpec rows L1/L4.
    On the periodic torus, fluxEntropy = 0 in Section 5.3 is an explicit hypothesis; on the
    open cylinder it is proved unconditionally in Section 3.5 from H^2 = 0. Neither (UNB) nor
    the 4D continuum Yang-Mills mass gap is proved here.
-/
import Aperanton.ColdBoxSectorMeans4D
import Aperanton.ColdCubeVarianceRate4D
import Aperanton.SliceSlowFunction4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option autoImplicit false

open Finset Matrix MeasureTheory Filter Topology

namespace Aperanton.MonopoleFreeOpenCylinder4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.SectorPurity

noncomputable section

/-! ## Section 1. Exact SO(3) Z_2-Monopole Cube Action Minimum -/

section SO3MonopoleCubeMinimum

/-- Exact unit-normalized SO(3) Z_2-monopole 6-plaquette cube action minimum
    `1 + 5 * sin^2(pi / 10) = (23 - 5 * sqrt 5) / 8 ~= 1.477457514`. -/
def so3MonopoleMin : ℝ := (23 - 5 * Real.sqrt 5) / 8

/-- Exact trigonometric identity `sin(pi / 10) = (sqrt 5 - 1) / 4`. -/
theorem sin_pi_div_ten_eq : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  set θ : ℝ := Real.pi / 10
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith)
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hang : Real.pi / 2 - 3 * θ = 2 * θ := by dsimp [θ]; ring
  have htrig : Real.sin (2 * θ) = Real.cos (3 * θ) := by
    rw [← hang, Real.sin_pi_div_two_sub]
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hcsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
  have hpow3 : Real.cos θ ^ 3 = Real.cos θ * (1 - Real.sin θ ^ 2) := by
    rw [pow_succ, pow_two, mul_comm (Real.cos θ * Real.cos θ) (Real.cos θ)]
    have : Real.cos θ * Real.cos θ = 1 - Real.sin θ ^ 2 := by rw [← sq]; exact hcsq
    rw [this]
  rw [h2, h3, hpow3] at htrig
  have hfac : Real.cos θ * (2 * Real.sin θ - (1 - 4 * Real.sin θ ^ 2)) = 0 := by
    linear_combination htrig
  have hquad : 2 * Real.sin θ - (1 - 4 * Real.sin θ ^ 2) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hcos_pos.ne'
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hsq : (4 * Real.sin θ + 1) ^ 2 = Real.sqrt 5 ^ 2 := by nlinarith [hquad, hsq5]
  nlinarith [hsin_pos, hrt5, hsq]

/-- Exact value `sin^2(pi / 10) = (3 - sqrt 5) / 8`. -/
theorem sin_sq_pi_div_ten : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by
  rw [sin_pi_div_ten_eq]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Exact algebraic form `1 + 5 * sin^2(pi / 10) = (23 - 5 * sqrt 5) / 8`. -/
theorem one_add_five_sin_sq_pi_div_ten :
    1 + 5 * Real.sin (Real.pi / 10) ^ 2 = so3MonopoleMin := by
  rw [sin_sq_pi_div_ten]
  unfold so3MonopoleMin
  ring

/-- Tight rational bracket on `so3MonopoleMin`:
    `1.477457 < so3MonopoleMin < 1.477458 < 3/2` and `0 < so3MonopoleMin`. -/
theorem so3MonopoleMin_bounds :
    (1477457 : ℝ) / 1000000 < so3MonopoleMin ∧
    so3MonopoleMin < (1477458 : ℝ) / 1000000 ∧
    so3MonopoleMin < 3 / 2 ∧
    0 < so3MonopoleMin := by
  unfold so3MonopoleMin
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### 1.1 Elementary Calculus Inequalities for `sin^2` on `[0, pi/2]` -/

private lemma hasDerivAt_sin_sq (x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin t ^ 2) (Real.sin (2 * x)) x := by
  have h := (Real.hasDerivAt_sin x).pow 2
  convert h using 1
  rw [Real.sin_two_mul]
  ring

private lemma hasDerivAt_sin_sq_affine (c m x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (c + m * t) ^ 2) (m * Real.sin (2 * (c + m * x))) x := by
  have haff : HasDerivAt (fun t : ℝ ↦ c + m * t) m x := by
    have h1 := (hasDerivAt_id x).const_mul m
    have h2 := (hasDerivAt_const x c).fun_add h1
    simpa using h2
  have hcomp := (hasDerivAt_sin_sq (c + m * x)).comp x haff
  have heq : (fun t ↦ Real.sin (c + m * t) ^ 2) = (fun t ↦ Real.sin t ^ 2) ∘ fun t ↦ c + m * t := rfl
  rw [heq, mul_comm]
  exact hcomp

private lemma monotoneOn_sin_sq_Icc :
    MonotoneOn (fun x ↦ Real.sin x ^ 2) (Set.Icc 0 (Real.pi / 2)) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, Real.pi_pos])
  have hle : Real.sin a ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos]) hb.2 hab
  exact pow_le_pow_left₀ ha0 hle 2

/-- Tangent lower bound for `sin^2` on the convex half `[0, pi/4]`:
    `sin^2 a + sin(2a) * (x - a) <= sin^2 x`. -/
private lemma sin_sq_ge_tangent_Icc {a x : ℝ}
    (ha : a ∈ Set.Icc 0 (Real.pi / 4)) (hx : x ∈ Set.Icc 0 (Real.pi / 4)) :
    Real.sin a ^ 2 + Real.sin (2 * a) * (x - a) ≤ Real.sin x ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ Real.sin t ^ 2 - Real.sin a ^ 2 - Real.sin (2 * a) * (t - a)
  have hφ_deriv : ∀ t, HasDerivAt φ (Real.sin (2 * t) - Real.sin (2 * a)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.sin s ^ 2 - Real.sin a ^ 2) (Real.sin (2 * t)) t := by
      simpa using (hasDerivAt_sin_sq t).fun_sub (hasDerivAt_const t (Real.sin a ^ 2))
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * a) * (s - a)) (Real.sin (2 * a)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t a)
      simpa using hsub.const_mul (Real.sin (2 * a))
    exact h1.fun_sub h2
  have hφ_a : φ a = 0 := by simp [φ]
  have hgoal : 0 ≤ φ x := by
    rcases le_total a x with hax | hxa
    · have hmono : MonotoneOn φ (Set.Icc a x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a x)
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv]
        have ht1 : -(Real.pi / 2) ≤ 2 * a := by linarith [ha.1, Real.pi_pos]
        have ht2 : 2 * t ≤ Real.pi / 2 := by linarith [ht.2, hx.2]
        have hle := Real.sin_le_sin_of_le_of_le_pi_div_two ht1 ht2 (by linarith [ht.1])
        linarith
      rw [← hφ_a]
      exact hmono ⟨le_rfl, hax⟩ ⟨hax, le_rfl⟩ hax
    · have hanti : AntitoneOn φ (Set.Icc x a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x a)
          (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hφ_deriv t).deriv]
        have ht1 : -(Real.pi / 2) ≤ 2 * t := by linarith [ht.1, hx.1, Real.pi_pos]
        have ht2 : 2 * a ≤ Real.pi / 2 := by linarith [ha.2]
        have hle := Real.sin_le_sin_of_le_of_le_pi_div_two ht1 ht2 (by linarith [ht.2])
        linarith
      rw [← hφ_a]
      exact hanti ⟨le_rfl, hxa⟩ ⟨hxa, le_rfl⟩ hxa
  dsimp [φ] at hgoal
  linarith

/-- Finite Jensen lower bound for `sin^2` on `[0, pi/4]`. -/
private lemma sum_sin_sq_ge_card_mul_avg {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (x : ι → ℝ) (hx : ∀ i ∈ S, x i ∈ Set.Icc 0 (Real.pi / 4)) :
    (S.card : ℝ) * Real.sin ((∑ i ∈ S, x i) / S.card) ^ 2 ≤ ∑ i ∈ S, Real.sin (x i) ^ 2 := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  set avg : ℝ := (∑ i ∈ S, x i) / S.card
  have havg_lo : 0 ≤ avg := div_nonneg (Finset.sum_nonneg fun i hi ↦ (hx i hi).1) hcard_pos.le
  have havg_hi : avg ≤ Real.pi / 4 := by
    rw [div_le_iff₀ hcard_pos]
    calc ∑ i ∈ S, x i ≤ ∑ _i ∈ S, (Real.pi / 4) := Finset.sum_le_sum fun i hi ↦ (hx i hi).2
      _ = (Real.pi / 4) * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum : ∑ i ∈ S, (Real.sin avg ^ 2 + Real.sin (2 * avg) * (x i - avg)) ≤
      ∑ i ∈ S, Real.sin (x i) ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ sin_sq_ge_tangent_Icc ⟨havg_lo, havg_hi⟩ (hx i hi)
  have heval : ∑ i ∈ S, (Real.sin avg ^ 2 + Real.sin (2 * avg) * (x i - avg)) =
      (S.card : ℝ) * Real.sin avg ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hzero : (∑ i ∈ S, x i) - (S.card : ℝ) * avg = 0 := by
      dsimp [avg]
      field_simp [hcard_pos.ne']
      ring
    rw [hzero, mul_zero, add_zero]
  linarith

/-- Pair-concavity lower bound for `sin^2` on `[pi/4, pi/2]`:
    if `a <= y_1 <= b`, `a <= y_2 <= b` inside `[pi/4, pi/2]` and `y_1 + y_2 = a + b`,
    then `sin^2 a + sin^2 b <= sin^2 y_1 + sin^2 y_2`. -/
private lemma sin_sq_pair_concave {a b y₁ y₂ : ℝ}
    (ha_lo : Real.pi / 4 ≤ a) (hb_hi : b ≤ Real.pi / 2)
    (hy₁ : y₁ ∈ Set.Icc a b) (hy₂ : y₂ ∈ Set.Icc a b) (hsum : y₁ + y₂ = a + b) :
    Real.sin a ^ 2 + Real.sin b ^ 2 ≤ Real.sin y₁ ^ 2 + Real.sin y₂ ^ 2 := by
  suffices hgen : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v → u + v = a + b →
      Real.sin a ^ 2 + Real.sin b ^ 2 ≤ Real.sin u ^ 2 + Real.sin v ^ 2 by
    rcases le_total y₁ y₂ with h12 | h21
    · exact hgen y₁ y₂ hy₁ hy₂ h12 hsum
    · rw [add_comm (Real.sin y₁ ^ 2)]
      exact hgen y₂ y₁ hy₂ hy₁ h21 (by linarith)
  intro u v hu _ huv huvsum
  let ψ : ℝ → ℝ := fun t ↦ Real.sin (a + 1 * t) ^ 2 + Real.sin (b + (-1) * t) ^ 2
  have hψ_deriv : ∀ t, HasDerivAt ψ (Real.sin (2 * (a + t)) - Real.sin (2 * (b - t))) t := fun t ↦ by
    have h1 := hasDerivAt_sin_sq_affine a 1 t
    have h2 := hasDerivAt_sin_sq_affine b (-1) t
    have hsum' := h1.fun_add h2
    convert hsum' using 1
    ring_nf
  have hmono : MonotoneOn ψ (Set.Icc 0 (u - a)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (u - a))
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hψ_deriv t).deriv]
    have hrew1 : Real.sin (2 * (a + t)) = Real.sin (Real.pi - 2 * (a + t)) :=
      (Real.sin_pi_sub _).symm
    have hrew2 : Real.sin (2 * (b - t)) = Real.sin (Real.pi - 2 * (b - t)) :=
      (Real.sin_pi_sub _).symm
    rw [hrew1, hrew2]
    have h1 : -(Real.pi / 2) ≤ Real.pi - 2 * (b - t) := by linarith [hb_hi, ht.1, Real.pi_pos]
    have h2 : Real.pi - 2 * (a + t) ≤ Real.pi / 2 := by linarith [ha_lo, ht.1]
    have h3 : Real.pi - 2 * (b - t) ≤ Real.pi - 2 * (a + t) := by linarith [ht.2, huv, huvsum]
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two h1 h2 h3]
  have h0u : 0 ≤ u - a := sub_nonneg.mpr hu.1
  have hle := hmono ⟨le_rfl, h0u⟩ ⟨h0u, le_rfl⟩ h0u
  have hψ0 : ψ 0 = Real.sin a ^ 2 + Real.sin b ^ 2 := by simp [ψ]
  have hψu : ψ (u - a) = Real.sin u ^ 2 + Real.sin v ^ 2 := by
    have hu_eq : a + 1 * (u - a) = u := by ring
    have hv_eq : b + (-1) * (u - a) = v := by linarith
    dsimp [ψ]
    rw [hu_eq, hv_eq]
  linarith

/-- Unimodal 1-variable reduction for the `m = 1` case:
    `g(y) = sin^2 y + 5 * sin^2((pi - y) / 5)` achieves its minimum on `[pi/4, pi/2]`
    uniquely at `y = pi/2`, with value `so3MonopoleMin`. -/
private lemma sin_sq_five_branch_ge {y : ℝ} (hy_lo : Real.pi / 4 ≤ y) (hy_hi : y ≤ Real.pi / 2) :
    so3MonopoleMin ≤ Real.sin y ^ 2 + 5 * Real.sin ((Real.pi - y) / 5) ^ 2 ∧
    (y < Real.pi / 2 → so3MonopoleMin < Real.sin y ^ 2 + 5 * Real.sin ((Real.pi - y) / 5) ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t ^ 2 + 5 * Real.sin (Real.pi / 5 + (-(1 / 5 : ℝ)) * t) ^ 2
  have hg_eq : ∀ t, g t = Real.sin t ^ 2 + 5 * Real.sin ((Real.pi - t) / 5) ^ 2 := fun t ↦ by
    have harg : Real.pi / 5 + (-(1 / 5 : ℝ)) * t = (Real.pi - t) / 5 := by ring
    dsimp [g]
    rw [harg]
  have hg_deriv : ∀ t, HasDerivAt g (Real.sin (2 * t) - Real.sin (2 * ((Real.pi - t) / 5))) t := fun t ↦ by
    have h1 := hasDerivAt_sin_sq t
    have h2 := (hasDerivAt_sin_sq_affine (Real.pi / 5) (-(1 / 5 : ℝ)) t).const_mul (5 : ℝ)
    have hsum' := h1.fun_add h2
    convert hsum' using 1
    have harg : 2 * (Real.pi / 5 + -(1 / 5 : ℝ) * t) = 2 * ((Real.pi - t) / 5) := by ring
    rw [harg]
    ring
  have hmono_1 : MonotoneOn g (Set.Icc (Real.pi / 6) (Real.pi / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have hlo : -(Real.pi / 2) ≤ 2 * ((Real.pi - t) / 5) := by linarith [ht.2, Real.pi_pos]
    have hhi : 2 * t ≤ Real.pi / 2 := by linarith [ht.2]
    have hcmp : 2 * ((Real.pi - t) / 5) ≤ 2 * t := by linarith [ht.1]
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two hlo hhi hcmp]
  have hmono_2 : MonotoneOn g (Set.Icc (Real.pi / 4) (3 * Real.pi / 8)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv, ← Real.sin_pi_sub (2 * t)]
    have hlo : -(Real.pi / 2) ≤ 2 * ((Real.pi - t) / 5) := by linarith [ht.2, Real.pi_pos]
    have hhi : Real.pi - 2 * t ≤ Real.pi / 2 := by linarith [ht.1]
    have hcmp : 2 * ((Real.pi - t) / 5) ≤ Real.pi - 2 * t := by linarith [ht.2]
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two hlo hhi hcmp]
  have hstrict_anti : StrictAntiOn g (Set.Icc (3 * Real.pi / 8) (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv, ← Real.sin_pi_sub (2 * t)]
    have h1 : Real.pi - 2 * t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩
    have h2 : 2 * ((Real.pi - t) / 5) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩
    have hlt : Real.pi - 2 * t < 2 * ((Real.pi - t) / 5) := by linarith [ht.1]
    linarith [Real.strictMonoOn_sin h1 h2 hlt]
  have hg_pi6 : g (Real.pi / 6) = 3 / 2 := by
    rw [hg_eq]
    have harg : (Real.pi - Real.pi / 6) / 5 = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_div_six]
    norm_num
  have hg_pi2 : g (Real.pi / 2) = so3MonopoleMin := by
    rw [hg_eq]
    have harg : (Real.pi - Real.pi / 2) / 5 = Real.pi / 10 := by ring
    rw [harg, Real.sin_pi_div_two, one_pow, one_add_five_sin_sq_pi_div_ten]
  have hg_pi4_ge : 3 / 2 ≤ g (Real.pi / 4) := by
    rw [← hg_pi6]
    exact hmono_1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
      (by linarith [Real.pi_pos])
  have hlt32 : so3MonopoleMin < 3 / 2 := so3MonopoleMin_bounds.2.2.1
  rw [← hg_eq y]
  rcases le_total y (3 * Real.pi / 8) with hy_left | hy_right
  · have hgy : 3 / 2 ≤ g y :=
      hg_pi4_ge.trans (hmono_2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy_lo, hy_left⟩ hy_lo)
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · refine ⟨?_, fun hlt ↦ ?_⟩
    · rw [← hg_pi2]
      exact hstrict_anti.antitoneOn ⟨hy_right, hy_hi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hy_hi
    · rw [← hg_pi2]
      exact hstrict_anti ⟨hy_right, hy_hi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt

/-- Unimodal 1-variable reduction for the `m = 2` case:
    `1/2 + sin^2 s + 4 * sin^2((3*pi/4 - s) / 4) >= 3/2` for `s ∈ [pi/4, pi/2]`. -/
private lemma sin_sq_four_branch_ge {s : ℝ} (hs_lo : Real.pi / 4 ≤ s) (hs_hi : s ≤ Real.pi / 2) :
    3 / 2 ≤ 1 / 2 + Real.sin s ^ 2 + 4 * Real.sin ((3 * Real.pi / 4 - s) / 4) ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ 1 / 2 + Real.sin t ^ 2 + 4 * Real.sin (3 * Real.pi / 16 + (-(1 / 4 : ℝ)) * t) ^ 2
  have hh_eq : ∀ t, h t = 1 / 2 + Real.sin t ^ 2 + 4 * Real.sin ((3 * Real.pi / 4 - t) / 4) ^ 2 := fun t ↦ by
    have harg : 3 * Real.pi / 16 + (-(1 / 4 : ℝ)) * t = (3 * Real.pi / 4 - t) / 4 := by ring
    dsimp [h]
    rw [harg]
  have hh_deriv : ∀ t, HasDerivAt h (Real.sin (2 * t) - Real.sin (2 * ((3 * Real.pi / 4 - t) / 4))) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 / 2 + Real.sin r ^ 2) (Real.sin (2 * t)) t := by
      simpa using (hasDerivAt_const t (1 / 2 : ℝ)).fun_add (hasDerivAt_sin_sq t)
    have h2 := (hasDerivAt_sin_sq_affine (3 * Real.pi / 16) (-(1 / 4 : ℝ)) t).const_mul (4 : ℝ)
    have hsum' := h1.fun_add h2
    convert hsum' using 1
    have harg : 2 * (3 * Real.pi / 16 + -(1 / 4 : ℝ) * t) = 2 * ((3 * Real.pi / 4 - t) / 4) := by ring
    rw [harg]
    ring
  have hmono : MonotoneOn h (Set.Icc (Real.pi / 4) (5 * Real.pi / 12)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hh_deriv t).deriv, ← Real.sin_pi_sub (2 * t)]
    have hlo : -(Real.pi / 2) ≤ 2 * ((3 * Real.pi / 4 - t) / 4) := by linarith [ht.2, Real.pi_pos]
    have hhi : Real.pi - 2 * t ≤ Real.pi / 2 := by linarith [ht.1]
    have hcmp : 2 * ((3 * Real.pi / 4 - t) / 4) ≤ Real.pi - 2 * t := by linarith [ht.2]
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two hlo hhi hcmp]
  have hanti : AntitoneOn h (Set.Icc (5 * Real.pi / 12) (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hh_deriv t).deriv, ← Real.sin_pi_sub (2 * t)]
    have hlo : -(Real.pi / 2) ≤ Real.pi - 2 * t := by linarith [ht.2, Real.pi_pos]
    have hhi : 2 * ((3 * Real.pi / 4 - t) / 4) ≤ Real.pi / 2 := by linarith [ht.1, Real.pi_pos]
    have hcmp : Real.pi - 2 * t ≤ 2 * ((3 * Real.pi / 4 - t) / 4) := by linarith [ht.1]
    linarith [Real.sin_le_sin_of_le_of_le_pi_div_two hlo hhi hcmp]
  have hh_pi4 : 3 / 2 ≤ h (Real.pi / 4) := by
    rw [hh_eq]
    have harg : (3 * Real.pi / 4 - Real.pi / 4) / 4 = Real.pi / 8 := by ring
    have hsin_pi4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsin_pi8 : Real.sin (Real.pi / 8) ^ 2 = (1 - Real.cos (Real.pi / 4)) / 2 := by
      have h2 : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
      have hcos2 : Real.cos (Real.pi / 4) = Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 := by
        rw [h2, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [harg, hsin_pi4, hsin_pi8, Real.cos_pi_div_four]
    nlinarith
  have hh_pi2 : 3 / 2 ≤ h (Real.pi / 2) := by
    rw [hh_eq, Real.sin_pi_div_two]
    nlinarith [sq_nonneg (Real.sin ((3 * Real.pi / 4 - Real.pi / 2) / 4))]
  rw [← hh_eq s]
  rcases le_total s (5 * Real.pi / 12) with hsl | hsr
  · exact hh_pi4.trans (hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hs_lo, hsl⟩ hs_lo)
  · exact hh_pi2.trans (hanti ⟨hsr, hs_hi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hs_hi)

/-- **Exact 6-Variable Variational Minimum (`sum_six_sin_sq_ge_monopole_min`):**
    For EVERY `x : Fin 6 → ℝ` with `x i ∈ [0, pi/2]` and `∑ i, x i ≥ pi`,
    `so3MonopoleMin ≤ ∑ i, sin(x i)^2`, with STRICT inequality whenever `∀ i, x i < pi/2`. -/
theorem sum_six_sin_sq_ge_monopole_min (x : Fin 6 → ℝ)
    (hx : ∀ i : Fin 6, x i ∈ Set.Icc 0 (Real.pi / 2))
    (hsum : Real.pi ≤ ∑ i : Fin 6, x i) :
    so3MonopoleMin ≤ ∑ i : Fin 6, Real.sin (x i) ^ 2 ∧
    ((∀ i : Fin 6, x i < Real.pi / 2) → so3MonopoleMin < ∑ i : Fin 6, Real.sin (x i) ^ 2) := by
  classical
  let H : Finset (Fin 6) := Finset.univ.filter fun i ↦ Real.pi / 4 < x i
  let L : Finset (Fin 6) := Finset.univ.filter fun i ↦ ¬ Real.pi / 4 < x i
  have hdisj : Disjoint H L := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : H ∪ L = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard_sum : H.card + L.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsplit_x : ∑ i : Fin 6, x i = (∑ i ∈ H, x i) + ∑ i ∈ L, x i := by
    rw [← Finset.sum_union hdisj, hunion]
  have hsplit_s : ∑ i : Fin 6, Real.sin (x i) ^ 2 =
      (∑ i ∈ H, Real.sin (x i) ^ 2) + ∑ i ∈ L, Real.sin (x i) ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hL_Icc : ∀ i ∈ L, x i ∈ Set.Icc 0 (Real.pi / 4) := fun i hi ↦
    ⟨(hx i).1, not_lt.mp (Finset.mem_filter.mp hi).2⟩
  have hH_gt : ∀ i ∈ H, Real.pi / 4 < x i := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hlt32 : so3MonopoleMin < 3 / 2 := so3MonopoleMin_bounds.2.2.1
  have hsin_pi4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  by_cases hH0 : H.card = 0
  · -- Case m = 0: all 6 angles in [0, pi/4]
    have hL6 : L.card = 6 := by omega
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    have hHempty : H = ∅ := Finset.card_eq_zero.mp hH0
    have hLsum : Real.pi ≤ ∑ i ∈ L, x i := by rw [hHempty, Finset.sum_empty, zero_add] at hsplit_x; linarith
    have hjen := sum_sin_sq_ge_card_mul_avg L hLne x hL_Icc
    rw [hL6] at hjen
    have havg_ge : Real.pi / 6 ≤ (∑ i ∈ L, x i) / 6 := by linarith
    have havg_le : (∑ i ∈ L, x i) / 6 ≤ Real.pi / 2 := by
      have hle6 : ∑ i ∈ L, x i ≤ 6 * (Real.pi / 4) := by
        calc ∑ i ∈ L, x i ≤ ∑ _i ∈ L, (Real.pi / 4) := Finset.sum_le_sum fun i hi ↦ (hL_Icc i hi).2
          _ = 6 * (Real.pi / 4) := by rw [Finset.sum_const, hL6, nsmul_eq_mul]; norm_num
      linarith [Real.pi_pos]
    have hmono : Real.sin (Real.pi / 6) ^ 2 ≤ Real.sin ((∑ i ∈ L, x i) / 6) ^ 2 :=
      monotoneOn_sin_sq_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], havg_le⟩ havg_ge
    rw [Real.sin_pi_div_six] at hmono
    have hge32 : 3 / 2 ≤ ∑ i : Fin 6, Real.sin (x i) ^ 2 := by
      rw [hsplit_s, hHempty, Finset.sum_empty, zero_add]
      norm_num at hjen hmono ⊢
      linarith
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · by_cases hH1 : H.card = 1
    · -- Case m = 1: one angle y in (pi/4, pi/2], five angles in [0, pi/4]
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hH1
      have hi₀_mem : i₀ ∈ H := by rw [hi₀]; exact Finset.mem_singleton_self i₀
      have hy_lo : Real.pi / 4 ≤ x i₀ := (hH_gt i₀ hi₀_mem).le
      have hy_hi : x i₀ ≤ Real.pi / 2 := (hx i₀).2
      have hL5 : L.card = 5 := by omega
      have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
      have hHsum_x : ∑ i ∈ H, x i = x i₀ := by rw [hi₀, Finset.sum_singleton]
      have hHsum_s : ∑ i ∈ H, Real.sin (x i) ^ 2 = Real.sin (x i₀) ^ 2 := by rw [hi₀, Finset.sum_singleton]
      have hLsum : Real.pi - x i₀ ≤ ∑ i ∈ L, x i := by linarith [hsplit_x, hHsum_x]
      have hjen := sum_sin_sq_ge_card_mul_avg L hLne x hL_Icc
      rw [hL5] at hjen
      have havg_ge : (Real.pi - x i₀) / 5 ≤ (∑ i ∈ L, x i) / 5 := by linarith
      have havg_le : (∑ i ∈ L, x i) / 5 ≤ Real.pi / 2 := by
        have hle5 : ∑ i ∈ L, x i ≤ 5 * (Real.pi / 4) := by
          calc ∑ i ∈ L, x i ≤ ∑ _i ∈ L, (Real.pi / 4) := Finset.sum_le_sum fun i hi ↦ (hL_Icc i hi).2
            _ = 5 * (Real.pi / 4) := by rw [Finset.sum_const, hL5, nsmul_eq_mul]; norm_num
        linarith [Real.pi_pos]
      have hmono : Real.sin ((Real.pi - x i₀) / 5) ^ 2 ≤ Real.sin ((∑ i ∈ L, x i) / 5) ^ 2 :=
        monotoneOn_sin_sq_Icc ⟨by linarith [hy_hi, Real.pi_pos], by linarith [hy_lo, Real.pi_pos]⟩
          ⟨by linarith [hy_hi, Real.pi_pos], havg_le⟩ havg_ge
      have hbranch := sin_sq_five_branch_ge hy_lo hy_hi
      have htot : Real.sin (x i₀) ^ 2 + 5 * Real.sin ((Real.pi - x i₀) / 5) ^ 2 ≤
          ∑ i : Fin 6, Real.sin (x i) ^ 2 := by
        rw [hsplit_s, hHsum_s]
        norm_num at hjen ⊢
        linarith
      exact ⟨hbranch.1.trans htot, fun hlt ↦ (hbranch.2 (hlt i₀)).trans_le htot⟩
    · by_cases hH2 : H.card = 2
      · -- Case m = 2: two angles y1, y2 in (pi/4, pi/2], four angles in [0, pi/4]
        obtain ⟨i₁, i₂, hne12, hHpair⟩ := Finset.card_eq_two.mp hH2
        have hi₁_mem : i₁ ∈ H := by rw [hHpair]; simp
        have hi₂_mem : i₂ ∈ H := by rw [hHpair]; simp
        have hy₁_lo : Real.pi / 4 ≤ x i₁ := (hH_gt i₁ hi₁_mem).le
        have hy₂_lo : Real.pi / 4 ≤ x i₂ := (hH_gt i₂ hi₂_mem).le
        have hy₁_hi : x i₁ ≤ Real.pi / 2 := (hx i₁).2
        have hy₂_hi : x i₂ ≤ Real.pi / 2 := (hx i₂).2
        have hHsum_x : ∑ i ∈ H, x i = x i₁ + x i₂ := by
          rw [hHpair, Finset.sum_pair hne12]
        have hHsum_s : ∑ i ∈ H, Real.sin (x i) ^ 2 = Real.sin (x i₁) ^ 2 + Real.sin (x i₂) ^ 2 := by
          rw [hHpair, Finset.sum_pair hne12]
        have hL4 : L.card = 4 := by omega
        have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
        have hge32 : 3 / 2 ≤ ∑ i : Fin 6, Real.sin (x i) ^ 2 := by
          rcases le_total (x i₁ + x i₂) (3 * Real.pi / 4) with hsum_le | hsum_ge
          · set s : ℝ := x i₁ + x i₂ - Real.pi / 4
            have hs_lo : Real.pi / 4 ≤ s := by dsimp [s]; linarith
            have hs_hi : s ≤ Real.pi / 2 := by dsimp [s]; linarith
            have hpair := sin_sq_pair_concave (a := Real.pi / 4) (b := s) (y₁ := x i₁) (y₂ := x i₂)
              le_rfl hs_hi ⟨hy₁_lo, by dsimp [s]; linarith⟩ ⟨hy₂_lo, by dsimp [s]; linarith⟩
              (by dsimp [s]; ring)
            rw [hsin_pi4] at hpair
            have hLsum : 3 * Real.pi / 4 - s ≤ ∑ i ∈ L, x i := by
              dsimp [s]; linarith [hsplit_x, hHsum_x]
            have hjen := sum_sin_sq_ge_card_mul_avg L hLne x hL_Icc
            rw [hL4] at hjen
            have havg_ge : (3 * Real.pi / 4 - s) / 4 ≤ (∑ i ∈ L, x i) / 4 := by linarith
            have havg_le : (∑ i ∈ L, x i) / 4 ≤ Real.pi / 2 := by
              have hle4 : ∑ i ∈ L, x i ≤ 4 * (Real.pi / 4) := by
                calc ∑ i ∈ L, x i ≤ ∑ _i ∈ L, (Real.pi / 4) := Finset.sum_le_sum fun i hi ↦ (hL_Icc i hi).2
                  _ = 4 * (Real.pi / 4) := by rw [Finset.sum_const, hL4, nsmul_eq_mul]; norm_num
              linarith [Real.pi_pos]
            have hmono : Real.sin ((3 * Real.pi / 4 - s) / 4) ^ 2 ≤ Real.sin ((∑ i ∈ L, x i) / 4) ^ 2 :=
              monotoneOn_sin_sq_Icc
                ⟨by linarith [hs_hi, Real.pi_pos], by linarith [hs_lo, Real.pi_pos]⟩
                ⟨by linarith [hs_hi, Real.pi_pos], havg_le⟩ havg_ge
            have h4 := sin_sq_four_branch_ge hs_lo hs_hi
            rw [hsplit_s, hHsum_s]
            norm_num at hjen ⊢
            linarith
          · set s : ℝ := x i₁ + x i₂ - Real.pi / 2
            have hs_lo : Real.pi / 4 ≤ s := by dsimp [s]; linarith
            have hs_hi : s ≤ Real.pi / 2 := by dsimp [s]; linarith
            have hpair := sin_sq_pair_concave (a := s) (b := Real.pi / 2) (y₁ := x i₁) (y₂ := x i₂)
              hs_lo le_rfl ⟨by dsimp [s]; linarith, hy₁_hi⟩ ⟨by dsimp [s]; linarith, hy₂_hi⟩
              (by dsimp [s]; ring)
            rw [Real.sin_pi_div_two, one_pow] at hpair
            have hsin_s : 1 / 2 ≤ Real.sin s ^ 2 := by
              rw [← hsin_pi4]
              exact monotoneOn_sin_sq_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [Real.pi_pos], hs_hi⟩ hs_lo
            have hLnn : 0 ≤ ∑ i ∈ L, Real.sin (x i) ^ 2 :=
              Finset.sum_nonneg fun i _ ↦ sq_nonneg _
            rw [hsplit_s, hHsum_s]
            linarith
        exact ⟨by linarith, fun _ ↦ by linarith⟩
      · -- Case m >= 3: at least 3 angles exceed pi/4, each contributing >= 1/2
        have hH3 : (3 : ℕ) ≤ H.card := by omega
        have hHge : (3 : ℝ) / 2 ≤ ∑ i ∈ H, Real.sin (x i) ^ 2 := by
          have hterm : ∀ i ∈ H, (1 / 2 : ℝ) ≤ Real.sin (x i) ^ 2 := fun i hi ↦ by
            rw [← hsin_pi4]
            exact monotoneOn_sin_sq_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (hx i) (hH_gt i hi).le
          calc (3 : ℝ) / 2 ≤ (H.card : ℝ) * (1 / 2 : ℝ) := by
                have h3R : (3 : ℝ) ≤ H.card := Nat.cast_le.mpr hH3
                linarith
            _ = ∑ _i ∈ H, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ H, Real.sin (x i) ^ 2 := Finset.sum_le_sum hterm
        have hLnn : 0 ≤ ∑ i ∈ L, Real.sin (x i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hge32 : 3 / 2 ≤ ∑ i : Fin 6, Real.sin (x i) ^ 2 := by
          rw [hsplit_s]; linarith
        exact ⟨by linarith, fun _ ↦ by linarith⟩

/-! ### 1.2 Concrete 3D Cube Link Configuration, Non-Abelian Bianchi Identity, and SU(2) S^3 Geodesic Bound -/

/-- A 12-edge gauge link configuration on the elementary 3D unit cube `[0, 1]^3`. -/
structure Cube3DConfig (G : Type*) where
  x00 : G
  x10 : G
  x01 : G
  x11 : G
  y00 : G
  y10 : G
  y01 : G
  y11 : G
  z00 : G
  z10 : G
  z01 : G
  z11 : G

/-- The 6 elementary plaquette holonomies of a 3D unit cube `U : Cube3DConfig G`.
    Index order: `0 = z0`, `1 = y1`, `2 = x0`, `3 = z1`, `4 = y0`, `5 = x1`. -/
def cube3DFace {G : Type*} [Group G] (U : Cube3DConfig G) : Fin 6 → G
  | 0 => U.x00 * U.y10 * U.x10⁻¹ * U.y00⁻¹
  | 1 => U.x10 * U.z11 * U.x11⁻¹ * U.z01⁻¹
  | 2 => U.y00 * U.z01 * U.y01⁻¹ * U.z00⁻¹
  | 3 => U.x01 * U.y11 * U.x11⁻¹ * U.y01⁻¹
  | 4 => U.x00 * U.z10 * U.x01⁻¹ * U.z00⁻¹
  | 5 => U.y10 * U.z11 * U.y11⁻¹ * U.z10⁻¹

/-- The 6 basepoint-transported, consistently oriented cube face holonomies at `(0,0,0)`. -/
def cube3DTransportedFace {G : Type*} [Group G] (U : Cube3DConfig G) : Fin 6 → G
  | 0 => cube3DFace U 0
  | 1 => U.y00 * cube3DFace U 1 * U.y00⁻¹
  | 2 => cube3DFace U 2
  | 3 => U.z00 * (cube3DFace U 3)⁻¹ * U.z00⁻¹
  | 4 => (cube3DFace U 4)⁻¹
  | 5 => U.x00 * (cube3DFace U 5)⁻¹ * U.x00⁻¹

/-- **Exact Non-Abelian 3D Cube Bianchi Identity (`cube3D_bianchi_identity`):**
    In ANY group `G`, the ordered product of the 6 basepoint-transported faces of a 3D unit cube
    equals the identity `1`. -/
theorem cube3D_bianchi_identity {G : Type*} [Group G] (U : Cube3DConfig G) :
    cube3DTransportedFace U 0 * cube3DTransportedFace U 1 *
    cube3DTransportedFace U 2 * cube3DTransportedFace U 3 *
    cube3DTransportedFace U 4 * cube3DTransportedFace U 5 = 1 := by
  simp only [cube3DTransportedFace, cube3DFace]
  group

/-- Normalized fundamental half-trace `(1/2) Re Tr_2(g)` on `SU2Group`. -/
def su2HalfTrace (g : SU2Group) : ℝ :=
  ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re / 2

/-- Geodesic `S^3` half-angle `arccos((1/2) Re Tr_2(g)) ∈ [0, pi]` on `SU2Group`. -/
def su2Angle (g : SU2Group) : ℝ := Real.arccos (su2HalfTrace g)

/-- Unit-normalized SO(3) / adjoint plaquette action `1 - ((1/2) Re Tr_2 g)^2 ∈ [0, 1]`. -/
def su2AdjointPlaqAction (g : SU2Group) : ℝ := 1 - su2HalfTrace g ^ 2

/-- Standard Wilson SO(3) / adjoint plaquette action `1 - (1/3) Tr_3(Ad(g)) ∈ [0, 4/3]`,
    where `Tr_3(Ad(g)) = 4 * ((1/2) Re Tr_2 g)^2 - 1`. -/
def su2WilsonAdjPlaqAction (g : SU2Group) : ℝ := 1 - (4 * su2HalfTrace g ^ 2 - 1) / 3

/-- Exact conversion factor `4/3` between Wilson SO(3) action and unit-normalized SO(3) action. -/
theorem su2WilsonAdjPlaqAction_eq (g : SU2Group) :
    su2WilsonAdjPlaqAction g = (4 / 3 : ℝ) * su2AdjointPlaqAction g := by
  unfold su2WilsonAdjPlaqAction su2AdjointPlaqAction
  ring

/-- Every `g ∈ SU(2)` has the standard Cayley-Klein quaternion form
    `g_{11} = star(g_{00})`, `g_{01} = -star(g_{10})`, and `|g_{00}|^2 + |g_{10}|^2 = 1`. -/
lemma su2_cayley_klein (g : SU2Group) :
    let a := g.1.1 0 0
    let b := g.1.1 1 0
    g.1.1 1 1 = star a ∧
    g.1.1 0 1 = -star b ∧
    Complex.normSq a + Complex.normSq b = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.1.1
  have hunit : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp g.1.2
  have hdet : M.det = 1 := g.2
  rw [Matrix.det_fin_two] at hdet
  have hcol0 := congrFun (congrFun hunit 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq] at hcol0
  have hnorm : Complex.normSq (M 0 0) + Complex.normSq (M 1 0) = 1 := by
    have hre := congrArg Complex.re hcol0
    have hns : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [Complex.add_re, hns, hns, Complex.one_re] at hre
    exact hre
  have hM_adj : M * !![M 1 1, -M 0 1; -M 1 0, M 0 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hMstar_eq : Mᴴ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    calc Mᴴ = Mᴴ * 1 := (Matrix.mul_one Mᴴ).symm
      _ = Mᴴ * (M * !![M 1 1, -M 0 1; -M 1 0, M 0 0]) := by rw [hM_adj]
      _ = (Mᴴ * M) * !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by rw [Matrix.mul_assoc]
      _ = 1 * !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by rw [hunit]
      _ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := Matrix.one_mul _
  have h00 : star (M 0 0) = M 1 1 := by
    have := congrFun (congrFun hMstar_eq 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have h10 : star (M 1 0) = -M 0 1 := by
    have := congrFun (congrFun hMstar_eq 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  exact ⟨h00.symm, by linear_combination h10, hnorm⟩

lemma su2HalfTrace_eq_re_00 (g : SU2Group) : su2HalfTrace g = (g.1.1 0 0).re := by
  have hck := su2_cayley_klein g
  unfold su2HalfTrace
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hck.1, Complex.star_def,
    Complex.add_re, Complex.conj_re]
  ring

theorem su2_halfTrace_mem_Icc (g : SU2Group) : su2HalfTrace g ∈ Set.Icc (-1) 1 := by
  rw [su2HalfTrace_eq_re_00]
  have hck := su2_cayley_klein g
  have hsq : (g.1.1 0 0).re ^ 2 ≤ 1 := by
    have hns : Complex.normSq (g.1.1 0 0) = (g.1.1 0 0).re ^ 2 + (g.1.1 0 0).im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    nlinarith [hck.2.2, hns, sq_nonneg (g.1.1 0 0).im, Complex.normSq_nonneg (g.1.1 1 0)]
  exact ⟨by nlinarith, by nlinarith⟩

theorem su2_halfTrace_conj (h g : SU2Group) : su2HalfTrace (h * g * h⁻¹) = su2HalfTrace g := by
  unfold su2HalfTrace
  have hunit : (h.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * h.1.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp h.1.2
  have hmat : ((h * g * h⁻¹ : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      h.1.1 * g.1.1 * (h.1.1)ᴴ := by
    have hinv : ((h⁻¹ : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = (h.1.1)ᴴ := by
      have h1 : (h.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * (h⁻¹ : SU2Group).1.1 = 1 := by
        rw [← su2_coe_mul, mul_inv_cancel, su2_coe_one]
      calc ((h⁻¹ : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ)
          = ((h.1.1)ᴴ * h.1.1) * (h⁻¹ : SU2Group).1.1 := by rw [hunit, Matrix.one_mul]
        _ = (h.1.1)ᴴ * (h.1.1 * (h⁻¹ : SU2Group).1.1) := by rw [Matrix.mul_assoc]
        _ = (h.1.1)ᴴ := by rw [h1, Matrix.mul_one]
    rw [su2_coe_mul, su2_coe_mul, hinv]
  rw [hmat, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

theorem su2_halfTrace_inv (g : SU2Group) : su2HalfTrace g⁻¹ = su2HalfTrace g := by
  have hunit : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g.1.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.1.2
  have hinv : ((g⁻¹ : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = (g.1.1)ᴴ := by
    have h1 : (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) * (g⁻¹ : SU2Group).1.1 = 1 := by
      rw [← su2_coe_mul, mul_inv_cancel, su2_coe_one]
    calc ((g⁻¹ : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ)
        = ((g.1.1)ᴴ * g.1.1) * (g⁻¹ : SU2Group).1.1 := by rw [hunit, Matrix.one_mul]
      _ = (g.1.1)ᴴ * (g.1.1 * (g⁻¹ : SU2Group).1.1) := by rw [Matrix.mul_assoc]
      _ = (g.1.1)ᴴ := by rw [h1, Matrix.mul_one]
  rw [su2HalfTrace_eq_re_00, su2HalfTrace_eq_re_00, hinv, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_re]

lemma su2_neg_one_mat : ((su2DiagI ^ 2 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [su2DiagI_sq_mat, matrix_one_fin2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem su2_halfTrace_neg_mul (g : SU2Group) :
    su2HalfTrace (su2DiagI ^ 2 * g) = -su2HalfTrace g := by
  rw [su2HalfTrace_eq_re_00, su2HalfTrace_eq_re_00, su2_coe_mul, su2_neg_one_mat,
    Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply, Complex.neg_re]

lemma su2_sin_sq_angle (g : SU2Group) : Real.sin (su2Angle g) ^ 2 = su2AdjointPlaqAction g := by
  unfold su2Angle su2AdjointPlaqAction
  rw [Real.sin_arccos, Real.sq_sqrt]
  have h := su2_halfTrace_mem_Icc g
  nlinarith [h.1, h.2]

/-- **`SU(2) ≅ S^3` Geodesic Triangle Inequality (`su2_angle_mul_le`):**
    For all `g, h ∈ SU(2)`, `su2Angle (g * h) ≤ su2Angle g + su2Angle h`. -/
theorem su2_angle_mul_le (g h : SU2Group) : su2Angle (g * h) ≤ su2Angle g + su2Angle h := by
  by_cases hsum : Real.pi < su2Angle g + su2Angle h
  · exact (Real.arccos_le_pi _).trans hsum.le
  · push Not at hsum
    have hck_g := su2_cayley_klein g
    have hck_h := su2_cayley_klein h
    set a := g.1.1 0 0
    set b := g.1.1 1 0
    set c := h.1.1 0 0
    set d := h.1.1 1 0
    have h00 : ((g * h : SU2Group).1.1 0 0).re =
        a.re * c.re - (a.im * c.im + b.re * d.re + b.im * d.im) := by
      rw [su2_coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hck_g.2.1]
      simp only [a, b, c, d, Complex.star_def, Complex.add_re, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      ring
    have hng : a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 - a.re ^ 2 := by
      have := hck_g.2.2
      simp only [a, b, Complex.normSq_apply] at this
      linarith
    have hnh : c.im ^ 2 + d.re ^ 2 + d.im ^ 2 = 1 - c.re ^ 2 := by
      have := hck_h.2.2
      simp only [c, d, Complex.normSq_apply] at this
      linarith
    have hcs_sq : (a.im * c.im + b.re * d.re + b.im * d.im) ^ 2 ≤
        (1 - a.re ^ 2) * (1 - c.re ^ 2) := by
      rw [← hng, ← hnh]
      nlinarith [sq_nonneg (a.im * d.re - b.re * c.im),
        sq_nonneg (a.im * d.im - b.im * c.im),
        sq_nonneg (b.re * d.im - b.im * d.re)]
    have hsin_g : Real.sin (su2Angle g) = Real.sqrt (1 - a.re ^ 2) := by
      unfold su2Angle; rw [su2HalfTrace_eq_re_00, Real.sin_arccos]
    have hsin_h : Real.sin (su2Angle h) = Real.sqrt (1 - c.re ^ 2) := by
      unfold su2Angle; rw [su2HalfTrace_eq_re_00, Real.sin_arccos]
    have hcos_g : Real.cos (su2Angle g) = a.re := by
      unfold su2Angle
      rw [Real.cos_arccos (su2_halfTrace_mem_Icc g).1 (su2_halfTrace_mem_Icc g).2,
        su2HalfTrace_eq_re_00]
    have hcos_h : Real.cos (su2Angle h) = c.re := by
      unfold su2Angle
      rw [Real.cos_arccos (su2_halfTrace_mem_Icc h).1 (su2_halfTrace_mem_Icc h).2,
        su2HalfTrace_eq_re_00]
    have hsin_prod_sq : (Real.sin (su2Angle g) * Real.sin (su2Angle h)) ^ 2 =
        (1 - a.re ^ 2) * (1 - c.re ^ 2) := by
      rw [mul_pow, hsin_g, hsin_h,
        Real.sq_sqrt (by linarith [hng, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]),
        Real.sq_sqrt (by linarith [hnh, sq_nonneg c.im, sq_nonneg d.re, sq_nonneg d.im])]
    have hsin_prod_nn : 0 ≤ Real.sin (su2Angle g) * Real.sin (su2Angle h) := by
      rw [hsin_g, hsin_h]; positivity
    have hdot_le : a.im * c.im + b.re * d.re + b.im * d.im ≤
        Real.sin (su2Angle g) * Real.sin (su2Angle h) := by
      nlinarith [hcs_sq, hsin_prod_sq, hsin_prod_nn]
    have hcos_le : Real.cos (su2Angle g + su2Angle h) ≤ su2HalfTrace (g * h) := by
      rw [Real.cos_add, hcos_g, hcos_h, su2HalfTrace_eq_re_00, h00]
      linarith
    have hcos_eq : Real.cos (su2Angle (g * h)) = su2HalfTrace (g * h) :=
      Real.cos_arccos (su2_halfTrace_mem_Icc (g * h)).1 (su2_halfTrace_mem_Icc (g * h)).2
    have hnn_sum : 0 ≤ su2Angle g + su2Angle h :=
      add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
    by_contra hlt
    push Not at hlt
    have hstrict := Real.strictAntiOn_cos ⟨hnn_sum, hsum⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt
    unfold su2Angle at hcos_eq
    linarith

/-- Weak `Z_2`-monopole cube constraint (closed boundary allowed at `Tr_2 U_p = 0`):
    there exists a sign assignment `ε : Fin 6 → Bool` of odd parity (`∏ (-1)^{ε i} = -1`)
    matching the signs of all 6 cube face half-traces (`(-1)^{ε i} * c_i ≥ 0`). -/
def IsWeakZ2MonopoleCube (U : Cube3DConfig SU2Group) : Prop :=
  ∃ ε : Fin 6 → Bool,
    (∏ i : Fin 6, if ε i then (-1 : ℤ) else 1) = -1 ∧
    ∀ i : Fin 6, 0 ≤ (if ε i then (-1 : ℝ) else 1) * su2HalfTrace (cube3DFace U i)

/-- Strict `Z_2`-monopole cube constraint: all 6 faces have nonzero trace and the product
    of their signs equals `-1`. -/
def IsStrictZ2MonopoleCube (U : Cube3DConfig SU2Group) : Prop :=
  (∀ i : Fin 6, su2HalfTrace (cube3DFace U i) ≠ 0) ∧
  (∏ i : Fin 6, if su2HalfTrace (cube3DFace U i) < 0 then (-1 : ℤ) else 1) = -1

lemma IsStrictZ2MonopoleCube.toWeak {U : Cube3DConfig SU2Group}
    (hS : IsStrictZ2MonopoleCube U) : IsWeakZ2MonopoleCube U := by
  refine ⟨fun i ↦ decide (su2HalfTrace (cube3DFace U i) < 0), ?_, fun i ↦ ?_⟩
  · simpa using hS.2
  · by_cases hlt : su2HalfTrace (cube3DFace U i) < 0
    · simp only [hlt, decide_true, ↓reduceIte]; linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith

/-- Unit-normalized 6-plaquette SO(3) cube action `∑_{p ∈ ∂c} (1 - ((1/2) Re Tr_2 U_p)^2)`. -/
def cube3DNormAction (U : Cube3DConfig SU2Group) : ℝ :=
  ∑ i : Fin 6, su2AdjointPlaqAction (cube3DFace U i)

/-- Standard Wilson 6-plaquette SO(3) cube action `∑_{p ∈ ∂c} (1 - (1/3) Tr_3(Ad(U_p)))`. -/
def cube3DWilsonAdjAction (U : Cube3DConfig SU2Group) : ℝ :=
  ∑ i : Fin 6, su2WilsonAdjPlaqAction (cube3DFace U i)

theorem cube3DWilsonAdjAction_eq (U : Cube3DConfig SU2Group) :
    cube3DWilsonAdjAction U = (4 / 3 : ℝ) * cube3DNormAction U := by
  unfold cube3DWilsonAdjAction cube3DNormAction
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ su2WilsonAdjPlaqAction_eq _

private lemma su2HalfTrace_transported (U : Cube3DConfig SU2Group) (i : Fin 6) :
    su2HalfTrace (cube3DTransportedFace U i) = su2HalfTrace (cube3DFace U i) := by
  fin_cases i
  · rfl
  · exact su2_halfTrace_conj _ _
  · rfl
  · dsimp only [cube3DTransportedFace]
    rw [su2_halfTrace_conj, su2_halfTrace_inv]; rfl
  · exact su2_halfTrace_inv _
  · dsimp only [cube3DTransportedFace]
    rw [su2_halfTrace_conj, su2_halfTrace_inv]; rfl

private lemma bool_six_parity_xor :
    ∀ a b c d e f : Bool,
      (if a then (-1 : ℤ) else 1) * (if b then -1 else 1) * (if c then -1 else 1) *
      (if d then -1 else 1) * (if e then -1 else 1) * (if f then -1 else 1) = -1 →
      xor (xor (xor (xor (xor a b) c) d) e) f = true := by
  decide

private lemma su2_signed_transported_angle_sum (U : Cube3DConfig SU2Group) (ε : Fin 6 → Bool)
    (hpar : (∏ i : Fin 6, if ε i then (-1 : ℤ) else 1) = -1) :
    let z : SU2Group := su2DiagI ^ 2
    let Ptilde : Fin 6 → SU2Group := fun i ↦ (if ε i then z else 1) * cube3DTransportedFace U i
    Real.pi ≤ ∑ i : Fin 6, su2Angle (Ptilde i) := by
  intro z Ptilde
  have hz_center : z ∈ Subgroup.center SU2Group :=
    su2_heisenberg_twist_eater_and_langlands_adjoint_duality.1.1
  have hz_sq : z * z = 1 := by
    dsimp [z]; rw [← pow_add]; exact su2DiagI_pow_four
  let sgnG : Bool → SU2Group := fun b ↦ if b then z else 1
  have hmul_b : ∀ a b : Bool, sgnG a * sgnG b = sgnG (xor a b) := fun a b ↦ by
    cases a <;> cases b <;> simp [sgnG, hz_sq]
  have hpar_bool : xor (xor (xor (xor (xor (ε 0) (ε 1)) (ε 2)) (ε 3)) (ε 4)) (ε 5) = true := by
    rw [Fin.prod_univ_six] at hpar
    exact bool_six_parity_xor (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) (ε 5) hpar
  have hprod_sgn : sgnG (ε 0) * sgnG (ε 1) * sgnG (ε 2) * sgnG (ε 3) * sgnG (ε 4) * sgnG (ε 5) = z := by
    rw [hmul_b, hmul_b, hmul_b, hmul_b, hmul_b, hpar_bool]
    rfl
  have hpull_pair : ∀ (s₁ s₂ X Y : SU2Group),
      s₂ ∈ Subgroup.center SU2Group →
      (s₁ * X) * (s₂ * Y) = (s₁ * s₂) * (X * Y) := fun s₁ s₂ X Y hs₂ ↦ by
    have hcx : X * s₂ = s₂ * X := Subgroup.mem_center_iff.mp hs₂ X
    calc (s₁ * X) * (s₂ * Y) = s₁ * ((X * s₂) * Y) := by simp only [mul_assoc]
      _ = s₁ * ((s₂ * X) * Y) := by rw [hcx]
      _ = (s₁ * s₂) * (X * Y) := by simp only [mul_assoc]
  have hsgn_center : ∀ b : Bool, sgnG b ∈ Subgroup.center SU2Group := fun b ↦ by
    cases b
    · simp [sgnG]
    · exact hz_center
  have hprod_Ptilde : Ptilde 0 * Ptilde 1 * Ptilde 2 * Ptilde 3 * Ptilde 4 * Ptilde 5 = z := by
    change (sgnG (ε 0) * cube3DTransportedFace U 0) * (sgnG (ε 1) * cube3DTransportedFace U 1) *
      (sgnG (ε 2) * cube3DTransportedFace U 2) * (sgnG (ε 3) * cube3DTransportedFace U 3) *
      (sgnG (ε 4) * cube3DTransportedFace U 4) * (sgnG (ε 5) * cube3DTransportedFace U 5) = z
    rw [hpull_pair _ _ _ _ (hsgn_center (ε 1)),
        hpull_pair _ _ _ _ (hsgn_center (ε 2)),
        hpull_pair _ _ _ _ (hsgn_center (ε 3)),
        hpull_pair _ _ _ _ (hsgn_center (ε 4)),
        hpull_pair _ _ _ _ (hsgn_center (ε 5)),
        hprod_sgn, cube3D_bianchi_identity, mul_one]
  have hz_angle : su2Angle z = Real.pi := by
    unfold su2Angle
    have htr : su2HalfTrace z = -1 := by
      rw [su2HalfTrace_eq_re_00, su2_neg_one_mat]; simp
    rw [htr, Real.arccos_neg_one]
  rw [← hz_angle, ← hprod_Ptilde, Fin.sum_univ_six]
  have h1 := su2_angle_mul_le (Ptilde 0 * Ptilde 1 * Ptilde 2 * Ptilde 3 * Ptilde 4) (Ptilde 5)
  have h2 := su2_angle_mul_le (Ptilde 0 * Ptilde 1 * Ptilde 2 * Ptilde 3) (Ptilde 4)
  have h3 := su2_angle_mul_le (Ptilde 0 * Ptilde 1 * Ptilde 2) (Ptilde 3)
  have h4 := su2_angle_mul_le (Ptilde 0 * Ptilde 1) (Ptilde 2)
  have h5 := su2_angle_mul_le (Ptilde 0) (Ptilde 1)
  linarith

/-- **Exact Lower Bound for Every Weak `Z_2`-Monopole Cube (`so3_monopole_cube_lower_bound`):**
    For EVERY `SU(2)` 12-edge configuration on a 3D unit cube satisfying the weak `Z_2`-monopole
    constraint, the unit-normalized SO(3) cube action is at least `(23 - 5 * sqrt 5) / 8`. -/
theorem so3_monopole_cube_lower_bound (U : Cube3DConfig SU2Group)
    (hM : IsWeakZ2MonopoleCube U) :
    so3MonopoleMin ≤ cube3DNormAction U := by
  obtain ⟨ε, hpar, hsign⟩ := hM
  let z : SU2Group := su2DiagI ^ 2
  let Ptilde : Fin 6 → SU2Group := fun i ↦ (if ε i then z else 1) * cube3DTransportedFace U i
  have htri : Real.pi ≤ ∑ i : Fin 6, su2Angle (Ptilde i) :=
    su2_signed_transported_angle_sum U ε hpar
  have hIcc : ∀ i : Fin 6, su2Angle (Ptilde i) ∈ Set.Icc 0 (Real.pi / 2) := fun i ↦ by
    refine ⟨Real.arccos_nonneg _, ?_⟩
    unfold su2Angle
    rw [Real.arccos_le_pi_div_two]
    have htr : su2HalfTrace (Ptilde i) =
        (if ε i then (-1 : ℝ) else 1) * su2HalfTrace (cube3DFace U i) := by
      dsimp only [Ptilde]
      cases ε i
      · simp [su2HalfTrace_transported]
      · simp [z, su2_halfTrace_neg_mul, su2HalfTrace_transported]
    rw [htr]
    exact hsign i
  have hact_eq : ∑ i : Fin 6, Real.sin (su2Angle (Ptilde i)) ^ 2 = cube3DNormAction U := by
    unfold cube3DNormAction
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [su2_sin_sq_angle]
    unfold su2AdjointPlaqAction
    have htr : su2HalfTrace (Ptilde i) ^ 2 = su2HalfTrace (cube3DFace U i) ^ 2 := by
      dsimp only [Ptilde]
      cases ε i
      · simp [su2HalfTrace_transported]
      · simp [z, su2_halfTrace_neg_mul, su2HalfTrace_transported]
    rw [htr]
  rw [← hact_eq]
  exact (sum_six_sin_sq_ge_monopole_min (fun i ↦ su2Angle (Ptilde i)) hIcc htri).1

/-- **Strict Lower Bound for Every Strict `Z_2`-Monopole Cube
    (`so3_strict_monopole_cube_strict_lower_bound`):**
    If all 6 face traces are strictly nonzero and have negative sign product, then
    `so3MonopoleMin < cube3DNormAction U` strictly! -/
theorem so3_strict_monopole_cube_strict_lower_bound (U : Cube3DConfig SU2Group)
    (hS : IsStrictZ2MonopoleCube U) :
    so3MonopoleMin < cube3DNormAction U := by
  let ε : Fin 6 → Bool := fun i ↦ decide (su2HalfTrace (cube3DFace U i) < 0)
  let z : SU2Group := su2DiagI ^ 2
  let Ptilde : Fin 6 → SU2Group := fun i ↦ (if ε i then z else 1) * cube3DTransportedFace U i
  have hpar : (∏ i : Fin 6, if ε i then (-1 : ℤ) else 1) = -1 := by simpa [ε] using hS.2
  have htri : Real.pi ≤ ∑ i : Fin 6, su2Angle (Ptilde i) :=
    su2_signed_transported_angle_sum U ε hpar
  have hpos : ∀ i : Fin 6, 0 < su2HalfTrace (Ptilde i) := fun i ↦ by
    dsimp only [Ptilde, ε]
    by_cases hlt : su2HalfTrace (cube3DFace U i) < 0
    · simp only [hlt, decide_true, ↓reduceIte, z, su2_halfTrace_neg_mul, su2HalfTrace_transported]
      linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul, su2HalfTrace_transported]
      exact lt_of_le_of_ne (not_lt.mp hlt) (hS.1 i).symm
  have hlt_pi2 : ∀ i : Fin 6, su2Angle (Ptilde i) < Real.pi / 2 := fun i ↦ by
    unfold su2Angle
    rw [Real.arccos_lt_pi_div_two]
    exact hpos i
  have hIcc : ∀ i : Fin 6, su2Angle (Ptilde i) ∈ Set.Icc 0 (Real.pi / 2) := fun i ↦
    ⟨Real.arccos_nonneg _, (hlt_pi2 i).le⟩
  have hact_eq : ∑ i : Fin 6, Real.sin (su2Angle (Ptilde i)) ^ 2 = cube3DNormAction U := by
    unfold cube3DNormAction
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [su2_sin_sq_angle]
    unfold su2AdjointPlaqAction
    have htr : su2HalfTrace (Ptilde i) ^ 2 = su2HalfTrace (cube3DFace U i) ^ 2 := by
      dsimp only [Ptilde]
      cases ε i
      · simp [su2HalfTrace_transported]
      · simp [z, su2_halfTrace_neg_mul, su2HalfTrace_transported]
    rw [htr]
  rw [← hact_eq]
  exact (sum_six_sin_sq_ge_monopole_min (fun i ↦ su2Angle (Ptilde i)) hIcc htri).2 hlt_pi2

/-! ### 1.3 Explicit Minimizing SU(2) Cube Configuration (Exact Attainment & Strict Infimum) -/

/-- Explicit diagonal `U(1) ⊂ SU(2)` rotation `diag(e^{iθ}, e^{-iθ})`. -/
def su2DiagRot (θ : ℝ) : SU2Group :=
  let w : ℂ := ⟨Real.cos θ, Real.sin θ⟩
  let wb : ℂ := ⟨Real.cos θ, -Real.sin θ⟩
  ⟨⟨!![w, 0; 0, wb], by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        matrix_conjTranspose_fin2, matrix_mul_fin2, matrix_one_fin2]
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w, wb, Complex.ext_iff]
      · constructor <;> nlinarith
      · constructor <;> nlinarith⟩,
    by
      change (!![w, (0 : ℂ); 0, wb]).det = 1
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      simp [Matrix.det_fin_two, w, wb, Complex.ext_iff]
      constructor <;> nlinarith⟩

lemma su2DiagRot_mul (θ₁ θ₂ : ℝ) :
    su2DiagRot θ₁ * su2DiagRot θ₂ = su2DiagRot (θ₁ + θ₂) := by
  rw [su2_ext_iff, su2_coe_mul]
  dsimp [su2DiagRot]
  rw [matrix_mul_fin2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Complex.ext_iff, Real.cos_add, Real.sin_add]; ring
  · simp
  · simp
  · simp [Complex.ext_iff, Real.cos_add, Real.sin_add]

lemma su2DiagRot_zero : su2DiagRot 0 = 1 := by
  rw [su2_ext_iff, su2_coe_one, matrix_one_fin2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2DiagRot, Complex.ext_iff]

lemma su2DiagRot_inv (θ : ℝ) : (su2DiagRot θ)⁻¹ = su2DiagRot (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [su2DiagRot_mul, add_neg_cancel, su2DiagRot_zero]

lemma su2HalfTrace_diagRot (θ : ℝ) : su2HalfTrace (su2DiagRot θ) = Real.cos θ := by
  rw [su2HalfTrace_eq_re_00]
  rfl

/-- Explicit 12-edge `SU(2)` 3D-cube configuration with parameter `δ`:
    5 faces have holonomy `su2DiagRot (±(pi/10 + δ/5))` and face `3` (`z = 1`) has holonomy
    `su2DiagRot (pi/2 + δ)`. At `δ = 0` this attains `so3MonopoleMin` exactly; for `0 < δ < pi/4`
    it is a strict `Z_2`-monopole converging to `so3MonopoleMin` as `δ → 0+`. -/
def monopoleMinCubeConfig (δ : ℝ) : Cube3DConfig SU2Group :=
  let θ := Real.pi / 10 + δ / 5
  { x00 := 1
    x10 := 1
    x01 := su2DiagRot θ
    x11 := su2DiagRot (-3 * θ)
    y00 := 1
    y10 := su2DiagRot θ
    y01 := su2DiagRot (-θ)
    y11 := 1
    z00 := 1
    z10 := 1
    z01 := 1
    z11 := su2DiagRot (-2 * θ) }

lemma monopoleMinCubeConfig_faces (δ : ℝ) :
    let θ := Real.pi / 10 + δ / 5
    cube3DFace (monopoleMinCubeConfig δ) 0 = su2DiagRot θ ∧
    cube3DFace (monopoleMinCubeConfig δ) 1 = su2DiagRot θ ∧
    cube3DFace (monopoleMinCubeConfig δ) 2 = su2DiagRot θ ∧
    cube3DFace (monopoleMinCubeConfig δ) 3 = su2DiagRot (Real.pi / 2 + δ) ∧
    cube3DFace (monopoleMinCubeConfig δ) 4 = su2DiagRot (-θ) ∧
    cube3DFace (monopoleMinCubeConfig δ) 5 = su2DiagRot (-θ) := by
  intro θ
  have h5 : 5 * θ = Real.pi / 2 + δ := by dsimp [θ]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cube3DFace, monopoleMinCubeConfig, θ]
  · simp only [cube3DFace, monopoleMinCubeConfig, one_mul, inv_one, mul_one, su2DiagRot_inv,
      su2DiagRot_mul]
    congr 1; ring
  · simp only [cube3DFace, monopoleMinCubeConfig, one_mul, inv_one, mul_one, su2DiagRot_inv]
    congr 1; ring
  · simp only [cube3DFace, monopoleMinCubeConfig, mul_one, su2DiagRot_inv, su2DiagRot_mul]
    congr 1; linarith
  · simp [cube3DFace, monopoleMinCubeConfig, su2DiagRot_inv, θ]
  · simp only [cube3DFace, monopoleMinCubeConfig, inv_one, mul_one, su2DiagRot_mul]
    congr 1; ring

private lemma cos_pi_div_two_add_eq (δ : ℝ) : Real.cos (Real.pi / 2 + δ) = -Real.sin δ := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

lemma monopoleMinCubeConfig_action (δ : ℝ) :
    cube3DNormAction (monopoleMinCubeConfig δ) =
      Real.cos δ ^ 2 + 5 * Real.sin (Real.pi / 10 + δ / 5) ^ 2 := by
  have hf := monopoleMinCubeConfig_faces δ
  unfold cube3DNormAction
  rw [Fin.sum_univ_six, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
  simp only [su2AdjointPlaqAction, su2HalfTrace_diagRot, Real.cos_neg, cos_pi_div_two_add_eq]
  have h1 : 1 - (-Real.sin δ) ^ 2 = Real.cos δ ^ 2 := by
    have := Real.sin_sq_add_cos_sq δ; linarith
  have h2 : 1 - Real.cos (Real.pi / 10 + δ / 5) ^ 2 = Real.sin (Real.pi / 10 + δ / 5) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 10 + δ / 5); linarith
  rw [h1, h2]
  ring

/-- **Exact Attainment of the SO(3) Monopole Minimum (`monopoleMinCubeConfig_zero_attains_min`):**
    The explicit 12-edge `SU(2)` configuration `monopoleMinCubeConfig 0` is a weak `Z_2`-monopole
    cube whose unit-normalized SO(3) action equals `(23 - 5 * sqrt 5) / 8` identically (and whose
    Wilson-normalized SO(3) action equals `(23 - 5 * sqrt 5) / 6`). -/
theorem monopoleMinCubeConfig_zero_attains_min :
    IsWeakZ2MonopoleCube (monopoleMinCubeConfig 0) ∧
    cube3DNormAction (monopoleMinCubeConfig 0) = so3MonopoleMin ∧
    cube3DWilsonAdjAction (monopoleMinCubeConfig 0) = (23 - 5 * Real.sqrt 5) / 6 := by
  have hf := monopoleMinCubeConfig_faces 0
  have hact : cube3DNormAction (monopoleMinCubeConfig 0) = so3MonopoleMin := by
    rw [monopoleMinCubeConfig_action, Real.cos_zero, one_pow, zero_div, add_zero,
      one_add_five_sin_sq_pi_div_ten]
  have hwil : cube3DWilsonAdjAction (monopoleMinCubeConfig 0) = (23 - 5 * Real.sqrt 5) / 6 := by
    rw [cube3DWilsonAdjAction_eq, hact]
    unfold so3MonopoleMin
    ring
  refine ⟨⟨fun i ↦ decide (i = 3), ?_, fun i ↦ ?_⟩, hact, hwil⟩
  · decide
  · have hcos_pos : 0 ≤ Real.cos (Real.pi / 10) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).le
    fin_cases i
    · change 0 ≤ (if decide ((0 : Fin 6) = 3) then (-1 : ℝ) else 1) *
        su2HalfTrace (cube3DFace (monopoleMinCubeConfig 0) 0)
      rw [hf.1]; simp [su2HalfTrace_diagRot, hcos_pos]
    · change 0 ≤ (if decide ((1 : Fin 6) = 3) then (-1 : ℝ) else 1) *
        su2HalfTrace (cube3DFace (monopoleMinCubeConfig 0) 1)
      rw [hf.2.1]; simp [su2HalfTrace_diagRot, hcos_pos]
    · change 0 ≤ (if decide ((2 : Fin 6) = 3) then (-1 : ℝ) else 1) *
        su2HalfTrace (cube3DFace (monopoleMinCubeConfig 0) 2)
      rw [hf.2.2.1]; simp [su2HalfTrace_diagRot, hcos_pos]
    · change 0 ≤ (if decide ((3 : Fin 6) = 3) then (-1 : ℝ) else 1) *
        su2HalfTrace (cube3DFace (monopoleMinCubeConfig 0) 3)
      rw [hf.2.2.2.1]; simp [su2HalfTrace_diagRot, Real.cos_pi_div_two]
    · change 0 ≤ (if decide ((4 : Fin 6) = 3) then (-1 : ℝ) else 1) *
        su2HalfTrace (cube3DFace (monopoleMinCubeConfig 0) 4)
      rw [hf.2.2.2.2.1]; simp [su2HalfTrace_diagRot, hcos_pos]
    · change 0 ≤ (if decide ((5 : Fin 6) = 3) then (-1 : ℝ) else 1) *
        su2HalfTrace (cube3DFace (monopoleMinCubeConfig 0) 5)
      rw [hf.2.2.2.2.2]; simp [su2HalfTrace_diagRot, hcos_pos]

/-- **Exact Infimum Over Strict `Z_2`-Monopole Cubes (`monopoleMinCubeConfig_strict_infimum`):**
    For every `ε > 0`, there is an explicit strict `Z_2`-monopole cube (all 6 face traces nonzero,
    sign product `-1`) with action strictly between `so3MonopoleMin` and `so3MonopoleMin + ε`. -/
theorem monopoleMinCubeConfig_strict_infimum {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Cube3DConfig SU2Group,
      IsStrictZ2MonopoleCube U ∧
      so3MonopoleMin < cube3DNormAction U ∧
      cube3DNormAction U < so3MonopoleMin + ε := by
  have hcont : Continuous (fun δ : ℝ ↦ cube3DNormAction (monopoleMinCubeConfig δ)) := by
    have hfun : (fun δ : ℝ ↦ cube3DNormAction (monopoleMinCubeConfig δ)) =
        fun δ ↦ Real.cos δ ^ 2 + 5 * Real.sin (Real.pi / 10 + δ / 5) ^ 2 :=
      funext monopoleMinCubeConfig_action
    rw [hfun]
    fun_prop
  have htend : Tendsto (fun δ : ℝ ↦ cube3DNormAction (monopoleMinCubeConfig δ))
      (𝓝 0) (𝓝 so3MonopoleMin) := by
    have h0 := monopoleMinCubeConfig_zero_attains_min.2.1
    rw [← h0]
    exact hcont.continuousAt
  rw [Metric.tendsto_nhds_nhds] at htend
  obtain ⟨r, hr_pos, hr⟩ := htend ε hε
  set δ : ℝ := min (r / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by positivity)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_right _ _
  have hstrict : IsStrictZ2MonopoleCube (monopoleMinCubeConfig δ) := by
    have hf := monopoleMinCubeConfig_faces δ
    have hcos_pos : 0 < Real.cos (Real.pi / 10 + δ / 5) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ_pos], by linarith [Real.pi_pos, hδ_le_pi4]⟩
    have hsin_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos, hδ_le_pi4])
    have h3_neg : su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 3) < 0 := by
      rw [hf.2.2.2.1, su2HalfTrace_diagRot, cos_pi_div_two_add_eq]; linarith
    have hother_pos : ∀ i : Fin 6, i ≠ 3 →
        0 < su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) i) := fun i hi ↦ by
      fin_cases i
      · change 0 < su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 0)
        rw [hf.1, su2HalfTrace_diagRot]; exact hcos_pos
      · change 0 < su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 1)
        rw [hf.2.1, su2HalfTrace_diagRot]; exact hcos_pos
      · change 0 < su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 2)
        rw [hf.2.2.1, su2HalfTrace_diagRot]; exact hcos_pos
      · exact absurd rfl hi
      · change 0 < su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 4)
        rw [hf.2.2.2.2.1, su2HalfTrace_diagRot, Real.cos_neg]; exact hcos_pos
      · change 0 < su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 5)
        rw [hf.2.2.2.2.2, su2HalfTrace_diagRot, Real.cos_neg]; exact hcos_pos
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 3
      · subst hi; exact h3_neg.ne
      · exact (hother_pos i hi).ne'
    · rw [Fin.prod_univ_six]
      have hn0 : ¬ su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 0) < 0 :=
        not_lt.mpr (hother_pos 0 (by decide)).le
      have hn1 : ¬ su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 1) < 0 :=
        not_lt.mpr (hother_pos 1 (by decide)).le
      have hn2 : ¬ su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 2) < 0 :=
        not_lt.mpr (hother_pos 2 (by decide)).le
      have hn4 : ¬ su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 4) < 0 :=
        not_lt.mpr (hother_pos 4 (by decide)).le
      have hn5 : ¬ su2HalfTrace (cube3DFace (monopoleMinCubeConfig δ) 5) < 0 :=
        not_lt.mpr (hother_pos 5 (by decide)).le
      simp [hn0, hn1, hn2, h3_neg, hn4, hn5]
  have hdist := hr (show dist δ 0 < r by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
  rw [Real.dist_eq] at hdist
  have hlt_eps : cube3DNormAction (monopoleMinCubeConfig δ) < so3MonopoleMin + ε := by
    linarith [(abs_lt.mp hdist).2]
  exact ⟨monopoleMinCubeConfig δ, hstrict,
    so3_strict_monopole_cube_strict_lower_bound _ hstrict, hlt_eps⟩

/-- Trivial flat identity cube (every link `1 ∈ SU(2)`). -/
def trivialCubeConfig : Cube3DConfig SU2Group :=
  { x00 := 1, x10 := 1, x01 := 1, x11 := 1,
    y00 := 1, y10 := 1, y01 := 1, y11 := 1,
    z00 := 1, z10 := 1, z01 := 1, z11 := 1 }

/-- Two-sided refusal: the flat identity cube has action `0` and is NOT a `Z_2`-monopole cube. -/
theorem trivialCubeConfig_not_monopole :
    ¬ IsWeakZ2MonopoleCube trivialCubeConfig ∧ cube3DNormAction trivialCubeConfig = 0 := by
  have hface : ∀ i : Fin 6, cube3DFace trivialCubeConfig i = 1 := fun i ↦ by
    fin_cases i <;> simp [cube3DFace, trivialCubeConfig]
  have htr : ∀ i : Fin 6, su2HalfTrace (cube3DFace trivialCubeConfig i) = 1 := fun i ↦ by
    rw [hface i, su2HalfTrace_eq_re_00, su2_coe_one]; simp
  refine ⟨?_, ?_⟩
  · rintro ⟨ε, hpar, hsign⟩
    have hall : ∀ i : Fin 6, ε i = false := fun i ↦ by
      have hi := hsign i
      rw [htr i, mul_one] at hi
      cases h : ε i
      · rfl
      · rw [h] at hi; norm_num at hi
    simp [hall] at hpar
  · unfold cube3DNormAction su2AdjointPlaqAction
    simp [htr]

end SO3MonopoleCubeMinimum

/-! ## Section 2. Open 4D Cylinder Cubical Cohomology `(b_0, b_1, b_2) = (1, 0, 0)` & Periodic Torus Contrast -/

section OpenCylinderCohomology

/-- Oriented 2-planes `(μ < ν)` in 4 dimensions (`6` planes). -/
abbrev Plane4D : Type := { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- Oriented 3-cubes `(p < q < r)` in 4 dimensions (`4` orientations). -/
abbrev CubeDir4D : Type := { t : Fin 4 × Fin 4 × Fin 4 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- Sites of the finite open 4D box / cylinder `∏_{μ < 4} {0, 1, ..., L μ}`. -/
abbrev BoxSite (L : Fin 4 → ℕ) : Type := (μ : Fin 4) → Fin (L μ + 1)

/-- Elementary 1-cells (directed links `(x, μ)` with `x_μ < L_μ`) of the finite open 4D box. -/
abbrev BoxLink (L : Fin 4 → ℕ) : Type :=
  { e : BoxSite L × Fin 4 // (e.1 e.2).val < L e.2 }

/-- Elementary 2-cells (plaquettes `(x, μ < ν)` with `x_μ < L_μ, x_ν < L_ν`) of the open 4D box. -/
abbrev BoxPlaq (L : Fin 4 → ℕ) : Type :=
  { p : BoxSite L × Plane4D //
    (p.1 p.2.1.1).val < L p.2.1.1 ∧ (p.1 p.2.1.2).val < L p.2.1.2 }

/-- Elementary 3-cells (3-cubes `(x, p < q < r)`) of the finite open 4D box. -/
abbrev BoxCube (L : Fin 4 → ℕ) : Type :=
  { c : BoxSite L × CubeDir4D //
    (c.1 c.2.1.1).val < L c.2.1.1 ∧
    (c.1 c.2.1.2.1).val < L c.2.1.2.1 ∧
    (c.1 c.2.1.2.2).val < L c.2.1.2.2 }

instance instDecidableEqBoxLink (L : Fin 4 → ℕ) : DecidableEq (BoxLink L) := inferInstance
instance instDecidableEqBoxPlaq (L : Fin 4 → ℕ) : DecidableEq (BoxPlaq L) := inferInstance
instance instDecidableEqBoxCube (L : Fin 4 → ℕ) : DecidableEq (BoxCube L) := inferInstance

/-- Projection-free constructors for `BoxLink`, `BoxPlaq`, `BoxCube`. -/
abbrev mkBoxLink {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4) (h : (x μ).val < L μ) :
    BoxLink L := ⟨(x, μ), h⟩

abbrev mkBoxPlaq {L : Fin 4 → ℕ} (x : BoxSite L) (pl : Plane4D)
    (h1 : (x pl.1.1).val < L pl.1.1) (h2 : (x pl.1.2).val < L pl.1.2) :
    BoxPlaq L := ⟨(x, pl), ⟨h1, h2⟩⟩

abbrev mkBoxCube {L : Fin 4 → ℕ} (x : BoxSite L) (cd : CubeDir4D)
    (h1 : (x cd.1.1).val < L cd.1.1)
    (h2 : (x cd.1.2.1).val < L cd.1.2.1)
    (h3 : (x cd.1.2.2).val < L cd.1.2.2) :
    BoxCube L := ⟨(x, cd), ⟨h1, h2, h3⟩⟩

/-- Standard open 4D cylinder dimensions `[0, T] × [0, 2N]^3`. -/
def openCylinderDims (T N : ℕ) : Fin 4 → ℕ := ![T, 2 * N, 2 * N, 2 * N]

/-- The origin vertex `(0, 0, 0, 0)` of `BoxSite L`. -/
def boxOrigin (L : Fin 4 → ℕ) : BoxSite L := fun _ ↦ ⟨0, Nat.succ_pos _⟩

/-- Forward unit step `x + e_μ` inside `BoxSite L` when `x_μ < L_μ`. -/
def boxStep {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4) (h : (x μ).val < L μ) : BoxSite L :=
  Function.update x μ ⟨(x μ).val + 1, Nat.succ_lt_succ h⟩

/-- Replace coordinate `μ` of `x` by `t : Fin (L μ + 1)`. -/
def boxSetCoord {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4) (t : Fin (L μ + 1)) : BoxSite L :=
  Function.update x μ t

/-- Project `x` onto the hyperplane `x_μ = 0`. -/
def boxProj {L : Fin 4 → ℕ} (μ : Fin 4) (x : BoxSite L) : BoxSite L :=
  boxSetCoord x μ ⟨0, Nat.succ_pos _⟩

lemma boxStep_apply_self {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4) (h : (x μ).val < L μ) :
    boxStep x μ h μ = ⟨(x μ).val + 1, Nat.succ_lt_succ h⟩ := by
  simp [boxStep]

lemma boxStep_apply_ne {L : Fin 4 → ℕ} (x : BoxSite L) {μ ν : Fin 4}
    (h : (x μ).val < L μ) (hne : ν ≠ μ) :
    boxStep x μ h ν = x ν := by
  simp [boxStep, hne]

lemma boxStep_comm {L : Fin 4 → ℕ} (x : BoxSite L) {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : (x μ).val < L μ) (hν : (x ν).val < L ν) :
    boxStep (boxStep x μ hμ) ν (by rw [boxStep_apply_ne x hμ hne.symm]; exact hν) =
      boxStep (boxStep x ν hν) μ (by rw [boxStep_apply_ne x hν hne]; exact hμ) := by
  funext ρ
  by_cases h1 : ρ = μ
  · subst h1; simp [boxStep, hne]
  · by_cases h2 : ρ = ν
    · subst h2; simp [boxStep, hne.symm]
    · simp [boxStep, h1, h2]

lemma boxSetCoord_apply_self {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4) (t : Fin (L μ + 1)) :
    boxSetCoord x μ t μ = t := by
  simp [boxSetCoord]

lemma boxSetCoord_apply_ne {L : Fin 4 → ℕ} (x : BoxSite L) {μ ν : Fin 4}
    (t : Fin (L μ + 1)) (hne : ν ≠ μ) :
    boxSetCoord x μ t ν = x ν := by
  simp [boxSetCoord, hne]

lemma boxStep_boxSetCoord_comm {L : Fin 4 → ℕ} (x : BoxSite L) {μ ν : Fin 4} (hne : μ ≠ ν)
    (t : Fin (L μ + 1)) (hν : (x ν).val < L ν) :
    boxStep (boxSetCoord x μ t) ν (by rw [boxSetCoord_apply_ne x t hne.symm]; exact hν) =
      boxSetCoord (boxStep x ν hν) μ t := by
  funext ρ
  by_cases h1 : ρ = μ
  · subst h1; simp [boxStep, boxSetCoord, hne]
  · by_cases h2 : ρ = ν
    · subst h2; simp [boxStep, boxSetCoord, hne.symm]
    · simp [boxStep, boxSetCoord, h1, h2]

lemma boxStep_boxSetCoord_self {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4)
    {t : ℕ} (ht : t < L μ) :
    boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ
      (by simp [boxSetCoord, ht]) =
      boxSetCoord x μ ⟨t + 1, Nat.succ_lt_succ ht⟩ := by
  funext ρ
  by_cases h1 : ρ = μ
  · subst h1; simp [boxStep, boxSetCoord]
  · simp [boxStep, boxSetCoord, h1]

lemma boxSetCoord_self {L : Fin 4 → ℕ} (x : BoxSite L) (μ : Fin 4) :
    boxSetCoord x μ (x μ) = x := by
  funext ρ
  by_cases h1 : ρ = μ
  · subst h1; simp [boxSetCoord]
  · simp [boxSetCoord, h1]

/-! ### 2.1 Cochains `C^0 → C^1 → C^2 → C^3` and `d^2 = 0` over any `AddCommGroup Z` -/

section CochainComplex

variable {L : Fin 4 → ℕ} {Z : Type*} [AddCommGroup Z]

/-- 0-coboundary `d_0 : C^0(B(L); Z) →+ C^1(B(L); Z)`. -/
def boxD0 (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (BoxSite L → Z) →+ (BoxLink L → Z) where
  toFun f e := f (boxStep e.1.1 e.1.2 e.2) - f e.1.1
  map_zero' := by funext e; simp
  map_add' f g := by funext e; simp only [Pi.add_apply]; abel

/-- 1-coboundary `d_1 : C^1(B(L); Z) →+ C^2(B(L); Z)`. -/
def boxD1 (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (BoxLink L → Z) →+ (BoxPlaq L → Z) where
  toFun ω p :=
    let x := p.1.1
    let a := p.1.2.1.1
    let b := p.1.2.1.2
    have hne : a ≠ b := ne_of_lt p.1.2.2
    (ω (mkBoxLink (boxStep x a p.2.1) b (by rw [boxStep_apply_ne x p.2.1 hne.symm]; exact p.2.2)) -
      ω (mkBoxLink x b p.2.2)) -
    (ω (mkBoxLink (boxStep x b p.2.2) a (by rw [boxStep_apply_ne x p.2.2 hne]; exact p.2.1)) -
      ω (mkBoxLink x a p.2.1))
  map_zero' := by funext p; simp
  map_add' ω₁ ω₂ := by funext p; simp only [Pi.add_apply]; abel

/-- 2-coboundary (3-cube monopole operator) `d_2 : C^2(B(L); Z) →+ C^3(B(L); Z)`. -/
def boxD2 (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (BoxPlaq L → Z) →+ (BoxCube L → Z) where
  toFun α c :=
    let x := c.1.1
    let p := c.1.2.1.1
    let q := c.1.2.1.2.1
    let r := c.1.2.1.2.2
    have hpq : p < q := c.1.2.2.1
    have hqr : q < r := c.1.2.2.2
    have hpr : p < r := hpq.trans hqr
    let plQR : Plane4D := ⟨(q, r), hqr⟩
    let plPR : Plane4D := ⟨(p, r), hpr⟩
    let plPQ : Plane4D := ⟨(p, q), hpq⟩
    (α (mkBoxPlaq (boxStep x p c.2.1) plQR
        (by rw [boxStep_apply_ne x c.2.1 (ne_of_lt hpq).symm]; exact c.2.2.1)
        (by rw [boxStep_apply_ne x c.2.1 (ne_of_lt hpr).symm]; exact c.2.2.2)) -
      α (mkBoxPlaq x plQR c.2.2.1 c.2.2.2)) -
    (α (mkBoxPlaq (boxStep x q c.2.2.1) plPR
        (by rw [boxStep_apply_ne x c.2.2.1 (ne_of_lt hpq)]; exact c.2.1)
        (by rw [boxStep_apply_ne x c.2.2.1 (ne_of_lt hqr).symm]; exact c.2.2.2)) -
      α (mkBoxPlaq x plPR c.2.1 c.2.2.2)) +
    (α (mkBoxPlaq (boxStep x r c.2.2.2) plPQ
        (by rw [boxStep_apply_ne x c.2.2.2 (ne_of_lt hpr)]; exact c.2.1)
        (by rw [boxStep_apply_ne x c.2.2.2 (ne_of_lt hqr)]; exact c.2.2.1)) -
      α (mkBoxPlaq x plPQ c.2.1 c.2.2.1))
  map_zero' := by funext c; simp
  map_add' α₁ α₂ := by funext c; simp only [Pi.add_apply]; abel

/-- **Complex Identity `d_1 ∘ d_0 = 0` (`boxD1_comp_boxD0`).** -/
theorem boxD1_comp_boxD0 (f : BoxSite L → Z) :
    boxD1 L Z (boxD0 L Z f) = 0 := by
  funext ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  change ((f (boxStep (boxStep x a ha) b _) - f (boxStep x a ha)) -
      (f (boxStep x b hb) - f x)) -
    ((f (boxStep (boxStep x b hb) a _) - f (boxStep x b hb)) -
      (f (boxStep x a ha) - f x)) = 0
  rw [boxStep_comm x hne ha hb]
  abel

/-- **Complex Identity `d_2 ∘ d_1 = 0` (`boxD2_comp_boxD1`).** -/
theorem boxD2_comp_boxD1 (ω : BoxLink L → Z) :
    boxD2 L Z (boxD1 L Z ω) = 0 := by
  funext ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  have hpr : p < r := hpq.trans hqr
  have hne_pq : p ≠ q := ne_of_lt hpq
  have hne_qr : q ≠ r := ne_of_lt hqr
  have hne_pr : p ≠ r := ne_of_lt hpr
  simp only [boxD2, boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  have h_pq :
      mkBoxLink (boxStep (boxStep x p hp) q (by rw [boxStep_apply_ne x hp hne_pq.symm]; exact hq)) r
        (by rw [boxStep_apply_ne _ _ hne_qr.symm, boxStep_apply_ne x hp hne_pr.symm]; exact hr) =
      mkBoxLink (boxStep (boxStep x q hq) p (by rw [boxStep_apply_ne x hq hne_pq]; exact hp)) r
        (by rw [boxStep_apply_ne _ _ hne_pr.symm, boxStep_apply_ne x hq hne_qr.symm]; exact hr) :=
    Subtype.ext (Prod.ext (boxStep_comm x hne_pq hp hq) rfl)
  have h_pr :
      mkBoxLink (boxStep (boxStep x p hp) r (by rw [boxStep_apply_ne x hp hne_pr.symm]; exact hr)) q
        (by rw [boxStep_apply_ne _ _ hne_qr, boxStep_apply_ne x hp hne_pq.symm]; exact hq) =
      mkBoxLink (boxStep (boxStep x r hr) p (by rw [boxStep_apply_ne x hr hne_pr]; exact hp)) q
        (by rw [boxStep_apply_ne _ _ hne_pq.symm, boxStep_apply_ne x hr hne_qr]; exact hq) :=
    Subtype.ext (Prod.ext (boxStep_comm x hne_pr hp hr) rfl)
  have h_qr :
      mkBoxLink (boxStep (boxStep x q hq) r (by rw [boxStep_apply_ne x hq hne_qr.symm]; exact hr)) p
        (by rw [boxStep_apply_ne _ _ hne_pr, boxStep_apply_ne x hq hne_pq]; exact hp) =
      mkBoxLink (boxStep (boxStep x r hr) q (by rw [boxStep_apply_ne x hr hne_qr]; exact hq)) p
        (by rw [boxStep_apply_ne _ _ hne_pq, boxStep_apply_ne x hr hne_pr]; exact hp) :=
    Subtype.ext (Prod.ext (boxStep_comm x hne_qr hq hr) rfl)
  rw [h_pq, h_pr, h_qr]
  abel

/-! ### 2.2 Per-Axis Projection & Prism Homotopy Retraction Operators -/

/-- Pullback of a 0-cochain along axis-`μ` projection `x ↦ update x μ 0`. -/
def axisProj0 (μ : Fin 4) (f : BoxSite L → Z) : BoxSite L → Z :=
  fun x ↦ f (boxProj μ x)

/-- Pullback of a 1-cochain along axis-`μ` projection (vanishes on `μ`-links). -/
def axisProj1 (μ : Fin 4) (ω : BoxLink L → Z) : BoxLink L → Z :=
  fun e ↦
    if h : e.1.2 = μ then 0
    else ω (mkBoxLink (boxProj μ e.1.1) e.1.2 (by rw [boxProj, boxSetCoord_apply_ne _ _ h]; exact e.2))

/-- Pullback of a 2-cochain along axis-`μ` projection (vanishes on plaquettes containing `μ`). -/
def axisProj2 (μ : Fin 4) (α : BoxPlaq L → Z) : BoxPlaq L → Z :=
  fun p ↦
    if h : p.1.2.1.1 = μ ∨ p.1.2.1.2 = μ then 0
    else
      have h1 : p.1.2.1.1 ≠ μ := fun he ↦ h (Or.inl he)
      have h2 : p.1.2.1.2 ≠ μ := fun he ↦ h (Or.inr he)
      α (mkBoxPlaq (boxProj μ p.1.1) p.1.2
        (by rw [boxProj, boxSetCoord_apply_ne _ _ h1]; exact p.2.1)
        (by rw [boxProj, boxSetCoord_apply_ne _ _ h2]; exact p.2.2))

/-- Pullback of a 3-cochain along axis-`μ` projection. -/
def axisProj3 (μ : Fin 4) (γ : BoxCube L → Z) : BoxCube L → Z :=
  fun c ↦
    if h : c.1.2.1.1 = μ ∨ c.1.2.1.2.1 = μ ∨ c.1.2.1.2.2 = μ then 0
    else
      have h1 : c.1.2.1.1 ≠ μ := fun he ↦ h (Or.inl he)
      have h2 : c.1.2.1.2.1 ≠ μ := fun he ↦ h (Or.inr (Or.inl he))
      have h3 : c.1.2.1.2.2 ≠ μ := fun he ↦ h (Or.inr (Or.inr he))
      γ (mkBoxCube (boxProj μ c.1.1) c.1.2
        (by rw [boxProj, boxSetCoord_apply_ne _ _ h1]; exact c.2.1)
        (by rw [boxProj, boxSetCoord_apply_ne _ _ h2]; exact c.2.2.1)
        (by rw [boxProj, boxSetCoord_apply_ne _ _ h3]; exact c.2.2.2))

/-- Signed evaluation of a 2-cochain `α` on an ordered pair `(μ, ν)` with `μ ≠ ν`. -/
def plaqSigned (α : BoxPlaq L → Z) (y : BoxSite L) {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : (y μ).val < L μ) (hν : (y ν).val < L ν) : Z :=
  if hlt : μ < ν then
    α (mkBoxPlaq y ⟨(μ, ν), hlt⟩ hμ hν)
  else
    -α (mkBoxPlaq y ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩ hν hμ)

/-- Signed evaluation of a 3-cochain `γ` on `(μ, a, b)` with `a < b` and `μ ∉ {a, b}`. -/
def cubeSigned (γ : BoxCube L → Z) (y : BoxSite L) {μ a b : Fin 4}
    (hab : a < b) (hμa : μ ≠ a) (hμb : μ ≠ b)
    (hμ : (y μ).val < L μ) (ha : (y a).val < L a) (hb : (y b).val < L b) : Z :=
  if h1 : μ < a then
    γ (mkBoxCube y ⟨(μ, a, b), ⟨h1, hab⟩⟩ hμ ha hb)
  else if h2 : μ < b then
    -γ (mkBoxCube y ⟨(a, μ, b), ⟨lt_of_le_of_ne (not_lt.mp h1) hμa.symm, h2⟩⟩ ha hμ hb)
  else
    γ (mkBoxCube y ⟨(a, b, μ), ⟨hab, lt_of_le_of_ne (not_lt.mp h2) hμb.symm⟩⟩ ha hb hμ)

/-- Per-axis degree-1 prism homotopy `h_μ^1 : C^1(B(L); Z) → C^0(B(L); Z)`. -/
def axisH1 (μ : Fin 4) (ω : BoxLink L → Z) : BoxSite L → Z :=
  fun x ↦ ∑ t ∈ Finset.range (x μ).val,
    if ht : t < L μ then
      ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ (by simp [boxSetCoord, ht]))
    else 0

/-- Per-axis degree-2 prism homotopy `h_μ^2 : C^2(B(L); Z) → C^1(B(L); Z)`. -/
def axisH2 (μ : Fin 4) (α : BoxPlaq L → Z) : BoxLink L → Z :=
  fun e ↦
    if hν : e.1.2 = μ then 0
    else
      ∑ t ∈ Finset.range (e.1.1 μ).val,
        if ht : t < L μ then
          plaqSigned α (boxSetCoord e.1.1 μ ⟨t, Nat.lt_succ_of_lt ht⟩)
            (Ne.symm hν) (by simp [boxSetCoord, ht])
            (by rw [boxSetCoord_apply_ne _ _ hν]; exact e.2)
        else 0

/-- Per-axis degree-3 prism homotopy `h_μ^3 : C^3(B(L); Z) → C^2(B(L); Z)`. -/
def axisH3 (μ : Fin 4) (γ : BoxCube L → Z) : BoxPlaq L → Z :=
  fun p ↦
    if hab : μ = p.1.2.1.1 ∨ μ = p.1.2.1.2 then 0
    else
      have hμa : μ ≠ p.1.2.1.1 := fun h ↦ hab (Or.inl h)
      have hμb : μ ≠ p.1.2.1.2 := fun h ↦ hab (Or.inr h)
      ∑ t ∈ Finset.range (p.1.1 μ).val,
        if ht : t < L μ then
          cubeSigned γ (boxSetCoord p.1.1 μ ⟨t, Nat.lt_succ_of_lt ht⟩)
            p.1.2.2 hμa hμb
            (by simp [boxSetCoord, ht])
            (by rw [boxSetCoord_apply_ne _ _ hμa.symm]; exact p.2.1)
            (by rw [boxSetCoord_apply_ne _ _ hμb.symm]; exact p.2.2)
        else 0

/-- Degree-0 per-axis telescoping identity: `h_μ^1 (d_0 f) = f - π_μ^* f`. -/
lemma axisH1_boxD0 (μ : Fin 4) (f : BoxSite L → Z) (x : BoxSite L) :
    axisH1 μ (boxD0 L Z f) x = f x - axisProj0 μ f x := by
  unfold axisH1 axisProj0 boxProj
  let g : ℕ → Z := fun t ↦
    if ht : t < L μ + 1 then f (boxSetCoord x μ ⟨t, ht⟩) else 0
  have hcongr :
      (∑ t ∈ Finset.range (x μ).val,
        if ht : t < L μ then
          boxD0 L Z f (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ (by simp [boxSetCoord, ht]))
        else 0) =
      ∑ t ∈ Finset.range (x μ).val, (g (t + 1) - g t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt : t < (x μ).val := Finset.mem_range.mp ht
    have hltL : t < L μ := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (x μ).isLt)
    have hlt1 : t + 1 < L μ + 1 := Nat.succ_lt_succ hltL
    have hlt0 : t < L μ + 1 := Nat.lt_succ_of_lt hltL
    simp only [hltL, hlt1, hlt0, ↓reduceDIte, g, boxD0, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      boxStep_boxSetCoord_self]
  rw [hcongr, Finset.sum_range_sub]
  have hxlt : (x μ).val < L μ + 1 := (x μ).isLt
  have h0lt : 0 < L μ + 1 := Nat.succ_pos _
  simp only [g, hxlt, h0lt, ↓reduceDIte, Fin.eta, boxSetCoord_self]

/-- Signed 1-coboundary identity: `(d_1 ω)_{signed}(y; μ, ν) = Δ_μ ω_ν - Δ_ν ω_μ`. -/
private lemma plaqSigned_boxD1 (ω : BoxLink L → Z) (y : BoxSite L) {μ ν : Fin 4}
    (hne : μ ≠ ν) (hμ : (y μ).val < L μ) (hν : (y ν).val < L ν) :
    plaqSigned (boxD1 L Z ω) y hne hμ hν =
      (ω (mkBoxLink (boxStep y μ hμ) ν (by rw [boxStep_apply_ne y hμ hne.symm]; exact hν)) -
        ω (mkBoxLink y ν hν)) -
      (ω (mkBoxLink (boxStep y ν hν) μ (by rw [boxStep_apply_ne y hν hne]; exact hμ)) -
        ω (mkBoxLink y μ hμ)) := by
  unfold plaqSigned
  by_cases hlt : μ < ν
  · simp only [hlt, ↓reduceDIte, boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · simp only [hlt, ↓reduceDIte, boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    abel

/-- **Per-Axis Degree-1 Homotopy Identity (`axis_homotopy_deg1`):**
    `d_0 (h_μ^1 ω) + h_μ^2 (d_1 ω) = ω - π_μ^* ω`. -/
lemma axis_homotopy_deg1 (μ : Fin 4) (ω : BoxLink L → Z) :
    boxD0 L Z (axisH1 μ ω) + axisH2 μ (boxD1 L Z ω) = ω - axisProj1 μ ω := by
  funext ⟨⟨x, ν⟩, hν⟩
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases heq : ν = μ
  · subst heq
    have h2 : axisH2 ν (boxD1 L Z ω) (mkBoxLink x ν hν) = 0 := by simp [axisH2]
    have hp : axisProj1 ν ω (mkBoxLink x ν hν) = 0 := by simp [axisProj1]
    rw [h2, hp, add_zero, sub_zero]
    dsimp only [boxD0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axisH1]
    rw [boxStep_apply_self x ν hν, Finset.sum_range_succ]
    have hprev :
        (∑ t ∈ Finset.range (x ν).val,
          if ht : t < L ν then
            ω (mkBoxLink (boxSetCoord (boxStep x ν hν) ν ⟨t, Nat.lt_succ_of_lt ht⟩) ν (by simp [boxSetCoord, ht]))
          else 0) =
        ∑ t ∈ Finset.range (x ν).val,
          if ht : t < L ν then
            ω (mkBoxLink (boxSetCoord x ν ⟨t, Nat.lt_succ_of_lt ht⟩) ν (by simp [boxSetCoord, ht]))
          else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t < L ν
      · simp only [ht, ↓reduceDIte]
        have hsite : boxSetCoord (boxStep x ν hν) ν ⟨t, Nat.lt_succ_of_lt ht⟩ =
            boxSetCoord x ν ⟨t, Nat.lt_succ_of_lt ht⟩ := by
          funext ρ; by_cases hρ : ρ = ν <;> simp [boxSetCoord, boxStep, hρ]
        simp_rw [hsite]
      · simp [ht]
    have hlast : boxSetCoord (boxStep x ν hν) ν ⟨(x ν).val, Nat.lt_succ_of_lt hν⟩ = x := by
      funext ρ; by_cases hρ : ρ = ν <;> simp [boxSetCoord, boxStep, hρ]
    rw [hprev]
    simp only [hν, ↓reduceDIte, hlast, add_sub_cancel_left]
  · have hne : μ ≠ ν := Ne.symm heq
    have hstep_mu : (boxStep x ν hν μ).val = (x μ).val := by rw [boxStep_apply_ne x hν hne]
    have hd0 : boxD0 L Z (axisH1 μ ω) (mkBoxLink x ν hν) =
        ∑ t ∈ Finset.range (x μ).val,
          if ht : t < L μ then
            ω (mkBoxLink (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ν
                (by rw [boxSetCoord_apply_ne x _ heq]; exact hν)) μ
              (by rw [boxStep_apply_ne _ _ hne]; simp [boxSetCoord, ht])) -
            ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ (by simp [boxSetCoord, ht]))
          else 0 := by
      dsimp only [boxD0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axisH1]
      rw [hstep_mu, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t < L μ
      · simp only [ht, ↓reduceDIte, boxStep_boxSetCoord_comm x hne _ hν]
      · simp [ht]
    have hh2 : axisH2 μ (boxD1 L Z ω) (mkBoxLink x ν hν) =
        ∑ t ∈ Finset.range (x μ).val,
          if ht : t < L μ then
            (ω (mkBoxLink (boxSetCoord x μ ⟨t + 1, Nat.succ_lt_succ ht⟩) ν
                (by rw [boxSetCoord_apply_ne x _ heq]; exact hν)) -
              ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ν
                (by rw [boxSetCoord_apply_ne x _ heq]; exact hν))) -
            (ω (mkBoxLink (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ν
                (by rw [boxSetCoord_apply_ne x _ heq]; exact hν)) μ
              (by rw [boxStep_apply_ne _ _ hne]; simp [boxSetCoord, ht])) -
              ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ (by simp [boxSetCoord, ht])))
          else 0 := by
      unfold axisH2
      simp only [heq, ↓reduceDIte]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t < L μ
      · simp only [ht, ↓reduceDIte, plaqSigned_boxD1, boxStep_boxSetCoord_self]
      · simp [ht]
    rw [hd0, hh2, ← Finset.sum_add_distrib]
    let g : ℕ → Z := fun t ↦
      if ht : t < L μ + 1 then
        ω (mkBoxLink (boxSetCoord x μ ⟨t, ht⟩) ν (by rw [boxSetCoord_apply_ne x _ heq]; exact hν))
      else 0
    have htele :
        (∑ t ∈ Finset.range (x μ).val,
          ((if ht : t < L μ then
              ω (mkBoxLink (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ν
                  (by rw [boxSetCoord_apply_ne x _ heq]; exact hν)) μ
                (by rw [boxStep_apply_ne _ _ hne]; simp [boxSetCoord, ht])) -
              ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ (by simp [boxSetCoord, ht]))
            else 0) +
           (if ht : t < L μ then
              (ω (mkBoxLink (boxSetCoord x μ ⟨t + 1, Nat.succ_lt_succ ht⟩) ν
                  (by rw [boxSetCoord_apply_ne x _ heq]; exact hν)) -
                ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ν
                  (by rw [boxSetCoord_apply_ne x _ heq]; exact hν))) -
              (ω (mkBoxLink (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ν
                  (by rw [boxSetCoord_apply_ne x _ heq]; exact hν)) μ
                (by rw [boxStep_apply_ne _ _ hne]; simp [boxSetCoord, ht])) -
                ω (mkBoxLink (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) μ (by simp [boxSetCoord, ht])))
            else 0))) =
        ∑ t ∈ Finset.range (x μ).val, (g (t + 1) - g t) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt : t < (x μ).val := Finset.mem_range.mp ht
      have hltL : t < L μ := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (x μ).isLt)
      have hlt1 : t + 1 < L μ + 1 := Nat.succ_lt_succ hltL
      have hlt0 : t < L μ + 1 := Nat.lt_succ_of_lt hltL
      simp only [hltL, hlt1, hlt0, ↓reduceDIte, g]
      abel
    rw [htele, Finset.sum_range_sub]
    have hxlt : (x μ).val < L μ + 1 := (x μ).isLt
    have h0lt : 0 < L μ + 1 := Nat.succ_pos _
    simp only [g, hxlt, h0lt, ↓reduceDIte, Fin.eta, boxSetCoord_self, axisProj1, heq, boxProj]

/-- Signed 2-coboundary identity:
    `(d_2 α)_{signed}(y; μ, a, b) = Δ_μ α(a,b) - Δ_a α_{signed}(μ,b) + Δ_b α_{signed}(μ,a)`. -/
private lemma cubeSigned_boxD2 (α : BoxPlaq L → Z) (y : BoxSite L) {μ a b : Fin 4}
    (hab : a < b) (hμa : μ ≠ a) (hμb : μ ≠ b)
    (hμ : (y μ).val < L μ) (ha : (y a).val < L a) (hb : (y b).val < L b) :
    cubeSigned (boxD2 L Z α) y hab hμa hμb hμ ha hb =
      (α (mkBoxPlaq (boxStep y μ hμ) ⟨(a, b), hab⟩
          (by rw [boxStep_apply_ne y hμ hμa.symm]; exact ha)
          (by rw [boxStep_apply_ne y hμ hμb.symm]; exact hb)) -
        α (mkBoxPlaq y ⟨(a, b), hab⟩ ha hb)) -
      (plaqSigned α (boxStep y a ha) hμb
          (by rw [boxStep_apply_ne y ha hμa]; exact hμ)
          (by rw [boxStep_apply_ne y ha (ne_of_lt hab).symm]; exact hb) -
        plaqSigned α y hμb hμ hb) +
      (plaqSigned α (boxStep y b hb) hμa
          (by rw [boxStep_apply_ne y hb hμb]; exact hμ)
          (by rw [boxStep_apply_ne y hb (ne_of_lt hab)]; exact ha) -
        plaqSigned α y hμa hμ ha) := by
  unfold cubeSigned plaqSigned
  by_cases h1 : μ < a
  · have h2 : μ < b := h1.trans hab
    simp only [h1, h2, ↓reduceDIte, boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · by_cases h2 : μ < b
    · simp only [h1, h2, ↓reduceDIte, boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      abel
    · simp only [h1, h2, ↓reduceDIte, boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      abel

/-- **Per-Axis Degree-2 Homotopy Identity (`axis_homotopy_deg2`):**
    `d_1 (h_μ^2 α) + h_μ^3 (d_2 α) = α - π_μ^* α`. -/
lemma axis_homotopy_deg2 (μ : Fin 4) (α : BoxPlaq L → Z) :
    boxD1 L Z (axisH2 μ α) + axisH3 μ (boxD2 L Z α) = α - axisProj2 μ α := by
  funext ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  simp only [Pi.add_apply, Pi.sub_apply]
  have hne_ab : a ≠ b := ne_of_lt hab
  by_cases ha_eq : a = μ
  · subst ha_eq
    have h3 : axisH3 a (boxD2 L Z α) (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) = 0 := by simp [axisH3]
    have hp : axisProj2 a α (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) = 0 := by simp [axisProj2]
    rw [h3, hp, add_zero, sub_zero]
    dsimp only [boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hz1 : axisH2 a α (mkBoxLink (boxStep x b hb) a (by rw [boxStep_apply_ne x hb hne_ab]; exact ha)) = 0 := by
      simp [axisH2]
    have hz2 : axisH2 a α (mkBoxLink x a ha) = 0 := by simp [axisH2]
    rw [hz1, hz2, sub_self, sub_zero]
    unfold axisH2
    simp only [hne_ab.symm, ↓reduceDIte, boxStep_apply_self x a ha, Finset.sum_range_succ]
    have hprev :
        (∑ t ∈ Finset.range (x a).val,
          if ht : t < L a then
            plaqSigned α (boxSetCoord (boxStep x a ha) a ⟨t, Nat.lt_succ_of_lt ht⟩) hne_ab
              (by simp [boxSetCoord, ht])
              (by rw [boxSetCoord_apply_ne _ _ hne_ab.symm, boxStep_apply_ne x ha hne_ab.symm]; exact hb)
          else 0) =
        ∑ t ∈ Finset.range (x a).val,
          if ht : t < L a then
            plaqSigned α (boxSetCoord x a ⟨t, Nat.lt_succ_of_lt ht⟩) hne_ab
              (by simp [boxSetCoord, ht])
              (by rw [boxSetCoord_apply_ne _ _ hne_ab.symm]; exact hb)
          else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : t < L a
      · simp only [ht, ↓reduceDIte]
        have hsite : boxSetCoord (boxStep x a ha) a ⟨t, Nat.lt_succ_of_lt ht⟩ =
            boxSetCoord x a ⟨t, Nat.lt_succ_of_lt ht⟩ := by
          funext ρ; by_cases hρ : ρ = a <;> simp [boxSetCoord, boxStep, hρ]
        simp_rw [hsite]
      · simp [ht]
    have hlast : boxSetCoord (boxStep x a ha) a ⟨(x a).val, Nat.lt_succ_of_lt ha⟩ = x := by
      funext ρ; by_cases hρ : ρ = a <;> simp [boxSetCoord, boxStep, hρ]
    rw [hprev]
    simp only [ha, ↓reduceDIte, hlast, add_sub_cancel_left, plaqSigned, hab]
  · by_cases hb_eq : b = μ
    · subst hb_eq
      have h3 : axisH3 b (boxD2 L Z α) (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) = 0 := by simp [axisH3]
      have hp : axisProj2 b α (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) = 0 := by simp [axisProj2]
      rw [h3, hp, add_zero, sub_zero]
      dsimp only [boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hz1 : axisH2 b α (mkBoxLink (boxStep x a ha) b (by rw [boxStep_apply_ne x ha hne_ab.symm]; exact hb)) = 0 := by
        simp [axisH2]
      have hz2 : axisH2 b α (mkBoxLink x b hb) = 0 := by simp [axisH2]
      rw [hz1, hz2, sub_self, zero_sub]
      unfold axisH2
      simp only [hne_ab, ↓reduceDIte, boxStep_apply_self x b hb, Finset.sum_range_succ]
      have hprev :
          (∑ t ∈ Finset.range (x b).val,
            if ht : t < L b then
              plaqSigned α (boxSetCoord (boxStep x b hb) b ⟨t, Nat.lt_succ_of_lt ht⟩) hne_ab.symm
                (by simp [boxSetCoord, ht])
                (by rw [boxSetCoord_apply_ne _ _ hne_ab, boxStep_apply_ne x hb hne_ab]; exact ha)
            else 0) =
          ∑ t ∈ Finset.range (x b).val,
            if ht : t < L b then
              plaqSigned α (boxSetCoord x b ⟨t, Nat.lt_succ_of_lt ht⟩) hne_ab.symm
                (by simp [boxSetCoord, ht])
                (by rw [boxSetCoord_apply_ne _ _ hne_ab]; exact ha)
            else 0 := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t < L b
        · simp only [ht, ↓reduceDIte]
          have hsite : boxSetCoord (boxStep x b hb) b ⟨t, Nat.lt_succ_of_lt ht⟩ =
              boxSetCoord x b ⟨t, Nat.lt_succ_of_lt ht⟩ := by
            funext ρ; by_cases hρ : ρ = b <;> simp [boxSetCoord, boxStep, hρ]
          simp_rw [hsite]
        · simp [ht]
      have hlast : boxSetCoord (boxStep x b hb) b ⟨(x b).val, Nat.lt_succ_of_lt hb⟩ = x := by
        funext ρ; by_cases hρ : ρ = b <;> simp [boxSetCoord, boxStep, hρ]
      rw [hprev]
      simp only [hb, ↓reduceDIte, hlast, add_sub_cancel_left, plaqSigned, not_lt.mpr hab.le, neg_neg]
    · -- General case: μ ∉ {a, b}
      have hμa : μ ≠ a := Ne.symm ha_eq
      have hμb : μ ≠ b := Ne.symm hb_eq
      have hnot_or : ¬ (μ = a ∨ μ = b) := by rintro (h | h) <;> [exact hμa h; exact hμb h]
      have hnot_or' : ¬ (a = μ ∨ b = μ) := by rintro (h | h) <;> [exact ha_eq h; exact hb_eq h]
      have hstep_a_mu : (boxStep x a ha μ).val = (x μ).val := by rw [boxStep_apply_ne x ha hμa]
      have hstep_b_mu : (boxStep x b hb μ).val = (x μ).val := by rw [boxStep_apply_ne x hb hμb]
      have hd1 : boxD1 L Z (axisH2 μ α) (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) =
          ∑ t ∈ Finset.range (x μ).val,
            if ht : t < L μ then
              (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) a
                  (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)) hμb
                  (by rw [boxStep_apply_ne _ _ hμa]; simp [boxSetCoord, ht])
                  (by rw [boxStep_apply_ne _ _ hne_ab.symm, boxSetCoord_apply_ne x _ hb_eq]; exact hb) -
                plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμb
                  (by simp [boxSetCoord, ht])
                  (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) -
              (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) b
                  (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) hμa
                  (by rw [boxStep_apply_ne _ _ hμb]; simp [boxSetCoord, ht])
                  (by rw [boxStep_apply_ne _ _ hne_ab, boxSetCoord_apply_ne x _ ha_eq]; exact ha) -
                plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμa
                  (by simp [boxSetCoord, ht])
                  (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha))
            else 0 := by
        dsimp only [boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axisH2]
        simp only [ha_eq, hb_eq, ↓reduceDIte, hstep_a_mu, hstep_b_mu]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t < L μ
        · simp only [ht, ↓reduceDIte, boxStep_boxSetCoord_comm x hμa _ ha,
            boxStep_boxSetCoord_comm x hμb _ hb]
        · simp [ht]
      have hh3 : axisH3 μ (boxD2 L Z α) (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) =
          ∑ t ∈ Finset.range (x μ).val,
            if ht : t < L μ then
              (α (mkBoxPlaq (boxSetCoord x μ ⟨t + 1, Nat.succ_lt_succ ht⟩) ⟨(a, b), hab⟩
                  (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)
                  (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) -
                α (mkBoxPlaq (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ⟨(a, b), hab⟩
                  (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)
                  (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb))) -
              (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) a
                  (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)) hμb
                  (by rw [boxStep_apply_ne _ _ hμa]; simp [boxSetCoord, ht])
                  (by rw [boxStep_apply_ne _ _ hne_ab.symm, boxSetCoord_apply_ne x _ hb_eq]; exact hb) -
                plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμb
                  (by simp [boxSetCoord, ht])
                  (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) +
              (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) b
                  (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) hμa
                  (by rw [boxStep_apply_ne _ _ hμb]; simp [boxSetCoord, ht])
                  (by rw [boxStep_apply_ne _ _ hne_ab, boxSetCoord_apply_ne x _ ha_eq]; exact ha) -
                plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμa
                  (by simp [boxSetCoord, ht])
                  (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha))
            else 0 := by
        unfold axisH3
        simp only [hnot_or, ↓reduceDIte]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t < L μ
        · simp only [ht, ↓reduceDIte, cubeSigned_boxD2, boxStep_boxSetCoord_self]
        · simp [ht]
      rw [hd1, hh3, ← Finset.sum_add_distrib]
      let g : ℕ → Z := fun t ↦
        if ht : t < L μ + 1 then
          α (mkBoxPlaq (boxSetCoord x μ ⟨t, ht⟩) ⟨(a, b), hab⟩
            (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)
            (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb))
        else 0
      have htele :
          (∑ t ∈ Finset.range (x μ).val,
            ((if ht : t < L μ then
                (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) a
                    (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)) hμb
                    (by rw [boxStep_apply_ne _ _ hμa]; simp [boxSetCoord, ht])
                    (by rw [boxStep_apply_ne _ _ hne_ab.symm, boxSetCoord_apply_ne x _ hb_eq]; exact hb) -
                  plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμb
                    (by simp [boxSetCoord, ht])
                    (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) -
                (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) b
                    (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) hμa
                    (by rw [boxStep_apply_ne _ _ hμb]; simp [boxSetCoord, ht])
                    (by rw [boxStep_apply_ne _ _ hne_ab, boxSetCoord_apply_ne x _ ha_eq]; exact ha) -
                  plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμa
                    (by simp [boxSetCoord, ht])
                    (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha))
              else 0) +
             (if ht : t < L μ then
                (α (mkBoxPlaq (boxSetCoord x μ ⟨t + 1, Nat.succ_lt_succ ht⟩) ⟨(a, b), hab⟩
                    (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)
                    (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) -
                  α (mkBoxPlaq (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) ⟨(a, b), hab⟩
                    (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)
                    (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb))) -
                (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) a
                    (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha)) hμb
                    (by rw [boxStep_apply_ne _ _ hμa]; simp [boxSetCoord, ht])
                    (by rw [boxStep_apply_ne _ _ hne_ab.symm, boxSetCoord_apply_ne x _ hb_eq]; exact hb) -
                  plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμb
                    (by simp [boxSetCoord, ht])
                    (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) +
                (plaqSigned α (boxStep (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) b
                    (by rw [boxSetCoord_apply_ne x _ hb_eq]; exact hb)) hμa
                    (by rw [boxStep_apply_ne _ _ hμb]; simp [boxSetCoord, ht])
                    (by rw [boxStep_apply_ne _ _ hne_ab, boxSetCoord_apply_ne x _ ha_eq]; exact ha) -
                  plaqSigned α (boxSetCoord x μ ⟨t, Nat.lt_succ_of_lt ht⟩) hμa
                    (by simp [boxSetCoord, ht])
                    (by rw [boxSetCoord_apply_ne x _ ha_eq]; exact ha))
              else 0))) =
          ∑ t ∈ Finset.range (x μ).val, (g (t + 1) - g t) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlt : t < (x μ).val := Finset.mem_range.mp ht
        have hltL : t < L μ := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (x μ).isLt)
        have hlt1 : t + 1 < L μ + 1 := Nat.succ_lt_succ hltL
        have hlt0 : t < L μ + 1 := Nat.lt_succ_of_lt hltL
        simp only [hltL, hlt1, hlt0, ↓reduceDIte, g]
        abel
      rw [htele, Finset.sum_range_sub]
      have hxlt : (x μ).val < L μ + 1 := (x μ).isLt
      have h0lt : 0 < L μ + 1 := Nat.succ_pos _
      simp only [g, hxlt, h0lt, ↓reduceDIte, Fin.eta, boxSetCoord_self, axisProj2, hnot_or', boxProj]

/-! ### 2.3 Cochain-Map Commutation of `axisProj` and Composed Total Retractions `s_1, s_2, s_3` -/

lemma boxD0_axisProj0 (μ : Fin 4) (f : BoxSite L → Z) :
    boxD0 L Z (axisProj0 μ f) = axisProj1 μ (boxD0 L Z f) := by
  funext ⟨⟨x, ν⟩, hν⟩
  by_cases h : ν = μ
  · subst h
    have hproj : boxProj ν (boxStep x ν hν) = boxProj ν x := by
      funext ρ; by_cases hρ : ρ = ν <;> simp [boxProj, boxSetCoord, boxStep, hρ]
    simp [boxD0, axisProj0, axisProj1, hproj]
  · have hproj : boxProj μ (boxStep x ν hν) =
        boxStep (boxProj μ x) ν (by rw [boxProj, boxSetCoord_apply_ne x _ h]; exact hν) :=
      (boxStep_boxSetCoord_comm x (Ne.symm h) ⟨0, Nat.succ_pos _⟩ hν).symm
    simp [boxD0, axisProj0, axisProj1, h, hproj]

lemma boxD1_axisProj1 (μ : Fin 4) (ω : BoxLink L → Z) :
    boxD1 L Z (axisProj1 μ ω) = axisProj2 μ (boxD1 L Z ω) := by
  funext ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  by_cases ha_eq : a = μ
  · subst ha_eq
    have hproj : boxProj a (boxStep x a ha) = boxProj a x := by
      funext ρ; by_cases hρ : ρ = a <;> simp [boxProj, boxSetCoord, boxStep, hρ]
    simp [boxD1, axisProj1, axisProj2, hne.symm, hproj]
  · by_cases hb_eq : b = μ
    · subst hb_eq
      have hproj : boxProj b (boxStep x b hb) = boxProj b x := by
        funext ρ; by_cases hρ : ρ = b <;> simp [boxProj, boxSetCoord, boxStep, hρ]
      simp [boxD1, axisProj1, axisProj2, hne, hproj]
    · have hpa : boxProj μ (boxStep x a ha) =
          boxStep (boxProj μ x) a (by rw [boxProj, boxSetCoord_apply_ne x _ ha_eq]; exact ha) :=
        (boxStep_boxSetCoord_comm x (Ne.symm ha_eq) ⟨0, Nat.succ_pos _⟩ ha).symm
      have hpb : boxProj μ (boxStep x b hb) =
          boxStep (boxProj μ x) b (by rw [boxProj, boxSetCoord_apply_ne x _ hb_eq]; exact hb) :=
        (boxStep_boxSetCoord_comm x (Ne.symm hb_eq) ⟨0, Nat.succ_pos _⟩ hb).symm
      simp [boxD1, axisProj1, axisProj2, ha_eq, hb_eq, hpa, hpb]

lemma boxD2_axisProj2 (μ : Fin 4) (α : BoxPlaq L → Z) :
    boxD2 L Z (axisProj2 μ α) = axisProj3 μ (boxD2 L Z α) := by
  funext ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  have hpr : p < r := hpq.trans hqr
  by_cases hp_eq : p = μ
  · subst hp_eq
    have hproj : boxProj p (boxStep x p hp) = boxProj p x := by
      funext ρ; by_cases hρ : ρ = p <;> simp [boxProj, boxSetCoord, boxStep, hρ]
    have hnq : ¬ (q = p ∨ r = p) := by
      rintro (h | h) <;> [exact (ne_of_lt hpq).symm h; exact (ne_of_lt hpr).symm h]
    simp [boxD2, axisProj2, axisProj3, hproj, hnq]
  · by_cases hq_eq : q = μ
    · subst hq_eq
      have hproj : boxProj q (boxStep x q hq) = boxProj q x := by
        funext ρ; by_cases hρ : ρ = q <;> simp [boxProj, boxSetCoord, boxStep, hρ]
      have hnp : ¬ (p = q ∨ r = q) := by
        rintro (h | h) <;> [exact (ne_of_lt hpq) h; exact (ne_of_lt hqr).symm h]
      simp [boxD2, axisProj2, axisProj3, hproj, hnp]
    · by_cases hr_eq : r = μ
      · subst hr_eq
        have hproj : boxProj r (boxStep x r hr) = boxProj r x := by
          funext ρ; by_cases hρ : ρ = r <;> simp [boxProj, boxSetCoord, boxStep, hρ]
        have hnpq : ¬ (p = r ∨ q = r) := by
          rintro (h | h) <;> [exact (ne_of_lt hpr) h; exact (ne_of_lt hqr) h]
        simp [boxD2, axisProj2, axisProj3, hproj, hnpq]
      · have hpp : boxProj μ (boxStep x p hp) =
            boxStep (boxProj μ x) p (by rw [boxProj, boxSetCoord_apply_ne x _ hp_eq]; exact hp) :=
          (boxStep_boxSetCoord_comm x (Ne.symm hp_eq) ⟨0, Nat.succ_pos _⟩ hp).symm
        have hpq' : boxProj μ (boxStep x q hq) =
            boxStep (boxProj μ x) q (by rw [boxProj, boxSetCoord_apply_ne x _ hq_eq]; exact hq) :=
          (boxStep_boxSetCoord_comm x (Ne.symm hq_eq) ⟨0, Nat.succ_pos _⟩ hq).symm
        have hpr' : boxProj μ (boxStep x r hr) =
            boxStep (boxProj μ x) r (by rw [boxProj, boxSetCoord_apply_ne x _ hr_eq]; exact hr) :=
          (boxStep_boxSetCoord_comm x (Ne.symm hr_eq) ⟨0, Nat.succ_pos _⟩ hr).symm
        simp [boxD2, axisProj2, axisProj3, hp_eq, hq_eq, hr_eq, hpp, hpq', hpr']

lemma axisProj_all_zero_site (x : BoxSite L) :
    boxProj 0 (boxProj 1 (boxProj 2 (boxProj 3 x))) = boxOrigin L := by
  funext μ
  fin_cases μ <;> simp [boxProj, boxSetCoord, boxOrigin]

lemma axisProj_all_zero_1 (ω : BoxLink L → Z) :
    axisProj1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω))) = 0 := by
  funext ⟨⟨x, μ⟩, hμ⟩
  fin_cases μ <;> simp [axisProj1]

lemma axisProj_all_zero_2 (α : BoxPlaq L → Z) :
    axisProj2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α))) = 0 := by
  funext ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, h⟩
  fin_cases a <;> fin_cases b <;> simp [axisProj2]

/-- Explicit total discrete Poincare homotopy retraction `s_1 : C^1(B(L); Z) → C^0(B(L); Z)`. -/
def boxHomotopy1 (ω : BoxLink L → Z) : BoxSite L → Z :=
  axisH1 0 ω +
  axisH1 1 (axisProj1 0 ω) +
  axisH1 2 (axisProj1 1 (axisProj1 0 ω)) +
  axisH1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω)))

/-- Explicit total discrete Poincare homotopy retraction `s_2 : C^2(B(L); Z) → C^1(B(L); Z)`. -/
def boxHomotopy2 (α : BoxPlaq L → Z) : BoxLink L → Z :=
  axisH2 0 α +
  axisH2 1 (axisProj2 0 α) +
  axisH2 2 (axisProj2 1 (axisProj2 0 α)) +
  axisH2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α)))

/-- Explicit total discrete Poincare homotopy retraction `s_3 : C^3(B(L); Z) → C^2(B(L); Z)`. -/
def boxHomotopy3 (γ : BoxCube L → Z) : BoxPlaq L → Z :=
  axisH3 0 γ +
  axisH3 1 (axisProj3 0 γ) +
  axisH3 2 (axisProj3 1 (axisProj3 0 γ)) +
  axisH3 3 (axisProj3 2 (axisProj3 1 (axisProj3 0 γ)))

/-- **Total Degree-0 Homotopy Contraction (`box_homotopy_deg0`):**
    `s_1 (d_0 f) x = f x - f 0` for every 0-cochain `f` and site `x`. -/
theorem box_homotopy_deg0 (f : BoxSite L → Z) (x : BoxSite L) :
    boxHomotopy1 (boxD0 L Z f) x = f x - f (boxOrigin L) := by
  unfold boxHomotopy1
  simp only [Pi.add_apply, ← boxD0_axisProj0, axisH1_boxD0]
  have h0 : axisProj0 3 (axisProj0 2 (axisProj0 1 (axisProj0 0 f))) x = f (boxOrigin L) := by
    unfold axisProj0
    rw [axisProj_all_zero_site]
  rw [h0]
  abel

/-- **Total Degree-1 Homotopy Retraction (`box_homotopy_deg1`):**
    `d_0 (s_1 ω) + s_2 (d_1 ω) = ω` for every 1-cochain `ω`. -/
theorem box_homotopy_deg1 (ω : BoxLink L → Z) :
    boxD0 L Z (boxHomotopy1 ω) + boxHomotopy2 (boxD1 L Z ω) = ω := by
  unfold boxHomotopy1 boxHomotopy2
  rw [map_add, map_add, map_add]
  have e0 := axis_homotopy_deg1 0 ω
  have e1 := axis_homotopy_deg1 1 (axisProj1 0 ω)
  have e2 := axis_homotopy_deg1 2 (axisProj1 1 (axisProj1 0 ω))
  have e3 := axis_homotopy_deg1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω)))
  rw [boxD1_axisProj1] at e1 e2 e3
  rw [boxD1_axisProj1] at e2 e3
  rw [boxD1_axisProj1] at e3
  have hz := axisProj_all_zero_1 ω
  calc (boxD0 L Z (axisH1 0 ω) + boxD0 L Z (axisH1 1 (axisProj1 0 ω)) +
        boxD0 L Z (axisH1 2 (axisProj1 1 (axisProj1 0 ω))) +
        boxD0 L Z (axisH1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω))))) +
       (axisH2 0 (boxD1 L Z ω) + axisH2 1 (axisProj2 0 (boxD1 L Z ω)) +
        axisH2 2 (axisProj2 1 (axisProj2 0 (boxD1 L Z ω))) +
        axisH2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 (boxD1 L Z ω)))))
      = (boxD0 L Z (axisH1 0 ω) + axisH2 0 (boxD1 L Z ω)) +
        (boxD0 L Z (axisH1 1 (axisProj1 0 ω)) + axisH2 1 (axisProj2 0 (boxD1 L Z ω))) +
        (boxD0 L Z (axisH1 2 (axisProj1 1 (axisProj1 0 ω))) +
          axisH2 2 (axisProj2 1 (axisProj2 0 (boxD1 L Z ω)))) +
        (boxD0 L Z (axisH1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω)))) +
          axisH2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 (boxD1 L Z ω))))) := by abel
    _ = (ω - axisProj1 0 ω) +
        (axisProj1 0 ω - axisProj1 1 (axisProj1 0 ω)) +
        (axisProj1 1 (axisProj1 0 ω) - axisProj1 2 (axisProj1 1 (axisProj1 0 ω))) +
        (axisProj1 2 (axisProj1 1 (axisProj1 0 ω)) -
          axisProj1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω)))) := by rw [e0, e1, e2, e3]
    _ = ω - axisProj1 3 (axisProj1 2 (axisProj1 1 (axisProj1 0 ω))) := by abel
    _ = ω := by rw [hz, sub_zero]

/-- **Total Degree-2 Homotopy Retraction (`box_homotopy_deg2`):**
    `d_1 (s_2 α) + s_3 (d_2 α) = α` for every 2-cochain `α`. -/
theorem box_homotopy_deg2 (α : BoxPlaq L → Z) :
    boxD1 L Z (boxHomotopy2 α) + boxHomotopy3 (boxD2 L Z α) = α := by
  unfold boxHomotopy2 boxHomotopy3
  rw [map_add, map_add, map_add]
  have e0 := axis_homotopy_deg2 0 α
  have e1 := axis_homotopy_deg2 1 (axisProj2 0 α)
  have e2 := axis_homotopy_deg2 2 (axisProj2 1 (axisProj2 0 α))
  have e3 := axis_homotopy_deg2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α)))
  rw [boxD2_axisProj2] at e1 e2 e3
  rw [boxD2_axisProj2] at e2 e3
  rw [boxD2_axisProj2] at e3
  have hz := axisProj_all_zero_2 α
  calc (boxD1 L Z (axisH2 0 α) + boxD1 L Z (axisH2 1 (axisProj2 0 α)) +
        boxD1 L Z (axisH2 2 (axisProj2 1 (axisProj2 0 α))) +
        boxD1 L Z (axisH2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α))))) +
       (axisH3 0 (boxD2 L Z α) + axisH3 1 (axisProj3 0 (boxD2 L Z α)) +
        axisH3 2 (axisProj3 1 (axisProj3 0 (boxD2 L Z α))) +
        axisH3 3 (axisProj3 2 (axisProj3 1 (axisProj3 0 (boxD2 L Z α)))))
      = (boxD1 L Z (axisH2 0 α) + axisH3 0 (boxD2 L Z α)) +
        (boxD1 L Z (axisH2 1 (axisProj2 0 α)) + axisH3 1 (axisProj3 0 (boxD2 L Z α))) +
        (boxD1 L Z (axisH2 2 (axisProj2 1 (axisProj2 0 α))) +
          axisH3 2 (axisProj3 1 (axisProj3 0 (boxD2 L Z α)))) +
        (boxD1 L Z (axisH2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α)))) +
          axisH3 3 (axisProj3 2 (axisProj3 1 (axisProj3 0 (boxD2 L Z α))))) := by abel
    _ = (α - axisProj2 0 α) +
        (axisProj2 0 α - axisProj2 1 (axisProj2 0 α)) +
        (axisProj2 1 (axisProj2 0 α) - axisProj2 2 (axisProj2 1 (axisProj2 0 α))) +
        (axisProj2 2 (axisProj2 1 (axisProj2 0 α)) -
          axisProj2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α)))) := by rw [e0, e1, e2, e3]
    _ = α - axisProj2 3 (axisProj2 2 (axisProj2 1 (axisProj2 0 α))) := by abel
    _ = α := by rw [hz, sub_zero]

/-! ### 2.4 Cohomology Groups `H^0 ≅ Z`, `H^1 = 0`, `H^2 = 0`, and Betti Numbers `(1, 0, 0)` -/

/-- `H^0(B(L); Z) = ker d_0`. -/
abbrev BoxH0 (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] : Type _ :=
  (boxD0 L Z).ker

/-- `H^1(B(L); Z) = ker d_1 / im d_0`. -/
abbrev BoxH1 (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] : Type _ :=
  (boxD1 L Z).ker ⧸ ((boxD0 L Z).range.comap (boxD1 L Z).ker.subtype)

/-- `H^2(B(L); Z) = ker d_2 / im d_1`. -/
abbrev BoxH2 (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] : Type _ :=
  (boxD2 L Z).ker ⧸ ((boxD1 L Z).range.comap (boxD2 L Z).ker.subtype)

/-- **`H^0(B(L); Z) ≃+ Z` (`box_H0_equiv`):**
    The connected open 4D cylinder has `b_0 = 1`: every 0-cocycle is constant. -/
def box_H0_equiv (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] : BoxH0 L Z ≃+ Z where
  toFun f := f.1 (boxOrigin L)
  invFun z := ⟨fun _ ↦ z, by rw [AddMonoidHom.mem_ker]; funext e; simp [boxD0]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    have hf : boxD0 L Z f.1 = 0 := AddMonoidHom.mem_ker.mp f.2
    have h0 := box_homotopy_deg0 f.1 x
    rw [hf] at h0
    have hzero : boxHomotopy1 (0 : BoxLink L → Z) x = 0 := by
      simp [boxHomotopy1, axisH1, axisProj1]
    rw [hzero] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **`H^1(B(L); Z) = 0` (`box_H1_exact`):**
    Every closed 1-cochain on the open 4D cylinder is exact (`ω = d_0 (s_1 ω)`). -/
theorem box_H1_exact (ω : BoxLink L → Z) (hω : boxD1 L Z ω = 0) :
    boxD0 L Z (boxHomotopy1 ω) = ω := by
  have h := box_homotopy_deg1 ω
  have hzero : boxHomotopy2 (0 : BoxPlaq L → Z) = 0 := by
    funext e; simp [boxHomotopy2, axisH2, axisProj2, plaqSigned]
  rw [hω, hzero, add_zero] at h
  exact h

/-- **`H^1(B(L); Z) = 0` (`box_H1_subsingleton`):**
    `BoxH1 L Z` is a subsingleton (cardinality `1`, Betti number `b_1 = 0`). -/
theorem box_H1_subsingleton (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    Subsingleton (BoxH1 L Z) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨⟨ω₁, hω₁⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨⟨ω₂, hω₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [QuotientAddGroup.eq]
  change (-ω₁ + ω₂) ∈ (boxD0 L Z).range
  refine ⟨boxHomotopy1 (-ω₁ + ω₂), box_H1_exact (-ω₁ + ω₂) ?_⟩
  rw [map_add, map_neg, AddMonoidHom.mem_ker.mp hω₁, AddMonoidHom.mem_ker.mp hω₂, neg_zero, add_zero]

/-- **`H^2(B(L); Z) = 0` (`box_H2_exact`):**
    Every closed 2-cocycle flux sheet `α` on the open 4D cylinder is an exact 1-coboundary
    `α = d_1 (s_2 α)`! -/
theorem box_H2_exact (α : BoxPlaq L → Z) (hα : boxD2 L Z α = 0) :
    boxD1 L Z (boxHomotopy2 α) = α := by
  have h := box_homotopy_deg2 α
  have hzero : boxHomotopy3 (0 : BoxCube L → Z) = 0 := by
    funext p; simp [boxHomotopy3, axisH3, axisProj3, cubeSigned]
  rw [hα, hzero, add_zero] at h
  exact h

/-- **`H^2(B(L); Z) = 0` (`box_H2_subsingleton`):**
    `BoxH2 L Z` is a subsingleton (cardinality `1`, Betti number `b_2 = 0`). -/
theorem box_H2_subsingleton (L : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    Subsingleton (BoxH2 L Z) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨⟨α₁, hα₁⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨⟨α₂, hα₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [QuotientAddGroup.eq]
  change (-α₁ + α₂) ∈ (boxD1 L Z).range
  refine ⟨boxHomotopy2 (-α₁ + α₂), box_H2_exact (-α₁ + α₂) ?_⟩
  rw [map_add, map_neg, AddMonoidHom.mem_ker.mp hα₁, AddMonoidHom.mem_ker.mp hα₂, neg_zero, add_zero]

/-- **Open 4D Cylinder Betti Numbers `(b_0, b_1, b_2) = (1, 0, 0)` over ANY Finite Abelian
    Coefficient Group `Z` (including `ZMod m` and Klein four-group `ZMod 2 × ZMod 2`):**
    `|H^0| = |Z|`, `|H^1| = 1`, `|H^2| = 1`, and over `ZMod 2` the `F_2`-cardinalities are
    `(2^1, 2^0, 2^0) = (2, 1, 1)`. -/
theorem openCylinder_cohomology_cardinalities (L : Fin 4 → ℕ) (Z : Type*)
    [AddCommGroup Z] [Fintype Z] :
    Nat.card (BoxH0 L Z) = Fintype.card Z ∧
    Nat.card (BoxH1 L Z) = 1 ∧
    Nat.card (BoxH2 L Z) = 1 := by
  have : Subsingleton (BoxH1 L Z) := box_H1_subsingleton L Z
  have : Subsingleton (BoxH2 L Z) := box_H2_subsingleton L Z
  refine ⟨?_, Nat.card_unique, Nat.card_unique⟩
  rw [Nat.card_congr (box_H0_equiv L Z).toEquiv, Nat.card_eq_fintype_card]

/-- Explicit specialization to `[0, T] × [0, 2N]^3` with `ZMod m` and Klein four-group
    `ZMod 2 × ZMod 2` coefficients: `(b_0, b_1, b_2) = (1, 0, 0)`. -/
theorem openCylinder_zmod_and_klein4_trivial (T N m : ℕ) [NeZero m] :
    let L := openCylinderDims T N
    Nonempty (BoxH0 L (ZMod m) ≃+ ZMod m) ∧
    Subsingleton (BoxH1 L (ZMod m)) ∧
    Subsingleton (BoxH2 L (ZMod m)) ∧
    Nonempty (BoxH0 L (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2)) ∧
    Subsingleton (BoxH1 L (ZMod 2 × ZMod 2)) ∧
    Subsingleton (BoxH2 L (ZMod 2 × ZMod 2)) :=
  ⟨⟨box_H0_equiv _ _⟩, box_H1_subsingleton _ _, box_H2_subsingleton _ _,
   ⟨box_H0_equiv _ _⟩, box_H1_subsingleton _ _, box_H2_subsingleton _ _⟩

end CochainComplex

/-! ### 2.5 Two-Sided Contrast: Periodic 4-Torus `T^4(N)` Has `H^2(T^4; Z) ≠ 0` (`|H^2| ≥ |Z|^6`) -/

section PeriodicTorusContrast

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Z : Type*} [AddCommGroup Z]

/-- Elementary 3-cubes on the periodic 4-torus `Site4D N`. -/
abbrev Cube4D (N : Fin 4 → ℕ) : Type := Site4D N × CubeDir4D

/-- Periodic-torus 1-coboundary `d_1^{T^4} : C^1(T^4; Z) →+ C^2(T^4; Z)`. -/
def torusD1 (N : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (Link4D N → Z) →+ (Plaquette4D N → Z) where
  toFun ω p :=
    let x := p.1
    let a := p.2.1.1
    let b := p.2.1.2
    (ω (shiftSite4D x a, b) - ω (x, b)) - (ω (shiftSite4D x b, a) - ω (x, a))
  map_zero' := by funext p; simp
  map_add' ω₁ ω₂ := by funext p; simp only [Pi.add_apply]; abel

/-- Periodic-torus 2-coboundary `d_2^{T^4} : C^2(T^4; Z) →+ C^3(T^4; Z)`. -/
def torusD2 (N : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (Plaquette4D N → Z) →+ (Cube4D N → Z) where
  toFun α c :=
    let x := c.1
    let p := c.2.1.1
    let q := c.2.1.2.1
    let r := c.2.1.2.2
    let plQR : Plane4D := ⟨(q, r), c.2.2.2⟩
    let plPR : Plane4D := ⟨(p, r), c.2.2.1.trans c.2.2.2⟩
    let plPQ : Plane4D := ⟨(p, q), c.2.2.1⟩
    (α (shiftSite4D x p, plQR) - α (x, plQR)) -
    (α (shiftSite4D x q, plPR) - α (x, plPR)) +
    (α (shiftSite4D x r, plPQ) - α (x, plPQ))
  map_zero' := by funext c; simp
  map_add' α₁ α₂ := by funext c; simp only [Pi.add_apply]; abel

omit [∀ μ, NeZero (N μ)] in
/-- Complex identity `d_2^{T^4} ∘ d_1^{T^4} = 0`. -/
theorem torusD2_comp_torusD1 (ω : Link4D N → Z) :
    torusD2 N Z (torusD1 N Z ω) = 0 := by
  funext ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
  have hpr : p < r := hpq.trans hqr
  dsimp only [torusD2, torusD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  rw [shiftSite4D_comm x (ne_of_lt hpq), shiftSite4D_comm x (ne_of_lt hpr),
    shiftSite4D_comm x (ne_of_lt hqr)]
  abel

/-- Periodic-torus second cohomology `H^2(T^4(N); Z) = ker d_2 / im d_1`. -/
abbrev TorusH2 (N : Fin 4 → ℕ) (Z : Type*) [AddCommGroup Z] : Type _ :=
  (torusD2 N Z).ker ⧸ ((torusD1 N Z).range.comap (torusD2 N Z).ker.subtype)

/-- The site `(0,0,0,0)` updated at axes `a, b` with coordinates `(t_a, t_b)`. -/
def torusPlaneSite {N : Fin 4 → ℕ} (pl : Plane4D)
    (t₁ : ZMod (N pl.1.1)) (t₂ : ZMod (N pl.1.2)) : Site4D N :=
  Function.update (Function.update (0 : Site4D N) pl.1.1 t₁) pl.1.2 t₂

/-- Flux-period homomorphism `Φ_pl : C^2(T^4; Z) →+ Z` summing `α` over the coordinate 2-torus
    in plane `pl = (a < b)`. -/
def torusFluxPeriod (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*) [AddCommGroup Z]
    (pl : Plane4D) : (Plaquette4D N → Z) →+ Z where
  toFun α := ∑ t₁ : ZMod (N pl.1.1), ∑ t₂ : ZMod (N pl.1.2), α (torusPlaneSite pl t₁ t₂, pl)
  map_zero' := by simp
  map_add' α₁ α₂ := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- **Every 1-coboundary has ZERO flux period on every coordinate 2-torus (`torusFluxPeriod_torusD1`).** -/
theorem torusFluxPeriod_torusD1 (pl : Plane4D) (ω : Link4D N → Z) :
    torusFluxPeriod N Z pl (torusD1 N Z ω) = 0 := by
  rcases pl with ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := ne_of_lt hab
  unfold torusFluxPeriod torusD1
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hsh_a : ∀ (t₁ : ZMod (N a)) (t₂ : ZMod (N b)),
      shiftSite4D (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂) a =
        torusPlaneSite ⟨(a, b), hab⟩ (t₁ + 1) t₂ := fun t₁ t₂ ↦ by
    funext μ
    by_cases h1 : μ = b
    · subst h1; simp [shiftSite4D, torusPlaneSite, hne.symm]
    · by_cases h2 : μ = a
      · subst h2; simp [shiftSite4D, torusPlaneSite, hne]
      · simp [shiftSite4D, torusPlaneSite, h1, h2]
  have hsh_b : ∀ (t₁ : ZMod (N a)) (t₂ : ZMod (N b)),
      shiftSite4D (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂) b =
        torusPlaneSite ⟨(a, b), hab⟩ t₁ (t₂ + 1) := fun t₁ t₂ ↦ by
    funext μ
    by_cases h1 : μ = b
    · subst h1; simp [shiftSite4D, torusPlaneSite]
    · by_cases h2 : μ = a
      · subst h2; simp [shiftSite4D, torusPlaneSite, h1]
      · simp [shiftSite4D, torusPlaneSite, h1, h2]
  simp_rw [hsh_a, hsh_b, Finset.sum_sub_distrib]
  have hsum_a : ∀ t₂ : ZMod (N b),
      ∑ t₁ : ZMod (N a), ω (torusPlaneSite ⟨(a, b), hab⟩ (t₁ + 1) t₂, b) =
        ∑ t₁ : ZMod (N a), ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, b) := fun t₂ ↦
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (N a)))
      (fun t₁ ↦ ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, b))
  have hsum_b : ∀ t₁ : ZMod (N a),
      ∑ t₂ : ZMod (N b), ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ (t₂ + 1), a) =
        ∑ t₂ : ZMod (N b), ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, a) := fun t₁ ↦
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (N b)))
      (fun t₂ ↦ ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, a))
  have h1 : (∑ t₁ : ZMod (N a), ∑ t₂ : ZMod (N b), ω (torusPlaneSite ⟨(a, b), hab⟩ (t₁ + 1) t₂, b)) =
      ∑ t₁ : ZMod (N a), ∑ t₂ : ZMod (N b), ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, b) := by
    rw [Finset.sum_comm]
    calc ∑ t₂, ∑ t₁, ω (torusPlaneSite ⟨(a, b), hab⟩ (t₁ + 1) t₂, b)
        = ∑ t₂, ∑ t₁, ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, b) :=
          Finset.sum_congr rfl fun t₂ _ ↦ hsum_a t₂
      _ = _ := Finset.sum_comm
  have h2 : (∑ t₁ : ZMod (N a), ∑ t₂ : ZMod (N b), ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ (t₂ + 1), a)) =
      ∑ t₁ : ZMod (N a), ∑ t₂ : ZMod (N b), ω (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂, a) :=
    Finset.sum_congr rfl fun t₁ _ ↦ hsum_b t₁
  rw [h1, h2, sub_self, sub_self, sub_zero]

/-- Explicit 't Hooft flux-sheet 2-cochain on `T^4(N)` assigning `f pl` to the unique plaquette
    at `x_a = 0, x_b = 0` in plane `pl = (a < b)`, independent of the transverse coordinates. -/
def torusFluxSheet (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (f : Plane4D → Z) :
    Plaquette4D N → Z :=
  fun p ↦ if p.1 p.2.1.1 = 0 ∧ p.1 p.2.1.2 = 0 then f p.2 else 0

/-- Every 't Hooft flux sheet `torusFluxSheet N f` is a CLOSED 2-cocycle (`d_2^{T^4} = 0`). -/
theorem torusD2_torusFluxSheet (f : Plane4D → Z) :
    torusD2 N Z (torusFluxSheet N f) = 0 := by
  funext ⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩
  have hpr : p < r := hpq.trans hqr
  have h1 : shiftSite4D x p q = x q := by simp [shiftSite4D, (ne_of_lt hpq).symm]
  have h2 : shiftSite4D x p r = x r := by simp [shiftSite4D, (ne_of_lt hpr).symm]
  have h3 : shiftSite4D x q p = x p := by simp [shiftSite4D, ne_of_lt hpq]
  have h4 : shiftSite4D x q r = x r := by simp [shiftSite4D, (ne_of_lt hqr).symm]
  have h5 : shiftSite4D x r p = x p := by simp [shiftSite4D, ne_of_lt hpr]
  have h6 : shiftSite4D x r q = x q := by simp [shiftSite4D, ne_of_lt hqr]
  simp [torusD2, torusFluxSheet, h1, h2, h3, h4, h5, h6]

/-- The flux period of `torusFluxSheet N f` on plane `pl` is `f pl` identically! -/
theorem torusFluxPeriod_torusFluxSheet (f : Plane4D → Z) (pl : Plane4D) :
    torusFluxPeriod N Z pl (torusFluxSheet N f) = f pl := by
  rcases pl with ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := ne_of_lt hab
  unfold torusFluxPeriod torusFluxSheet
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hcoord : ∀ (t₁ : ZMod (N a)) (t₂ : ZMod (N b)),
      (torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂ a = 0 ∧ torusPlaneSite ⟨(a, b), hab⟩ t₁ t₂ b = 0) ↔
        (t₁ = 0 ∧ t₂ = 0) := fun t₁ t₂ ↦ by
    simp [torusPlaneSite, hne]
  simp_rw [hcoord]
  rw [Finset.sum_eq_single (0 : ZMod (N a))]
  · rw [Finset.sum_eq_single (0 : ZMod (N b))]
    · simp
    · intro t₂ _ ht₂; simp [ht₂]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · intro t₁ _ ht₁
    exact Finset.sum_eq_zero fun t₂ _ ↦ by simp [ht₁]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- **Two-Sided Periodic-Torus Non-Bounding Flux Sheet (`torus4D_flux_sheet_not_coboundary`):**
    For EVERY `N` (`N μ > 0`), EVERY nontrivial `z₀ ≠ 0` in ANY abelian group `Z`, and EVERY plane
    `pl`, the closed flux sheet `torusFluxSheet N (Pi.single pl z₀)` is NOT a 1-coboundary! -/
theorem torus4D_flux_sheet_not_coboundary (pl : Plane4D) {z₀ : Z} (hz₀ : z₀ ≠ 0) :
    let α := torusFluxSheet N (fun q ↦ if q = pl then z₀ else 0)
    torusD2 N Z α = 0 ∧ ∀ ω : Link4D N → Z, torusD1 N Z ω ≠ α := by
  intro α
  refine ⟨torusD2_torusFluxSheet _, fun ω hω ↦ hz₀ ?_⟩
  have h := congrArg (torusFluxPeriod N Z pl) hω
  rw [torusFluxPeriod_torusD1, torusFluxPeriod_torusFluxSheet] at h
  simpa using h.symm

/-- **Two-Sided Periodic-Torus Cohomology Non-Vanishing (`torus4D_H2_surjects_six` &
    `torus4D_H2_nontrivial`):**
    `H^2(T^4(N); Z)` surjects onto `Plane4D → Z` (`≅ Z^6`), so for EVERY nontrivial `Z`,
    `¬ Subsingleton (TorusH2 N Z)` and (when `Z` is finite) `|Z|^6 ≤ Nat.card (TorusH2 N Z)`!
    In particular, `64 ≤ Nat.card (TorusH2 N (ZMod 2))` (matching `Torus4Bridge.card_H = 64`). -/
theorem torus4D_H2_surjects_six (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*) [AddCommGroup Z] :
    ∃ Φ : TorusH2 N Z →+ (Plane4D → Z), Function.Surjective Φ := by
  let Φ0 : (torusD2 N Z).ker →+ (Plane4D → Z) :=
    { toFun := fun α pl ↦ torusFluxPeriod N Z pl α.1
      map_zero' := by funext pl; simp
      map_add' := fun a b ↦ by funext pl; simp }
  have hker : ((torusD1 N Z).range.comap (torusD2 N Z).ker.subtype) ≤ Φ0.ker := by
    rintro ⟨α, _⟩ ⟨ω, hω⟩
    rw [AddMonoidHom.mem_ker]
    funext pl
    change torusFluxPeriod N Z pl α = 0
    have hω' : torusD1 N Z ω = α := hω
    rw [← hω', torusFluxPeriod_torusD1]
  refine ⟨QuotientAddGroup.lift _ Φ0 hker, fun f ↦ ?_⟩
  let α : (torusD2 N Z).ker := ⟨torusFluxSheet N f, AddMonoidHom.mem_ker.mpr (torusD2_torusFluxSheet f)⟩
  refine ⟨QuotientAddGroup.mk α, ?_⟩
  funext pl
  exact torusFluxPeriod_torusFluxSheet f pl

theorem torus4D_H2_nontrivial (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*) [AddCommGroup Z]
    [Nontrivial Z] : ¬ Subsingleton (TorusH2 N Z) := by
  intro hsub
  obtain ⟨Φ, hsurj⟩ := torus4D_H2_surjects_six N Z
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Z)
  let pl0 : Plane4D := ⟨(0, 1), by decide⟩
  obtain ⟨c, hc⟩ := hsurj (fun _ ↦ z₀)
  have hc0 : c = 0 := Subsingleton.elim c 0
  rw [hc0, map_zero] at hc
  exact hz₀ (congrFun hc pl0).symm

theorem torus4D_H2_card_ge (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (Z : Type*)
    [AddCommGroup Z] [Fintype Z] :
    Fintype.card Z ^ 6 ≤ Nat.card (TorusH2 N Z) := by
  obtain ⟨Φ, hsurj⟩ := torus4D_H2_surjects_six N Z
  have : Finite (TorusH2 N Z) := by
    unfold TorusH2
    infer_instance
  have hle := Nat.card_le_card_of_surjective Φ hsurj
  have hcard6 : Nat.card (Plane4D → Z) = Fintype.card Z ^ 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, card_orientedPlanes4D]
  rwa [hcard6] at hle

/-- Explicit `Z_2` contrast on `T^4(2,2,2,2)` matching `Torus4Bridge.card_H`:
    `64 ≤ Nat.card (TorusH2 (boxFull4D 1) (ZMod 2))` and `¬ Subsingleton (TorusH2 (boxFull4D 1) (ZMod 2))`,
    in contrast to `Nat.card (BoxH2 (openCylinderDims T N) (ZMod 2)) = 1`. -/
theorem torus4D_z2_vs_openCylinder_contrast (T N : ℕ) :
    64 ≤ Nat.card (TorusH2 (boxFull4D 1) (ZMod 2)) ∧
    ¬ Subsingleton (TorusH2 (boxFull4D 1) (ZMod 2)) ∧
    Aperanton.Torus4.H.card = 64 ∧
    Subsingleton (BoxH2 (openCylinderDims T N) (ZMod 2)) := by
  have hge := torus4D_H2_card_ge (boxFull4D 1) (ZMod 2)
  rw [ZMod.card 2] at hge
  norm_num at hge
  exact ⟨hge, torus4D_H2_nontrivial (boxFull4D 1) (ZMod 2),
    Aperanton.Torus4.card_H, box_H2_subsingleton (openCylinderDims T N) (ZMod 2)⟩

end PeriodicTorusContrast

end OpenCylinderCohomology

/-! ## Section 3. Mack-Petkova / de Forcrand-Jahn Action, Site-RP, `T ≥ 0`, Open-Cylinder Equivalence, & F2/F3 Laws -/

section MackPetkovaOpenCylinder

/-! ### 3.1 Open-Box Gauge Kinematics, Center Flips, and `boxHaar4D` / `boxExpect4D` -/

section BoxGaugeKinematics

variable {L : Fin 4 → ℕ} {G : Type*} [Group G]

/-- Elementary plaquette holonomy on the finite 4D box `B(L)`. -/
def boxPlaquetteHolonomy (U : BoxLink L → G) (p : BoxPlaq L) : G :=
  let x := p.1.1
  let a := p.1.2.1.1
  let b := p.1.2.1.2
  have hne : a ≠ b := ne_of_lt p.1.2.2
  let e1 : BoxLink L := mkBoxLink x a p.2.1
  let e2 : BoxLink L := mkBoxLink (boxStep x a p.2.1) b
    (by rw [boxStep_apply_ne x p.2.1 hne.symm]; exact p.2.2)
  let e3 : BoxLink L := mkBoxLink (boxStep x b p.2.2) a
    (by rw [boxStep_apply_ne x p.2.2 hne]; exact p.2.1)
  let e4 : BoxLink L := mkBoxLink x b p.2.2
  U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹

/-- Local site `G`-gauge transformation on the finite 4D box `B(L)`. -/
def boxGaugeTransform (g : BoxSite L → G) (U : BoxLink L → G) : BoxLink L → G :=
  fun e ↦ g e.1.1 * U e * (g (boxStep e.1.1 e.1.2 e.2))⁻¹

/-- Plaquette holonomies transform by basepoint conjugation under local site gauge transformations. -/
theorem boxPlaquetteHolonomy_gaugeTransform (g : BoxSite L → G) (U : BoxLink L → G) (p : BoxPlaq L) :
    boxPlaquetteHolonomy (boxGaugeTransform g U) p =
      g p.1.1 * boxPlaquetteHolonomy U p * (g p.1.1)⁻¹ := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  have hcomm :
      boxStep (boxStep x a ha) b (by rw [boxStep_apply_ne x ha hne.symm]; exact hb) =
      boxStep (boxStep x b hb) a (by rw [boxStep_apply_ne x hb hne]; exact ha) :=
    boxStep_comm x hne ha hb
  simp only [boxPlaquetteHolonomy, boxGaugeTransform, mkBoxLink, hcomm]
  group

/-- Link-wise central `Z`-flip `(boxCenterFlip ι η U) e = ι (η e) * U e`. -/
def boxCenterFlip {Z : Type*} (ι : Z → G) (η : BoxLink L → Z) (U : BoxLink L → G) :
    BoxLink L → G :=
  fun e ↦ ι (η e) * U e

lemma center_hom_inv {Z : Type*} [AddCommGroup Z] {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b) (z : Z) :
    ι (-z) = (ι z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hι_add, neg_add_cancel, hι0]

lemma center_hom_sub {Z : Type*} [AddCommGroup Z] {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b) (a b : Z) :
    ι (a - b) = ι a * (ι b)⁻¹ := by
  rw [sub_eq_add_neg, hι_add, center_hom_inv hι0 hι_add]

/-- A link-wise central `Z`-flip multiplies each plaquette holonomy by `ι (boxD1 L Z η p)`. -/
theorem boxPlaquetteHolonomy_centerFlip {Z : Type*} [AddCommGroup Z]
    {ι : Z → G} (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    (η : BoxLink L → Z) (U : BoxLink L → G) (p : BoxPlaq L) :
    boxPlaquetteHolonomy (boxCenterFlip ι η U) p =
      ι (boxD1 L Z η p) * boxPlaquetteHolonomy U p := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  let e1 : BoxLink L := mkBoxLink x a ha
  let e2 : BoxLink L := mkBoxLink (boxStep x a ha) b
    (by rw [boxStep_apply_ne x ha hne.symm]; exact hb)
  let e3 : BoxLink L := mkBoxLink (boxStep x b hb) a
    (by rw [boxStep_apply_ne x hb hne]; exact ha)
  let e4 : BoxLink L := mkBoxLink x b hb
  have hd1 : boxD1 L Z η (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) =
      η e1 + η e2 + (-η e3) + (-η e4) := by
    simp only [boxD1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkBoxPlaq, e1, e2, e3, e4]
    abel
  have hinv_c : ∀ z (g : G), (ι z)⁻¹ * g = g * (ι z)⁻¹ := fun z g ↦ by
    rw [← center_hom_inv hι0 hι_add z]; exact hι_center (-z) g
  change (ι (η e1) * U e1) * (ι (η e2) * U e2) *
      (ι (η e3) * U e3)⁻¹ * (ι (η e4) * U e4)⁻¹ =
    ι (boxD1 L Z η (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb)) *
      (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)
  rw [hd1, hι_add, hι_add, hι_add, center_hom_inv hι0 hι_add, center_hom_inv hι0 hι_add,
    _root_.mul_inv_rev, _root_.mul_inv_rev]
  calc (ι (η e1) * U e1) * (ι (η e2) * U e2) * ((U e3)⁻¹ * (ι (η e3))⁻¹) *
        ((U e4)⁻¹ * (ι (η e4))⁻¹)
      = ι (η e1) * (U e1 * ι (η e2)) * U e2 * (U e3)⁻¹ * (ι (η e3))⁻¹ *
          (U e4)⁻¹ * (ι (η e4))⁻¹ := by group
    _ = ι (η e1) * (ι (η e2) * U e1) * U e2 * (U e3)⁻¹ * (ι (η e3))⁻¹ *
          (U e4)⁻¹ * (ι (η e4))⁻¹ := by rw [hι_center (η e2) (U e1)]
    _ = ι (η e1) * ι (η e2) * (U e1 * U e2 * (U e3)⁻¹ * (ι (η e3))⁻¹) *
          (U e4)⁻¹ * (ι (η e4))⁻¹ := by group
    _ = ι (η e1) * ι (η e2) * ((ι (η e3))⁻¹ * (U e1 * U e2 * (U e3)⁻¹)) *
          (U e4)⁻¹ * (ι (η e4))⁻¹ := by rw [← hinv_c (η e3) (U e1 * U e2 * (U e3)⁻¹)]
    _ = ι (η e1) * ι (η e2) * (ι (η e3))⁻¹ *
          ((U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹) * (ι (η e4))⁻¹) := by group
    _ = ι (η e1) * ι (η e2) * (ι (η e3))⁻¹ *
          ((ι (η e4))⁻¹ * (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)) := by
        rw [← hinv_c (η e4) (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)]
    _ = ι (η e1) * ι (η e2) * (ι (η e3))⁻¹ * (ι (η e4))⁻¹ *
          (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹) := by group

end BoxGaugeKinematics

section BoxHaarMeasure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_boxPlaquetteHolonomy {L : Fin 4 → ℕ} (p : BoxPlaq L) :
    Continuous (fun U : BoxLink L → G ↦ boxPlaquetteHolonomy U p) := by
  unfold boxPlaquetteHolonomy
  dsimp only
  exact (((continuous_apply (A := fun _ : BoxLink L ↦ G) _).mul
    (continuous_apply (A := fun _ : BoxLink L ↦ G) _)).mul
    (continuous_apply (A := fun _ : BoxLink L ↦ G) _).inv).mul
    (continuous_apply (A := fun _ : BoxLink L ↦ G) _).inv

/-- Product Haar probability measure on open-box link configurations `BoxLink L → G`. -/
def boxHaar4D (L : Fin 4 → ℕ) : Measure (BoxLink L → G) :=
  Measure.pi (fun _ : BoxLink L ↦ probHaar G)

instance instIsProbabilityMeasureBoxHaar4D (L : Fin 4 → ℕ) :
    IsProbabilityMeasure (boxHaar4D G L) := by
  unfold boxHaar4D
  infer_instance

lemma integrable_continuous_boxHaar4D {L : Fin 4 → ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : (BoxLink L → G) → E} (hF : Continuous F) :
    Integrable F (boxHaar4D G L) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- Generic strict positivity of the integral of a continuous strictly positive function on a
    compact nonempty probability space. -/
lemma integral_pos_of_continuous_pos {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hle : ∀ x : X, f x₀ ≤ f x := fun x ↦ hx₀ (Set.mem_univ x)
  have hint_f : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hint_c : Integrable (fun _ : X ↦ f x₀) μ := integrable_const (f x₀)
  have hmono : (∫ _ : X, f x₀ ∂μ) ≤ ∫ x : X, f x ∂μ := integral_mono hint_c hint_f hle
  have hconst : (∫ _ : X, f x₀ ∂μ) = f x₀ := by simp
  linarith [hf_pos x₀]

/-- Change of variables for any measure-preserving map `f : X → Y` (without requiring a
    `MeasurableEquiv`). -/
lemma integral_comp_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])]

omit [T2Space G] in
/-- Local site gauge transformations preserve the open-box product Haar measure `boxHaar4D G L`. -/
theorem measurePreserving_boxGaugeTransform {L : Fin 4 → ℕ} (g : BoxSite L → G) :
    MeasurePreserving (boxGaugeTransform g) (boxHaar4D G L) (boxHaar4D G L) := by
  have hcont : Continuous (boxGaugeTransform g : (BoxLink L → G) → (BoxLink L → G)) :=
    continuous_pi fun e ↦ (continuous_const.mul (continuous_apply e)).mul continuous_const
  refine ⟨hcont.measurable, ?_⟩
  unfold boxHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (boxGaugeTransform g) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : BoxLink L ↦
        (fun u : G ↦ g e.1.1 * u * (g (boxStep e.1.1 e.1.2 e.2))⁻¹) ⁻¹' (s e)) := by
    ext U; simp [boxGaugeTransform]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact (measurePreserving_bilateral_mul G (g e.1.1)
    (g (boxStep e.1.1 e.1.2 e.2))⁻¹).measure_preimage (hs e).nullMeasurableSet

omit [T2Space G] in
/-- Link-wise central flips preserve the open-box product Haar measure `boxHaar4D G L`. -/
theorem measurePreserving_boxCenterFlip {L : Fin 4 → ℕ} {Z : Type*} (ι : Z → G)
    (η : BoxLink L → Z) :
    MeasurePreserving (boxCenterFlip ι η) (boxHaar4D G L) (boxHaar4D G L) := by
  have hcont : Continuous (boxCenterFlip ι η : (BoxLink L → G) → (BoxLink L → G)) :=
    continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)
  refine ⟨hcont.measurable, ?_⟩
  unfold boxHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (boxCenterFlip ι η) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : BoxLink L ↦ (fun u : G ↦ ι (η e) * u) ⁻¹' (s e)) := by
    ext U; simp [boxCenterFlip]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp : MeasurePreserving (fun u : G ↦ ι (η e) * u) (probHaar G) (probHaar G) :=
    ⟨measurable_const_mul (ι (η e)), probHaar_mul_left G (ι (η e))⟩
  exact hmp.measure_preimage (hs e).nullMeasurableSet

/-- Open-box Wilson Boltzmann weight `exp(β ∑_p s(U_p))` on `BoxLink L → G`. -/
def boxBoltzmann4D {L : Fin 4 → ℕ} (s : G → ℝ) (β : ℝ) (U : BoxLink L → G) : ℝ :=
  Real.exp (β * ∑ p : BoxPlaq L, s (boxPlaquetteHolonomy U p))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_boxBoltzmann4D {L : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (boxBoltzmann4D G s β : (BoxLink L → G) → ℝ) := by
  unfold boxBoltzmann4D
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_boxPlaquetteHolonomy G p)

/-- Open-box Wilson partition function on `BoxLink L → G`. -/
def boxPartition4D (s : G → ℝ) (β : ℝ) (L : Fin 4 → ℕ) : ℝ :=
  ∫ U : BoxLink L → G, boxBoltzmann4D G s β U ∂(boxHaar4D G L)

omit [T2Space G] in
lemma boxPartition4D_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (L : Fin 4 → ℕ) :
    0 < boxPartition4D G s β L :=
  integral_pos_of_continuous_pos (continuous_boxBoltzmann4D G hs β)
    (fun _ ↦ Real.exp_pos _)

/-- Open-box simply-connected Wilson expectation on `BoxLink L → G`. -/
def boxExpect4D (s : G → ℝ) (β : ℝ) (L : Fin 4 → ℕ) (F : (BoxLink L → G) → ℝ) : ℝ :=
  (∫ U : BoxLink L → G, boxBoltzmann4D G s β U * F U ∂(boxHaar4D G L)) /
    boxPartition4D G s β L

end BoxHaarMeasure

/-! ### 3.2 Mack-Petkova / de Forcrand-Jahn Action & Full `G = G_tilde / Z` Gauge Invariance -/

section MackPetkovaAction

variable {L : Fin 4 → ℕ}
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Z : Type*} [AddCommGroup Z]

/-- Hard monopole-suppression cube weight `1_{z = 0}` enforcing `(d_2 α)_c = 0` on every 3-cube. -/
def mpHardCubeWeight [DecidableEq Z] (z : Z) : ℝ := if z = 0 then 1 else 0

lemma mpHardCubeWeight_nonneg [DecidableEq Z] (z : Z) : 0 ≤ mpHardCubeWeight z := by
  unfold mpHardCubeWeight; split_ifs <;> norm_num

lemma mpHardCubeWeight_zero [DecidableEq Z] : mpHardCubeWeight (0 : Z) = 1 := by
  simp [mpHardCubeWeight]

lemma mpHardCubeWeight_neg [DecidableEq Z] (z : Z) : mpHardCubeWeight (-z) = mpHardCubeWeight z := by
  unfold mpHardCubeWeight
  by_cases hz : z = 0
  · simp [hz]
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    simp [hz, hnz]

/-- Soft `Z_2` monopole-suppression cube weight `exp(λ * (-1)^z)` (`λ ≥ 0` suppresses monopoles). -/
def mpSoftZ2CubeWeight (lam : ℝ) (z : ZMod 2) : ℝ :=
  Real.exp (lam * if z = 0 then (1 : ℝ) else -1)

lemma mpSoftZ2CubeWeight_pos (lam : ℝ) (z : ZMod 2) : 0 < mpSoftZ2CubeWeight lam z :=
  Real.exp_pos _

lemma mpSoftZ2CubeWeight_neg (lam : ℝ) (z : ZMod 2) :
    mpSoftZ2CubeWeight lam (-z) = mpSoftZ2CubeWeight lam z := by
  unfold mpSoftZ2CubeWeight
  simp

/-- Joint Mack-Petkova / de Forcrand-Jahn Boltzmann weight on `(U, α) : (BoxLink L → G) × (BoxPlaq L → Z)`. -/
def mpBoltzmann (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ) (W_c : Z → ℝ)
    (U : BoxLink L → G) (α : BoxPlaq L → Z) : ℝ :=
  Real.exp (β_G * ∑ p : BoxPlaq L, s_G (boxPlaquetteHolonomy U p) +
      β_f * ∑ p : BoxPlaq L, s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)) *
    ∏ c : BoxCube L, W_c (boxD2 L Z α c)

/-- Marginalized `G = G_tilde / Z` quotient Boltzmann weight obtained by summing over auxiliary
    center 2-cochains `α : BoxPlaq L → Z`. -/
def mpQuotBoltzmann [Fintype Z] (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ) (W_c : Z → ℝ)
    (U : BoxLink L → G) : ℝ :=
  ∑ α : BoxPlaq L → Z, mpBoltzmann G ι s_G s_f β_G β_f W_c U α

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_mpBoltzmann {ι : Z → G} {s_G s_f : G → ℝ}
    (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ) (W_c : Z → ℝ)
    (α : BoxPlaq L → Z) :
    Continuous (fun U : BoxLink L → G ↦ mpBoltzmann G ι s_G s_f β_G β_f W_c U α) := by
  unfold mpBoltzmann
  refine (Real.continuous_exp.comp ?_).mul continuous_const
  refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
  · exact continuous_finsetSum _ fun p _ ↦ hsG.comp (continuous_boxPlaquetteHolonomy G p)
  · exact continuous_finsetSum _ fun p _ ↦
      hsf.comp (continuous_const.mul (continuous_boxPlaquetteHolonomy G p))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_mpQuotBoltzmann [Fintype Z] {ι : Z → G} {s_G s_f : G → ℝ}
    (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ) (W_c : Z → ℝ) :
    Continuous (mpQuotBoltzmann G ι s_G s_f β_G β_f W_c : (BoxLink L → G) → ℝ) :=
  continuous_finsetSum _ fun α _ ↦ continuous_mpBoltzmann G hsG hsf β_G β_f W_c α

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma mpBoltzmann_nonneg {ι : Z → G} {s_G s_f : G → ℝ} {β_G β_f : ℝ}
    {W_c : Z → ℝ} (hW_nn : ∀ z, 0 ≤ W_c z) (U : BoxLink L → G) (α : BoxPlaq L → Z) :
    0 ≤ mpBoltzmann G ι s_G s_f β_G β_f W_c U α :=
  mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ hW_nn _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma mpQuotBoltzmann_pos [Fintype Z] {ι : Z → G} {s_G s_f : G → ℝ} {β_G β_f : ℝ}
    {W_c : Z → ℝ} (hW_nn : ∀ z, 0 ≤ W_c z) (hW0 : 0 < W_c 0) (U : BoxLink L → G) :
    0 < mpQuotBoltzmann G ι s_G s_f β_G β_f W_c U := by
  unfold mpQuotBoltzmann
  have h0_pos : 0 < mpBoltzmann G ι s_G s_f β_G β_f W_c U 0 := by
    unfold mpBoltzmann
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun c _ ↦ ?_)
    simpa only [map_zero, Pi.zero_apply] using hW0
  have hge : mpBoltzmann G ι s_G s_f β_G β_f W_c U 0 ≤
      ∑ α : BoxPlaq L → Z, mpBoltzmann G ι s_G s_f β_G β_f W_c U α :=
    Finset.single_le_sum (fun α _ ↦ mpBoltzmann_nonneg G hW_nn U α) (Finset.mem_univ 0)
  linarith

/-- Mack-Petkova partition function `Z_MP = ∑_α ∫ W_MP(U, α) dU`. -/
def mpPartition [Fintype Z] (L : Fin 4 → ℕ) (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) : ℝ :=
  ∫ U : BoxLink L → G, mpQuotBoltzmann G ι s_G s_f β_G β_f W_c U ∂(boxHaar4D G L)

omit [T2Space G] in
lemma mpPartition_pos [Fintype Z] {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (β_G β_f : ℝ) {W_c : Z → ℝ} (hW_nn : ∀ z, 0 ≤ W_c z) (hW0 : 0 < W_c 0)
    (ι : Z → G) (L : Fin 4 → ℕ) :
    0 < mpPartition G L ι s_G s_f β_G β_f W_c :=
  integral_pos_of_continuous_pos (continuous_mpQuotBoltzmann G hsG hsf β_G β_f W_c)
    (mpQuotBoltzmann_pos G hW_nn hW0)

/-- Joint `(U, α)` Mack-Petkova expectation. -/
def mpExpect [Fintype Z] (L : Fin 4 → ℕ) (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ) (W_c : Z → ℝ)
    (F : (BoxLink L → G) → (BoxPlaq L → Z) → ℝ) : ℝ :=
  (∑ α : BoxPlaq L → Z,
    ∫ U : BoxLink L → G, mpBoltzmann G ι s_G s_f β_G β_f W_c U α * F U α ∂(boxHaar4D G L)) /
    mpPartition G L ι s_G s_f β_G β_f W_c

/-- Marginal pure-link `G = G_tilde / Z` Mack-Petkova expectation. -/
def mpQuotExpect [Fintype Z] (L : Fin 4 → ℕ) (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (F : (BoxLink L → G) → ℝ) : ℝ :=
  (∫ U : BoxLink L → G, mpQuotBoltzmann G ι s_G s_f β_G β_f W_c U * F U ∂(boxHaar4D G L)) /
    mpPartition G L ι s_G s_f β_G β_f W_c

lemma mpExpect_eq_mpQuotExpect [Fintype Z] {s_G s_f : G → ℝ} (hsG : Continuous s_G)
    (hsf : Continuous s_f) (β_G β_f : ℝ) (W_c : Z → ℝ) (ι : Z → G) {F : (BoxLink L → G) → ℝ}
    (hF : Continuous F) :
    mpExpect G L ι s_G s_f β_G β_f W_c (fun U _ ↦ F U) =
      mpQuotExpect G L ι s_G s_f β_G β_f W_c F := by
  unfold mpExpect mpQuotExpect mpQuotBoltzmann
  congr 1
  rw [← integral_finsetSum Finset.univ
    (f := fun α U ↦ mpBoltzmann G ι s_G s_f β_G β_f W_c U α * F U)
    fun α _ ↦ integrable_continuous_boxHaar4D G
      ((continuous_mpBoltzmann G hsG hsf β_G β_f W_c α).mul hF)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [Finset.sum_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **(a1) Local Site `G_tilde`-Gauge Invariance (`mpBoltzmann_site_gauge_invariant`):**
    For any conjugation-invariant `s_G, s_f` and central `ι`, `mpBoltzmann` is invariant under
    every local site gauge transformation `g : BoxSite L → G`. -/
theorem mpBoltzmann_site_gauge_invariant {ι : Z → G} (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ}
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (β_G β_f : ℝ) (W_c : Z → ℝ) (g : BoxSite L → G)
    (U : BoxLink L → G) (α : BoxPlaq L → Z) :
    mpBoltzmann G ι s_G s_f β_G β_f W_c (boxGaugeTransform g U) α =
      mpBoltzmann G ι s_G s_f β_G β_f W_c U α := by
  unfold mpBoltzmann
  congr 1
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [boxPlaquetteHolonomy_gaugeTransform, hsG_conj]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [boxPlaquetteHolonomy_gaugeTransform]
    have hinv_c : ∀ z (h : G), (ι z)⁻¹ * h = h * (ι z)⁻¹ := fun z h ↦ by
      have h1 : (ι z)⁻¹ * h * ι z = h := by
        calc (ι z)⁻¹ * h * ι z = (ι z)⁻¹ * (h * ι z) := by group
          _ = (ι z)⁻¹ * (ι z * h) := by rw [← hι_center z h]
          _ = h := by group
      calc (ι z)⁻¹ * h = ((ι z)⁻¹ * h * ι z) * (ι z)⁻¹ := by group
        _ = h * (ι z)⁻¹ := by rw [h1]
    have hconj : (ι (α p))⁻¹ * (g p.1.1 * boxPlaquetteHolonomy U p * (g p.1.1)⁻¹) =
        g p.1.1 * ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p) * (g p.1.1)⁻¹ := by
      calc (ι (α p))⁻¹ * (g p.1.1 * boxPlaquetteHolonomy U p * (g p.1.1)⁻¹)
          = ((ι (α p))⁻¹ * g p.1.1) * boxPlaquetteHolonomy U p * (g p.1.1)⁻¹ := by group
        _ = (g p.1.1 * (ι (α p))⁻¹) * boxPlaquetteHolonomy U p * (g p.1.1)⁻¹ := by
            rw [hinv_c (α p) (g p.1.1)]
        _ = g p.1.1 * ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p) * (g p.1.1)⁻¹ := by group
    rw [hconj, hsf_conj]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **(a2) Link-Wise Center-Flip Invariance (`mpBoltzmann_center_flip_invariant`):**
    Simultaneously flipping links `U ↦ ι(η) U` and shifting `α ↦ α + d_1 η` leaves the joint
    Mack-Petkova Boltzmann weight IDENTICALLY invariant (via `d_2 ∘ d_1 = 0`). -/
theorem mpBoltzmann_center_flip_invariant {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG_blind : ∀ z u, s_G (ι z * u) = s_G u)
    (β_G β_f : ℝ) (W_c : Z → ℝ) (η : BoxLink L → Z)
    (U : BoxLink L → G) (α : BoxPlaq L → Z) :
    mpBoltzmann G ι s_G s_f β_G β_f W_c (boxCenterFlip ι η U) (α + boxD1 L Z η) =
      mpBoltzmann G ι s_G s_f β_G β_f W_c U α := by
  unfold mpBoltzmann
  congr 1
  · congr 1
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [boxPlaquetteHolonomy_centerFlip hι0 hι_add hι_center, hsG_blind]
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [boxPlaquetteHolonomy_centerFlip hι0 hι_add hι_center]
      simp only [Pi.add_apply, hι_add]
      have hcancel : (ι (α p) * ι (boxD1 L Z η p))⁻¹ *
          (ι (boxD1 L Z η p) * boxPlaquetteHolonomy U p) =
          (ι (α p))⁻¹ * boxPlaquetteHolonomy U p := by
        rw [hι_center (α p) (ι (boxD1 L Z η p)), _root_.mul_inv_rev]
        group
      rw [hcancel]
  · refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [map_add, boxD2_comp_boxD1, add_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **(a3) Full `G = G_tilde / Z` Quotient Gauge Invariance (`mpQuotBoltzmann_full_quotient_gauge_invariant`):**
    The marginalized weight `mpQuotBoltzmann` is invariant under BOTH local site `G_tilde`-gauge
    transformations AND arbitrary link-wise central `Z`-flips, descending strictly to `G = G_tilde / Z`. -/
theorem mpQuotBoltzmann_full_quotient_gauge_invariant [Fintype Z] {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ}
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_blind : ∀ z u, s_G (ι z * u) = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (β_G β_f : ℝ) (W_c : Z → ℝ) (g : BoxSite L → G) (η : BoxLink L → Z)
    (U : BoxLink L → G) :
    mpQuotBoltzmann G ι s_G s_f β_G β_f W_c (boxCenterFlip ι η (boxGaugeTransform g U)) =
      mpQuotBoltzmann G ι s_G s_f β_G β_f W_c U := by
  unfold mpQuotBoltzmann
  let eShift : (BoxPlaq L → Z) ≃ (BoxPlaq L → Z) := Equiv.addRight (boxD1 L Z η)
  rw [← Equiv.sum_comp eShift]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change mpBoltzmann G ι s_G s_f β_G β_f W_c
      (boxCenterFlip ι η (boxGaugeTransform g U)) (α + boxD1 L Z η) = _
  rw [mpBoltzmann_center_flip_invariant G hι0 hι_add hι_center hsG_blind,
    mpBoltzmann_site_gauge_invariant G hι_center hsG_conj hsf_conj]

omit [T2Space G] in
/-- **(a4) Expectation Invariance Under Full `G = G_tilde / Z` Gauge + Center-Flip Action.** -/
theorem mpQuotExpect_gauge_and_center_invariant [Fintype Z] {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_blind : ∀ z u, s_G (ι z * u) = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (β_G β_f : ℝ) (W_c : Z → ℝ) (g : BoxSite L → G) (η : BoxLink L → Z)
    {F : (BoxLink L → G) → ℝ} (hF : Continuous F) :
    mpQuotExpect G L ι s_G s_f β_G β_f W_c
        (fun U ↦ F (boxCenterFlip ι η (boxGaugeTransform g U))) =
      mpQuotExpect G L ι s_G s_f β_G β_f W_c F := by
  unfold mpQuotExpect
  congr 1
  let T : (BoxLink L → G) → (BoxLink L → G) :=
    fun U ↦ boxCenterFlip ι η (boxGaugeTransform g U)
  have hmp : MeasurePreserving T (boxHaar4D G L) (boxHaar4D G L) :=
    (measurePreserving_boxCenterFlip G ι η).comp (measurePreserving_boxGaugeTransform G g)
  have hcont_g : Continuous (fun V : BoxLink L → G ↦
      mpQuotBoltzmann G ι s_G s_f β_G β_f W_c V * F V) :=
    (continuous_mpQuotBoltzmann G hsG hsf β_G β_f W_c).mul hF
  rw [← integral_comp_of_measurePreserving hmp hcont_g.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp [T]
  rw [mpQuotBoltzmann_full_quotient_gauge_invariant G hι0 hι_add hι_center
    hsG_conj hsG_blind hsf_conj]

end MackPetkovaAction

/-! ### 3.3 Site Reflection Positivity on Symmetric Open Cylinder `symCylDims T Ms` Across `t = T` -/

section SymCylGeometry

/-- Symmetric open 4D cylinder dimensions `[0, 2T] × [0, M_1] × [0, M_2] × [0, M_3]` centered at
    the spatial reflection hyperplane `t = T`. -/
def symCylDims (T : ℕ) (Ms : Fin 3 → ℕ) : Fin 4 → ℕ :=
  ![2 * T, Ms 0, Ms 1, Ms 2]

@[simp] lemma symCylDims_zero (T : ℕ) (Ms : Fin 3 → ℕ) :
    symCylDims T Ms 0 = 2 * T := rfl

lemma boxLink_ext_of_site {L : Fin 4 → ℕ} {x y : BoxSite L} (h : x = y) (μ : Fin 4)
    (hx : (x μ).val < L μ) (hy : (y μ).val < L μ) :
    mkBoxLink x μ hx = mkBoxLink y μ hy :=
  Subtype.ext (Prod.ext h rfl)

lemma boxPlaq_ext_of_site {L : Fin 4 → ℕ} {x y : BoxSite L} (h : x = y) (pl : Plane4D)
    (hx1 : (x pl.1.1).val < L pl.1.1) (hx2 : (x pl.1.2).val < L pl.1.2)
    (hy1 : (y pl.1.1).val < L pl.1.1) (hy2 : (y pl.1.2).val < L pl.1.2) :
    mkBoxPlaq x pl hx1 hx2 = mkBoxPlaq y pl hy1 hy2 :=
  Subtype.ext (Prod.ext h rfl)

/-- Site reflection across the spatial hyperplane `t = T`: sends `x 0 ↦ 2T - x 0` and fixes spatial
    coordinates. -/
def boxReflSite {T : ℕ} {Ms : Fin 3 → ℕ}
    (x : BoxSite (symCylDims T Ms)) : BoxSite (symCylDims T Ms) :=
  boxSetCoord x 0 ⟨2 * T - (x 0).val, by
    have h := (x 0).isLt
    simp only [symCylDims_zero] at h ⊢
    omega⟩

lemma boxReflSite_apply_zero {T : ℕ} {Ms : Fin 3 → ℕ} (x : BoxSite (symCylDims T Ms)) :
    (boxReflSite x 0).val = 2 * T - (x 0).val := by
  simp only [boxReflSite, boxSetCoord_apply_self]

lemma boxReflSite_apply_ne {T : ℕ} {Ms : Fin 3 → ℕ} (x : BoxSite (symCylDims T Ms))
    {μ : Fin 4} (hμ : μ ≠ 0) :
    boxReflSite x μ = x μ := by
  exact boxSetCoord_apply_ne x _ hμ

lemma boxReflSite_invol {T : ℕ} {Ms : Fin 3 → ℕ} (x : BoxSite (symCylDims T Ms)) :
    boxReflSite (boxReflSite x) = x := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    apply Fin.ext
    rw [boxReflSite_apply_zero, boxReflSite_apply_zero]
    have h := (x 0).isLt
    simp only [symCylDims_zero] at h
    omega
  · rw [boxReflSite_apply_ne _ hμ, boxReflSite_apply_ne _ hμ]

lemma boxReflSite_step_ne {T : ℕ} {Ms : Fin 3 → ℕ} (x : BoxSite (symCylDims T Ms))
    {μ : Fin 4} (hμ0 : μ ≠ 0) (hμ : (x μ).val < symCylDims T Ms μ) :
    boxReflSite (boxStep (boxReflSite x) μ (by rw [boxReflSite_apply_ne _ hμ0]; exact hμ)) =
      boxStep x μ hμ := by
  funext ν
  by_cases hν0 : ν = 0
  · subst hν0; apply Fin.ext
    rw [boxReflSite_apply_zero, boxStep_apply_ne _ _ hμ0.symm,
      boxReflSite_apply_zero, boxStep_apply_ne _ _ hμ0.symm]
    have hlt := (x 0).isLt; simp only [symCylDims_zero] at hlt; omega
  · by_cases hνμ : ν = μ
    · subst hνμ; apply Fin.ext
      rw [boxReflSite_apply_ne _ hν0, boxStep_apply_self, boxStep_apply_self]
      exact congrArg (fun k ↦ k + 1) (congrArg Fin.val (boxReflSite_apply_ne x hν0))
    · rw [boxReflSite_apply_ne _ hν0, boxStep_apply_ne _ _ hνμ,
        boxReflSite_apply_ne _ hν0, boxStep_apply_ne _ _ hνμ]

/-- Site reflection on links of `symCylDims T Ms`: fixes spatial links at `t = T`, reflects
    timelike link `(t, 0)` to `(2T - 1 - t, 0)`. -/
def boxReflLink {T : ℕ} {Ms : Fin 3 → ℕ}
    (e : BoxLink (symCylDims T Ms)) : BoxLink (symCylDims T Ms) :=
  if h0 : e.1.2 = 0 then
    have hlt : (e.1.1 0).val < 2 * T := by
      rcases e with ⟨⟨x, μ⟩, hμ⟩; dsimp only at h0 hμ ⊢; subst h0; exact hμ
    mkBoxLink
      (boxSetCoord e.1.1 0 ⟨2 * T - 1 - (e.1.1 0).val, by simp only [symCylDims_zero]; omega⟩)
      0 (by rw [boxSetCoord_apply_self]; change 2 * T - 1 - (e.1.1 0).val < 2 * T; omega)
  else
    mkBoxLink (boxReflSite e.1.1) e.1.2 (by rw [boxReflSite_apply_ne _ h0]; exact e.2)

lemma boxReflLink_invol {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) :
    boxReflLink (boxReflLink e) = e := by
  rcases e with ⟨⟨x, μ⟩, hμ⟩
  by_cases h0 : μ = 0
  · subst h0
    apply Subtype.ext
    simp only [boxReflLink, ↓reduceDIte, mkBoxLink]
    refine Prod.ext ?_ rfl
    funext ν
    dsimp only
    by_cases hν : ν = 0
    · subst hν
      apply Fin.ext
      have hlt : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using hμ
      simp only [boxSetCoord_apply_self]
      omega
    · rw [boxSetCoord_apply_ne _ _ hν, boxSetCoord_apply_ne _ _ hν]
  · apply Subtype.ext
    simp only [boxReflLink, h0, ↓reduceDIte, mkBoxLink, boxReflSite_invol]

/-- Site reflection on plaquettes of `symCylDims T Ms`. -/
def boxReflPlaq {T : ℕ} {Ms : Fin 3 → ℕ}
    (p : BoxPlaq (symCylDims T Ms)) : BoxPlaq (symCylDims T Ms) :=
  if h0 : p.1.2.1.1 = 0 then
    have hlt0 : (p.1.1 0).val < 2 * T := by
      rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
      dsimp only at h0 ha ⊢; subst h0; exact ha
    have hb0 : p.1.2.1.2 ≠ 0 := by
      have hlt := p.1.2.2; rw [h0] at hlt; exact ne_of_gt hlt
    mkBoxPlaq
      (boxSetCoord p.1.1 0 ⟨2 * T - 1 - (p.1.1 0).val, by simp only [symCylDims_zero]; omega⟩)
      p.1.2
      (by
        rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
        dsimp only at h0 ha hlt0 ⊢; subst h0
        rw [boxSetCoord_apply_self]; change 2 * T - 1 - (x 0).val < 2 * T; omega)
      (by rw [boxSetCoord_apply_ne _ _ hb0]; exact p.2.2)
  else
    have hb0 : p.1.2.1.2 ≠ 0 := by
      intro hb
      have hlt := p.1.2.2
      rw [hb] at hlt
      exact absurd hlt (Fin.not_lt_zero _)
    mkBoxPlaq (boxReflSite p.1.1) p.1.2
      (by rw [boxReflSite_apply_ne _ h0]; exact p.2.1)
      (by rw [boxReflSite_apply_ne _ hb0]; exact p.2.2)

lemma boxReflPlaq_invol {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) :
    boxReflPlaq (boxReflPlaq p) = p := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  by_cases h0 : a = 0
  · subst h0
    apply Subtype.ext
    simp only [boxReflPlaq, ↓reduceDIte, mkBoxPlaq]
    refine Prod.ext ?_ rfl
    funext ν
    dsimp only
    by_cases hν : ν = 0
    · subst hν
      apply Fin.ext
      have hlt : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using ha
      simp only [boxSetCoord_apply_self]
      omega
    · rw [boxSetCoord_apply_ne _ _ hν, boxSetCoord_apply_ne _ _ hν]
  · apply Subtype.ext
    simp only [boxReflPlaq, h0, ↓reduceDIte, mkBoxPlaq, boxReflSite_invol]

/-- Site reflection on 3-cubes of `symCylDims T Ms`. -/
def boxReflCube {T : ℕ} {Ms : Fin 3 → ℕ}
    (c : BoxCube (symCylDims T Ms)) : BoxCube (symCylDims T Ms) :=
  if h0 : c.1.2.1.1 = 0 then
    have hlt0 : (c.1.1 0).val < 2 * T := by
      rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
      dsimp only at h0 hp ⊢; subst h0; exact hp
    have hq0 : c.1.2.1.2.1 ≠ 0 := by
      have hlt := c.1.2.2.1; rw [h0] at hlt; exact ne_of_gt hlt
    have hr0 : c.1.2.1.2.2 ≠ 0 := by
      have hlt := c.1.2.2.1.trans c.1.2.2.2; rw [h0] at hlt; exact ne_of_gt hlt
    mkBoxCube
      (boxSetCoord c.1.1 0 ⟨2 * T - 1 - (c.1.1 0).val, by simp only [symCylDims_zero]; omega⟩)
      c.1.2
      (by
        rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
        dsimp only at h0 hp hlt0 ⊢; subst h0
        rw [boxSetCoord_apply_self]; change 2 * T - 1 - (x 0).val < 2 * T; omega)
      (by rw [boxSetCoord_apply_ne _ _ hq0]; exact c.2.2.1)
      (by rw [boxSetCoord_apply_ne _ _ hr0]; exact c.2.2.2)
  else
    have hq0 : c.1.2.1.2.1 ≠ 0 := by
      intro hq; have hlt := c.1.2.2.1; rw [hq] at hlt; exact absurd hlt (Fin.not_lt_zero _)
    have hr0 : c.1.2.1.2.2 ≠ 0 := by
      intro hr; have hlt := c.1.2.2.2; rw [hr] at hlt; exact absurd hlt (Fin.not_lt_zero _)
    mkBoxCube (boxReflSite c.1.1) c.1.2
      (by rw [boxReflSite_apply_ne _ h0]; exact c.2.1)
      (by rw [boxReflSite_apply_ne _ hq0]; exact c.2.2.1)
      (by rw [boxReflSite_apply_ne _ hr0]; exact c.2.2.2)

lemma boxReflCube_invol {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) :
    boxReflCube (boxReflCube c) = c := by
  rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  by_cases h0 : p = 0
  · subst h0
    apply Subtype.ext
    simp only [boxReflCube, ↓reduceDIte, mkBoxCube]
    refine Prod.ext ?_ rfl
    funext ν
    dsimp only
    by_cases hν : ν = 0
    · subst hν
      apply Fin.ext
      have hlt : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using hp
      simp only [boxSetCoord_apply_self]
      omega
    · rw [boxSetCoord_apply_ne _ _ hν, boxSetCoord_apply_ne _ _ hν]
  · apply Subtype.ext
    simp only [boxReflCube, h0, ↓reduceDIte, mkBoxCube, boxReflSite_invol]

/-- Site time-reflection of a link configuration `U`: inverts timelike links, reflects spatial links. -/
def boxReflConfig {T : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (U : BoxLink (symCylDims T Ms) → G) : BoxLink (symCylDims T Ms) → G :=
  fun e ↦ if e.1.2 = 0 then (U (boxReflLink e))⁻¹ else U (boxReflLink e)

/-- Site time-reflection of a center 2-cochain `α`: negates timelike plaquettes, preserves spatial
    plaquettes. -/
def boxReflAlpha {T : ℕ} {Ms : Fin 3 → ℕ} {Z : Type*} [AddCommGroup Z]
    (α : BoxPlaq (symCylDims T Ms) → Z) : BoxPlaq (symCylDims T Ms) → Z :=
  fun p ↦ if p.1.2.1.1 = 0 then -α (boxReflPlaq p) else α (boxReflPlaq p)

lemma boxReflConfig_invol {T : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (U : BoxLink (symCylDims T Ms) → G) :
    boxReflConfig (boxReflConfig U) = U := by
  funext e
  by_cases h0 : e.1.2 = 0
  · have hdir : (boxReflLink e).1.2 = 0 := by simp [boxReflLink, h0, mkBoxLink]
    simp only [boxReflConfig, h0, hdir, ↓reduceIte, boxReflLink_invol, inv_inv]
  · have hdir : (boxReflLink e).1.2 ≠ 0 := by simp [boxReflLink, h0, mkBoxLink]
    simp only [boxReflConfig, h0, hdir, ↓reduceIte, boxReflLink_invol]

lemma boxReflAlpha_invol {T : ℕ} {Ms : Fin 3 → ℕ} {Z : Type*} [AddCommGroup Z]
    (α : BoxPlaq (symCylDims T Ms) → Z) :
    boxReflAlpha (boxReflAlpha α) = α := by
  funext p
  by_cases h0 : p.1.2.1.1 = 0
  · have hdir : (boxReflPlaq p).1.2.1.1 = 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
    simp only [boxReflAlpha, h0, hdir, ↓reduceIte, boxReflPlaq_invol, neg_neg]
  · have hdir : (boxReflPlaq p).1.2.1.1 ≠ 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
    simp only [boxReflAlpha, h0, hdir, ↓reduceIte, boxReflPlaq_invol]

/-- Under site reflection across `t = T`, spatial plaquette holonomies are preserved identically,
    and timelike plaquette holonomies are conjugate to their inverse. -/
lemma boxPlaquetteHolonomy_boxReflConfig {T : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (U : BoxLink (symCylDims T Ms) → G) (p : BoxPlaq (symCylDims T Ms)) :
    (p.1.2.1.1 ≠ 0 →
      boxPlaquetteHolonomy (boxReflConfig U) (boxReflPlaq p) = boxPlaquetteHolonomy U p) ∧
    (p.1.2.1.1 = 0 → ∃ g : G,
      boxPlaquetteHolonomy (boxReflConfig U) (boxReflPlaq p) =
        g * (boxPlaquetteHolonomy U p)⁻¹ * g⁻¹) := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  constructor
  · intro ha0
    dsimp only at ha0
    have hb0 : b ≠ 0 := by
      intro h; rw [h] at hab; exact absurd hab (Fin.not_lt_zero _)
    have hstep_a := boxReflSite_step_ne x ha0 ha
    have hstep_b := boxReflSite_step_ne x hb0 hb
    have hpl : boxReflPlaq (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb) =
        mkBoxPlaq (boxReflSite x) ⟨(a, b), hab⟩
          (by rw [boxReflSite_apply_ne _ ha0]; exact ha)
          (by rw [boxReflSite_apply_ne _ hb0]; exact hb) := by
      apply Subtype.ext; simp only [boxReflPlaq, ha0, ↓reduceDIte, mkBoxPlaq]
    change boxPlaquetteHolonomy (boxReflConfig U)
        (boxReflPlaq (mkBoxPlaq x ⟨(a, b), hab⟩ ha hb)) = _
    rw [hpl]
    simp only [boxPlaquetteHolonomy, boxReflConfig, ha0, hb0, ↓reduceIte,
      boxReflLink, ↓reduceDIte, mkBoxLink, boxReflSite_invol]
    have he2 : mkBoxLink (boxReflSite (boxStep (boxReflSite x) a
          (by rw [boxReflSite_apply_ne _ ha0]; exact ha))) b
          (by rw [boxReflSite_apply_ne _ hb0, boxStep_apply_ne _ _ hne.symm,
            boxReflSite_apply_ne _ hb0]; exact hb) =
        mkBoxLink (boxStep x a ha) b (by rw [boxStep_apply_ne _ _ hne.symm]; exact hb) :=
      Subtype.ext (Prod.ext hstep_a rfl)
    have he3 : mkBoxLink (boxReflSite (boxStep (boxReflSite x) b
          (by rw [boxReflSite_apply_ne _ hb0]; exact hb))) a
          (by rw [boxReflSite_apply_ne _ ha0, boxStep_apply_ne _ _ hne,
            boxReflSite_apply_ne _ ha0]; exact ha) =
        mkBoxLink (boxStep x b hb) a (by rw [boxStep_apply_ne _ _ hne]; exact ha) :=
      Subtype.ext (Prod.ext hstep_b rfl)
    dsimp only [mkBoxLink] at he2 he3
    rw [he2, he3]
  · intro ha0
    dsimp only at ha0
    subst ha0
    have hb0 : b ≠ 0 := ne_of_gt hab
    have hlt0 : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using ha
    let x' : BoxSite (symCylDims T Ms) :=
      boxSetCoord x 0 ⟨2 * T - 1 - (x 0).val, by simp only [symCylDims_zero]; omega⟩
    have hx'0_val : (x' 0).val = 2 * T - 1 - (x 0).val := by
      dsimp only [x']; rw [boxSetCoord_apply_self]
    have hx'0 : (x' 0).val < symCylDims T Ms 0 := by
      change (x' 0).val < 2 * T; omega
    have hx'b : (x' b).val < symCylDims T Ms b := by
      have : x' b = x b := boxSetCoord_apply_ne x _ hb0
      rw [this]; exact hb
    have hr1 : boxReflLink (mkBoxLink x' 0 hx'0) = mkBoxLink x 0 ha := by
      apply Subtype.ext
      simp only [boxReflLink, ↓reduceDIte, mkBoxLink]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxSetCoord_apply_self]; dsimp only; omega
      · rw [boxSetCoord_apply_ne _ _ hν]; exact boxSetCoord_apply_ne x _ hν
    have hr2 : boxReflLink (mkBoxLink (boxStep x' 0 hx'0) b
        (by rw [boxStep_apply_ne _ _ hb0]; exact hx'b)) = mkBoxLink x b hb := by
      apply Subtype.ext
      simp only [boxReflLink, hb0, ↓reduceDIte, mkBoxLink]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxReflSite_apply_zero, boxStep_apply_self]
        dsimp only; omega
      · rw [boxReflSite_apply_ne _ hν, boxStep_apply_ne _ _ hν]
        exact boxSetCoord_apply_ne x _ hν
    have hr3 : boxReflLink (mkBoxLink (boxStep x' b hx'b) 0
        (by rw [boxStep_apply_ne _ _ hb0.symm]; exact hx'0)) =
        mkBoxLink (boxStep x b hb) 0 (by rw [boxStep_apply_ne _ _ hb0.symm]; exact ha) := by
      apply Subtype.ext
      simp only [boxReflLink, ↓reduceDIte, mkBoxLink]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν0 : ν = 0
      · subst hν0; apply Fin.ext
        rw [boxSetCoord_apply_self]; dsimp only
        rw [boxStep_apply_ne _ _ hb0.symm, boxStep_apply_ne _ _ hb0.symm]; omega
      · by_cases hνb : ν = b
        · subst hνb; apply Fin.ext
          rw [boxSetCoord_apply_ne _ _ hν0, boxStep_apply_self, boxStep_apply_self]
          exact congrArg (fun k ↦ k + 1) (congrArg Fin.val (boxSetCoord_apply_ne x _ hν0))
        · rw [boxSetCoord_apply_ne _ _ hν0, boxStep_apply_ne _ _ hνb,
            boxStep_apply_ne _ _ hνb]
          exact boxSetCoord_apply_ne x _ hν0
    have hr4 : boxReflLink (mkBoxLink x' b hx'b) =
        mkBoxLink (boxStep x 0 ha) b (by rw [boxStep_apply_ne _ _ hb0]; exact hb) := by
      apply Subtype.ext
      simp only [boxReflLink, hb0, ↓reduceDIte, mkBoxLink]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxReflSite_apply_zero, boxStep_apply_self]
        dsimp only; omega
      · rw [boxReflSite_apply_ne _ hν, boxStep_apply_ne _ _ hν]
        exact boxSetCoord_apply_ne x _ hν
    let e1 := mkBoxLink x 0 ha
    let e2 := mkBoxLink (boxStep x 0 ha) b (by rw [boxStep_apply_ne _ _ hb0]; exact hb)
    let e3 := mkBoxLink (boxStep x b hb) 0 (by rw [boxStep_apply_ne _ _ hb0.symm]; exact ha)
    let e4 := mkBoxLink x b hb
    refine ⟨(U e1)⁻¹, ?_⟩
    have hval : boxPlaquetteHolonomy (boxReflConfig U)
        (boxReflPlaq (mkBoxPlaq x ⟨(0, b), hab⟩ ha hb)) =
        (U e1)⁻¹ * U e4 * U e3 * (U e2)⁻¹ := by
      have hpl : boxReflPlaq (mkBoxPlaq x ⟨(0, b), hab⟩ ha hb) =
          mkBoxPlaq x' ⟨(0, b), hab⟩ hx'0 hx'b := by
        apply Subtype.ext; simp only [boxReflPlaq, ↓reduceDIte, mkBoxPlaq, x']
      rw [hpl]
      unfold boxPlaquetteHolonomy; dsimp only
      simp only [boxReflConfig, mkBoxLink, ↓reduceIte, hb0]
      change (U (boxReflLink (mkBoxLink x' 0 hx'0)))⁻¹ *
          U (boxReflLink (mkBoxLink (boxStep x' 0 hx'0) b _)) *
          ((U (boxReflLink (mkBoxLink (boxStep x' b hx'b) 0 _)))⁻¹)⁻¹ *
          (U (boxReflLink (mkBoxLink x' b hx'b)))⁻¹ = _
      rw [hr1, hr2, hr3, hr4, inv_inv]
    change boxPlaquetteHolonomy (boxReflConfig U)
        (boxReflPlaq (mkBoxPlaq x ⟨(0, b), hab⟩ ha hb)) =
      (U e1)⁻¹ * (U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)⁻¹ * ((U e1)⁻¹)⁻¹
    rw [hval]
    group

/-- Under site reflection across `t = T`, `boxD2 (boxReflAlpha α)` is preserved on spatial 3-cubes
    and negated on timelike 3-cubes. -/
lemma boxD2_boxReflAlpha {T : ℕ} {Ms : Fin 3 → ℕ} {Z : Type*} [AddCommGroup Z]
    (α : BoxPlaq (symCylDims T Ms) → Z) (c : BoxCube (symCylDims T Ms)) :
    boxD2 (symCylDims T Ms) Z (boxReflAlpha α) (boxReflCube c) =
      if c.1.2.1.1 = 0 then -(boxD2 (symCylDims T Ms) Z α c)
      else boxD2 (symCylDims T Ms) Z α c := by
  rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  have hpr : p < r := hpq.trans hqr
  have hne_pq : p ≠ q := ne_of_lt hpq
  have hne_qr : q ≠ r := ne_of_lt hqr
  have hne_pr : p ≠ r := ne_of_lt hpr
  by_cases hp0 : p = 0
  · subst hp0
    have hq0 : q ≠ 0 := ne_of_gt hpq
    have hr0 : r ≠ 0 := ne_of_gt hpr
    have hlt0 : (x 0).val < 2 * T := hp
    let x' : BoxSite (symCylDims T Ms) :=
      boxSetCoord x 0 ⟨2 * T - 1 - (x 0).val, by simp only [symCylDims_zero]; omega⟩
    have hx'0_val : (x' 0).val = 2 * T - 1 - (x 0).val := by
      dsimp only [x']; rw [boxSetCoord_apply_self]
    have hx'0 : (x' 0).val < symCylDims T Ms 0 := by
      change (x' 0).val < 2 * T; omega
    have hx'q : (x' q).val < symCylDims T Ms q := by
      have : x' q = x q := boxSetCoord_apply_ne x _ hq0
      rw [this]; exact hq
    have hx'r : (x' r).val < symCylDims T Ms r := by
      have : x' r = x r := boxSetCoord_apply_ne x _ hr0
      rw [this]; exact hr
    let plQR : Plane4D := ⟨(q, r), hqr⟩
    let plPR : Plane4D := ⟨(0, r), hpr⟩
    let plPQ : Plane4D := ⟨(0, q), hpq⟩
    have hf1 : boxReflPlaq (mkBoxPlaq (boxStep x' 0 hx'0) plQR
        (by rw [boxStep_apply_ne _ _ hq0]; exact hx'q)
        (by rw [boxStep_apply_ne _ _ hr0]; exact hx'r)) =
        mkBoxPlaq x plQR hq hr := by
      apply Subtype.ext
      simp only [boxReflPlaq, hq0, ↓reduceDIte, mkBoxPlaq, plQR]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxReflSite_apply_zero, boxStep_apply_self]
        dsimp only; omega
      · rw [boxReflSite_apply_ne _ hν, boxStep_apply_ne _ _ hν]
        exact boxSetCoord_apply_ne x _ hν
    have hf2 : boxReflPlaq (mkBoxPlaq x' plQR hx'q hx'r) =
        mkBoxPlaq (boxStep x 0 hp) plQR
          (by rw [boxStep_apply_ne _ _ hq0]; exact hq)
          (by rw [boxStep_apply_ne _ _ hr0]; exact hr) := by
      apply Subtype.ext
      simp only [boxReflPlaq, hq0, ↓reduceDIte, mkBoxPlaq, plQR]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxReflSite_apply_zero, boxStep_apply_self]
        dsimp only; omega
      · rw [boxReflSite_apply_ne _ hν, boxStep_apply_ne _ _ hν]
        exact boxSetCoord_apply_ne x _ hν
    have hf3 : boxReflPlaq (mkBoxPlaq (boxStep x' q hx'q) plPR
        (by rw [boxStep_apply_ne _ _ hq0.symm]; exact hx'0)
        (by rw [boxStep_apply_ne _ _ hne_qr.symm]; exact hx'r)) =
        mkBoxPlaq (boxStep x q hq) plPR
          (by rw [boxStep_apply_ne _ _ hq0.symm]; exact hp)
          (by rw [boxStep_apply_ne _ _ hne_qr.symm]; exact hr) := by
      apply Subtype.ext
      simp only [boxReflPlaq, ↓reduceDIte, mkBoxPlaq, plPR]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν0 : ν = 0
      · subst hν0; apply Fin.ext
        rw [boxSetCoord_apply_self]; dsimp only
        rw [boxStep_apply_ne _ _ hq0.symm, boxStep_apply_ne _ _ hq0.symm]; omega
      · by_cases hνq : ν = q
        · subst hνq; apply Fin.ext
          rw [boxSetCoord_apply_ne _ _ hν0, boxStep_apply_self, boxStep_apply_self]
          exact congrArg (fun k ↦ k + 1) (congrArg Fin.val (boxSetCoord_apply_ne x _ hν0))
        · rw [boxSetCoord_apply_ne _ _ hν0, boxStep_apply_ne _ _ hνq,
            boxStep_apply_ne _ _ hνq]
          exact boxSetCoord_apply_ne x _ hν0
    have hf4 : boxReflPlaq (mkBoxPlaq x' plPR hx'0 hx'r) = mkBoxPlaq x plPR hp hr := by
      apply Subtype.ext
      simp only [boxReflPlaq, ↓reduceDIte, mkBoxPlaq, plPR]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxSetCoord_apply_self]; dsimp only; omega
      · rw [boxSetCoord_apply_ne _ _ hν]; exact boxSetCoord_apply_ne x _ hν
    have hf5 : boxReflPlaq (mkBoxPlaq (boxStep x' r hx'r) plPQ
        (by rw [boxStep_apply_ne _ _ hr0.symm]; exact hx'0)
        (by rw [boxStep_apply_ne _ _ hne_qr]; exact hx'q)) =
        mkBoxPlaq (boxStep x r hr) plPQ
          (by rw [boxStep_apply_ne _ _ hr0.symm]; exact hp)
          (by rw [boxStep_apply_ne _ _ hne_qr]; exact hq) := by
      apply Subtype.ext
      simp only [boxReflPlaq, ↓reduceDIte, mkBoxPlaq, plPQ]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν0 : ν = 0
      · subst hν0; apply Fin.ext
        rw [boxSetCoord_apply_self]; dsimp only
        rw [boxStep_apply_ne _ _ hr0.symm, boxStep_apply_ne _ _ hr0.symm]; omega
      · by_cases hνr : ν = r
        · subst hνr; apply Fin.ext
          rw [boxSetCoord_apply_ne _ _ hν0, boxStep_apply_self, boxStep_apply_self]
          exact congrArg (fun k ↦ k + 1) (congrArg Fin.val (boxSetCoord_apply_ne x _ hν0))
        · rw [boxSetCoord_apply_ne _ _ hν0, boxStep_apply_ne _ _ hνr,
            boxStep_apply_ne _ _ hνr]
          exact boxSetCoord_apply_ne x _ hν0
    have hf6 : boxReflPlaq (mkBoxPlaq x' plPQ hx'0 hx'q) = mkBoxPlaq x plPQ hp hq := by
      apply Subtype.ext
      simp only [boxReflPlaq, ↓reduceDIte, mkBoxPlaq, plPQ]
      refine Prod.ext ?_ rfl
      funext ν; dsimp only
      by_cases hν : ν = 0
      · subst hν; apply Fin.ext
        rw [boxSetCoord_apply_self]; dsimp only; omega
      · rw [boxSetCoord_apply_ne _ _ hν]; exact boxSetCoord_apply_ne x _ hν
    have hcb : boxReflCube (mkBoxCube x ⟨(0, q, r), ⟨hpq, hqr⟩⟩ hp hq hr) =
        mkBoxCube x' ⟨(0, q, r), ⟨hpq, hqr⟩⟩ hx'0 hx'q hx'r := by
      apply Subtype.ext; simp only [boxReflCube, ↓reduceDIte, mkBoxCube, x']
    change boxD2 (symCylDims T Ms) Z (boxReflAlpha α)
        (boxReflCube (mkBoxCube x ⟨(0, q, r), ⟨hpq, hqr⟩⟩ hp hq hr)) =
      -(boxD2 (symCylDims T Ms) Z α (mkBoxCube x ⟨(0, q, r), ⟨hpq, hqr⟩⟩ hp hq hr))
    rw [hcb]
    simp only [boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkBoxCube, boxReflAlpha,
      hq0, ↓reduceIte]
    change (α (boxReflPlaq (mkBoxPlaq (boxStep x' 0 hx'0) plQR _ _)) -
        α (boxReflPlaq (mkBoxPlaq x' plQR hx'q hx'r))) -
      (-α (boxReflPlaq (mkBoxPlaq (boxStep x' q hx'q) plPR _ _)) -
        -α (boxReflPlaq (mkBoxPlaq x' plPR hx'0 hx'r))) +
      (-α (boxReflPlaq (mkBoxPlaq (boxStep x' r hx'r) plPQ _ _)) -
        -α (boxReflPlaq (mkBoxPlaq x' plPQ hx'0 hx'q))) = _
    rw [hf1, hf2, hf3, hf4, hf5, hf6]
    abel
  · have hq0 : q ≠ 0 := by intro h; rw [h] at hpq; exact absurd hpq (Fin.not_lt_zero _)
    have hr0 : r ≠ 0 := by intro h; rw [h] at hqr; exact absurd hqr (Fin.not_lt_zero _)
    have h1 := boxReflSite_step_ne x hp0 hp
    have h2 := boxReflSite_step_ne x hq0 hq
    have h3 := boxReflSite_step_ne x hr0 hr
    have hr_sp : ∀ (y : BoxSite (symCylDims T Ms)) (pl : Plane4D) (hpl0 : pl.1.1 ≠ 0)
        (hy1 hy2),
        boxReflAlpha α (mkBoxPlaq y pl hy1 hy2) =
          α (mkBoxPlaq (boxReflSite y) pl
            (by rw [boxReflSite_apply_ne _ hpl0]; exact hy1)
            (by
              have hpl2 : pl.1.2 ≠ 0 := by
                intro h; have hlt := pl.2; rw [h] at hlt; exact absurd hlt (Fin.not_lt_zero _)
              rw [boxReflSite_apply_ne _ hpl2]; exact hy2)) := by
      intro y pl hpl0 hy1 hy2
      simp only [boxReflAlpha, mkBoxPlaq, hpl0, ↓reduceIte, boxReflPlaq, ↓reduceDIte]
    have hcb : boxReflCube (mkBoxCube x ⟨(p, q, r), ⟨hpq, hqr⟩⟩ hp hq hr) =
        mkBoxCube (boxReflSite x) ⟨(p, q, r), ⟨hpq, hqr⟩⟩
          (by rw [boxReflSite_apply_ne _ hp0]; exact hp)
          (by rw [boxReflSite_apply_ne _ hq0]; exact hq)
          (by rw [boxReflSite_apply_ne _ hr0]; exact hr) := by
      apply Subtype.ext; simp only [boxReflCube, hp0, ↓reduceDIte, mkBoxCube]
    change boxD2 (symCylDims T Ms) Z (boxReflAlpha α)
        (boxReflCube (mkBoxCube x ⟨(p, q, r), ⟨hpq, hqr⟩⟩ hp hq hr)) =
      if p = 0 then -(boxD2 (symCylDims T Ms) Z α (mkBoxCube x ⟨(p, q, r), ⟨hpq, hqr⟩⟩ hp hq hr))
      else boxD2 (symCylDims T Ms) Z α (mkBoxCube x ⟨(p, q, r), ⟨hpq, hqr⟩⟩ hp hq hr)
    simp only [hp0, ↓reduceIte]
    rw [hcb]
    simp only [boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkBoxCube]
    rw [hr_sp _ ⟨(q, r), hqr⟩ hq0, hr_sp _ ⟨(q, r), hqr⟩ hq0,
      hr_sp _ ⟨(p, r), hpr⟩ hp0, hr_sp _ ⟨(p, r), hpr⟩ hp0,
      hr_sp _ ⟨(p, q), hpq⟩ hp0, hr_sp _ ⟨(p, q), hpq⟩ hp0,
      boxPlaq_ext_of_site h1, boxPlaq_ext_of_site (boxReflSite_invol x),
      boxPlaq_ext_of_site h2, boxPlaq_ext_of_site (boxReflSite_invol x),
      boxPlaq_ext_of_site h3, boxPlaq_ext_of_site (boxReflSite_invol x)]

/-- Slice / positive-half / negative-half predicates on links, plaquettes, and 3-cubes of
    `symCylDims T Ms` relative to the spatial reflection hyperplane `t = T`. -/
def isBoxSliceLink {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) : Prop :=
  (e.1.1 0).val = T ∧ e.1.2 ≠ 0

def isBoxPosLink {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) : Prop :=
  T < (e.1.1 0).val ∨ ((e.1.1 0).val = T ∧ e.1.2 = 0)

def isBoxNegLink {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) : Prop :=
  (e.1.1 0).val < T

def isBoxSlicePlaq {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) : Prop :=
  (p.1.1 0).val = T ∧ p.1.2.1.1 ≠ 0

def isBoxPosPlaq {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) : Prop :=
  T < (p.1.1 0).val ∨ ((p.1.1 0).val = T ∧ p.1.2.1.1 = 0)

def isBoxNegPlaq {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) : Prop :=
  (p.1.1 0).val < T

def isBoxSliceCube {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) : Prop :=
  (c.1.1 0).val = T ∧ c.1.2.1.1 ≠ 0

def isBoxPosCube {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) : Prop :=
  T < (c.1.1 0).val ∨ ((c.1.1 0).val = T ∧ c.1.2.1.1 = 0)

def isBoxNegCube {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) : Prop :=
  (c.1.1 0).val < T

instance {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) :
    Decidable (isBoxSliceLink e) := by unfold isBoxSliceLink; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) :
    Decidable (isBoxPosLink e) := by unfold isBoxPosLink; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) :
    Decidable (isBoxNegLink e) := by unfold isBoxNegLink; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) :
    Decidable (isBoxSlicePlaq p) := by unfold isBoxSlicePlaq; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) :
    Decidable (isBoxPosPlaq p) := by unfold isBoxPosPlaq; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) :
    Decidable (isBoxNegPlaq p) := by unfold isBoxNegPlaq; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) :
    Decidable (isBoxSliceCube c) := by unfold isBoxSliceCube; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) :
    Decidable (isBoxPosCube c) := by unfold isBoxPosCube; infer_instance

instance {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) :
    Decidable (isBoxNegCube c) := by unfold isBoxNegCube; infer_instance

instance instFintypeBoxSliceLink {T : ℕ} {Ms : Fin 3 → ℕ} :
    Fintype {e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} := Subtype.fintype _

instance instFintypeBoxPosLink {T : ℕ} {Ms : Fin 3 → ℕ} :
    Fintype {e : BoxLink (symCylDims T Ms) // isBoxPosLink e} := Subtype.fintype _

instance instFintypeBoxNegLink {T : ℕ} {Ms : Fin 3 → ℕ} :
    Fintype {e : BoxLink (symCylDims T Ms) // isBoxNegLink e} := Subtype.fintype _

instance instFintypeBoxSlicePlaq {T : ℕ} {Ms : Fin 3 → ℕ} :
    Fintype {p : BoxPlaq (symCylDims T Ms) // isBoxSlicePlaq p} := Subtype.fintype _

instance instFintypeBoxPosPlaq {T : ℕ} {Ms : Fin 3 → ℕ} :
    Fintype {p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} := Subtype.fintype _

instance instFintypeBoxNegPlaq {T : ℕ} {Ms : Fin 3 → ℕ} :
    Fintype {p : BoxPlaq (symCylDims T Ms) // isBoxNegPlaq p} := Subtype.fintype _

lemma boxReflLink_slice_fix {T : ℕ} {Ms : Fin 3 → ℕ} {e : BoxLink (symCylDims T Ms)}
    (hs : isBoxSliceLink e) : boxReflLink e = e := by
  rcases e with ⟨⟨x, μ⟩, hμ⟩
  rcases hs with ⟨ht, hμ0⟩
  dsimp only at ht hμ0
  apply Subtype.ext
  simp only [boxReflLink, hμ0, ↓reduceDIte, mkBoxLink]
  refine Prod.ext ?_ rfl
  funext ν; dsimp only
  by_cases hν : ν = 0
  · subst hν; apply Fin.ext; rw [boxReflSite_apply_zero]; omega
  · exact boxReflSite_apply_ne _ hν

lemma boxReflLink_pos_iff_neg {T : ℕ} {Ms : Fin 3 → ℕ} (e : BoxLink (symCylDims T Ms)) :
    isBoxPosLink (boxReflLink e) ↔ isBoxNegLink e := by
  rcases e with ⟨⟨x, μ⟩, hμ⟩
  by_cases h0 : μ = 0
  · subst h0
    have hlt : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using hμ
    simp only [isBoxPosLink, isBoxNegLink, boxReflLink, ↓reduceDIte, mkBoxLink,
      boxSetCoord_apply_self, and_true]
    change T < 2 * T - 1 - (x 0).val ∨ 2 * T - 1 - (x 0).val = T ↔ (x 0).val < T
    omega
  · have hle : (x 0).val ≤ 2 * T := by
      have := (x 0).isLt; simp only [symCylDims_zero] at this; omega
    simp only [isBoxPosLink, isBoxNegLink, boxReflLink, h0, ↓reduceDIte, mkBoxLink,
      boxReflSite_apply_zero, and_false, or_false]
    omega

lemma boxReflPlaq_slice_fix {T : ℕ} {Ms : Fin 3 → ℕ} {p : BoxPlaq (symCylDims T Ms)}
    (hs : isBoxSlicePlaq p) : boxReflPlaq p = p := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  rcases hs with ⟨ht, ha0⟩
  dsimp only at ht ha0
  apply Subtype.ext
  simp only [boxReflPlaq, ha0, ↓reduceDIte, mkBoxPlaq]
  refine Prod.ext ?_ rfl
  funext ν; dsimp only
  by_cases hν : ν = 0
  · subst hν; apply Fin.ext; rw [boxReflSite_apply_zero]; omega
  · exact boxReflSite_apply_ne _ hν

lemma boxReflPlaq_pos_iff_neg {T : ℕ} {Ms : Fin 3 → ℕ} (p : BoxPlaq (symCylDims T Ms)) :
    isBoxPosPlaq (boxReflPlaq p) ↔ isBoxNegPlaq p := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  by_cases h0 : a = 0
  · subst h0
    have hlt : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using ha
    simp only [isBoxPosPlaq, isBoxNegPlaq, boxReflPlaq, ↓reduceDIte, mkBoxPlaq,
      boxSetCoord_apply_self, and_true]
    change T < 2 * T - 1 - (x 0).val ∨ 2 * T - 1 - (x 0).val = T ↔ (x 0).val < T
    omega
  · have hle : (x 0).val ≤ 2 * T := by
      have := (x 0).isLt; simp only [symCylDims_zero] at this; omega
    simp only [isBoxPosPlaq, isBoxNegPlaq, boxReflPlaq, h0, ↓reduceDIte, mkBoxPlaq,
      boxReflSite_apply_zero, and_false, or_false]
    omega

lemma boxReflCube_pos_iff_neg {T : ℕ} {Ms : Fin 3 → ℕ} (c : BoxCube (symCylDims T Ms)) :
    isBoxPosCube (boxReflCube c) ↔ isBoxNegCube c := by
  rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  by_cases h0 : p = 0
  · subst h0
    have hlt : (x 0).val < 2 * T := by simpa only [symCylDims_zero] using hp
    simp only [isBoxPosCube, isBoxNegCube, boxReflCube, ↓reduceDIte, mkBoxCube,
      boxSetCoord_apply_self, and_true]
    change T < 2 * T - 1 - (x 0).val ∨ 2 * T - 1 - (x 0).val = T ↔ (x 0).val < T
    omega
  · have hle : (x 0).val ≤ 2 * T := by
      have := (x 0).isLt; simp only [symCylDims_zero] at this; omega
    simp only [isBoxPosCube, isBoxNegCube, boxReflCube, h0, ↓reduceDIte, mkBoxCube,
      boxReflSite_apply_zero, and_false, or_false]
    omega

/-- Reconstruct a link configuration on `symCylDims T Ms` from `(U₀, U_pos, U_neg)` where `U_neg`
    is parameterized on the positive-half links via `boxReflConfig`. -/
def boxSplitConfig {T : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (P : ({e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} → G) ×
      (({e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G) ×
       ({e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G))) :
    BoxLink (symCylDims T Ms) → G :=
  fun e ↦
    if hs : isBoxSliceLink e then P.1 ⟨e, hs⟩
    else if hp : isBoxPosLink e then P.2.1 ⟨e, hp⟩
    else
      have hneg : isBoxNegLink e := by
        unfold isBoxSliceLink at hs; unfold isBoxPosLink at hp
        unfold isBoxNegLink
        by_cases h0 : e.1.2 = 0 <;> omega
      have hpr : isBoxPosLink (boxReflLink e) := (boxReflLink_pos_iff_neg e).mpr hneg
      if e.1.2 = 0 then (P.2.2 ⟨boxReflLink e, hpr⟩)⁻¹
      else P.2.2 ⟨boxReflLink e, hpr⟩

/-- Reconstruct a center 2-cochain on `symCylDims T Ms` from `(α₀, α_pos, α_neg)` where `α_neg`
    is parameterized on the positive-half plaquettes via `boxReflAlpha`. -/
def boxSplitAlpha {T : ℕ} {Ms : Fin 3 → ℕ} {Z : Type*} [AddCommGroup Z]
    (A : ({p : BoxPlaq (symCylDims T Ms) // isBoxSlicePlaq p} → Z) ×
      (({p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z) ×
       ({p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z))) :
    BoxPlaq (symCylDims T Ms) → Z :=
  fun p ↦
    if hs : isBoxSlicePlaq p then A.1 ⟨p, hs⟩
    else if hp : isBoxPosPlaq p then A.2.1 ⟨p, hp⟩
    else
      have hneg : isBoxNegPlaq p := by
        unfold isBoxSlicePlaq at hs; unfold isBoxPosPlaq at hp
        unfold isBoxNegPlaq
        by_cases h0 : p.1.2.1.1 = 0 <;> omega
      have hpr : isBoxPosPlaq (boxReflPlaq p) := (boxReflPlaq_pos_iff_neg p).mpr hneg
      if p.1.2.1.1 = 0 then -A.2.2 ⟨boxReflPlaq p, hpr⟩
      else A.2.2 ⟨boxReflPlaq p, hpr⟩

lemma boxReflConfig_boxSplitConfig {T : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (U₀ : {e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} → G)
    (U_pos U_neg : {e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G) :
    boxReflConfig (boxSplitConfig (U₀, U_pos, U_neg)) =
      boxSplitConfig (U₀, U_neg, U_pos) := by
  funext e
  by_cases hs : isBoxSliceLink e
  · have hfix := boxReflLink_slice_fix hs
    have hμ0 : e.1.2 ≠ 0 := hs.2
    simp only [boxReflConfig, hμ0, ↓reduceIte, hfix, boxSplitConfig, hs, ↓reduceDIte]
  · by_cases hp : isBoxPosLink e
    · have hneg_r : isBoxNegLink (boxReflLink e) := by
        rw [← boxReflLink_pos_iff_neg, boxReflLink_invol]; exact hp
      have hns_r : ¬ isBoxSliceLink (boxReflLink e) := fun h ↦ by
        unfold isBoxSliceLink at h; unfold isBoxNegLink at hneg_r; omega
      have hnp_r : ¬ isBoxPosLink (boxReflLink e) := fun h ↦ by
        unfold isBoxPosLink at h; unfold isBoxNegLink at hneg_r; omega
      by_cases h0 : e.1.2 = 0
      · have hr0 : (boxReflLink e).1.2 = 0 := by simp [boxReflLink, h0, mkBoxLink]
        simp only [boxReflConfig, h0, ↓reduceIte, boxSplitConfig, hs, hp, hns_r, hnp_r,
          hr0, ↓reduceDIte, boxReflLink_invol, inv_inv]
      · have hr0 : (boxReflLink e).1.2 ≠ 0 := by simp [boxReflLink, h0, mkBoxLink]
        simp only [boxReflConfig, h0, ↓reduceIte, boxSplitConfig, hs, hp, hns_r, hnp_r,
          hr0, ↓reduceDIte, boxReflLink_invol]
    · have hneg : isBoxNegLink e := by
        unfold isBoxSliceLink at hs; unfold isBoxPosLink at hp; unfold isBoxNegLink
        by_cases h0 : e.1.2 = 0 <;> omega
      have hp_r : isBoxPosLink (boxReflLink e) := (boxReflLink_pos_iff_neg e).mpr hneg
      have hns_r : ¬ isBoxSliceLink (boxReflLink e) := fun h ↦ by
        unfold isBoxSliceLink at h; unfold isBoxPosLink at hp_r
        rcases hp_r with hgt | ⟨_, h0⟩
        · omega
        · exact h.2 h0
      by_cases h0 : e.1.2 = 0
      · simp only [boxReflConfig, h0, ↓reduceIte, boxSplitConfig, hs, hp, hns_r, hp_r,
          ↓reduceDIte]
      · simp only [boxReflConfig, h0, ↓reduceIte, boxSplitConfig, hs, hp, hns_r, hp_r,
          ↓reduceDIte]

lemma boxReflAlpha_boxSplitAlpha {T : ℕ} {Ms : Fin 3 → ℕ} {Z : Type*} [AddCommGroup Z]
    (α₀ : {p : BoxPlaq (symCylDims T Ms) // isBoxSlicePlaq p} → Z)
    (α_pos α_neg : {p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z) :
    boxReflAlpha (boxSplitAlpha (α₀, α_pos, α_neg)) =
      boxSplitAlpha (α₀, α_neg, α_pos) := by
  funext p
  by_cases hs : isBoxSlicePlaq p
  · have hfix := boxReflPlaq_slice_fix hs
    have ha0 : p.1.2.1.1 ≠ 0 := hs.2
    simp only [boxReflAlpha, ha0, ↓reduceIte, hfix, boxSplitAlpha, hs, ↓reduceDIte]
  · by_cases hp : isBoxPosPlaq p
    · have hneg_r : isBoxNegPlaq (boxReflPlaq p) := by
        rw [← boxReflPlaq_pos_iff_neg, boxReflPlaq_invol]; exact hp
      have hns_r : ¬ isBoxSlicePlaq (boxReflPlaq p) := fun h ↦ by
        unfold isBoxSlicePlaq at h; unfold isBoxNegPlaq at hneg_r; omega
      have hnp_r : ¬ isBoxPosPlaq (boxReflPlaq p) := fun h ↦ by
        unfold isBoxPosPlaq at h; unfold isBoxNegPlaq at hneg_r; omega
      by_cases h0 : p.1.2.1.1 = 0
      · have hr0 : (boxReflPlaq p).1.2.1.1 = 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
        simp only [boxReflAlpha, h0, ↓reduceIte, boxSplitAlpha, hs, hp, hns_r, hnp_r,
          hr0, ↓reduceDIte, boxReflPlaq_invol, neg_neg]
      · have hr0 : (boxReflPlaq p).1.2.1.1 ≠ 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
        simp only [boxReflAlpha, h0, ↓reduceIte, boxSplitAlpha, hs, hp, hns_r, hnp_r,
          hr0, ↓reduceDIte, boxReflPlaq_invol]
    · have hneg : isBoxNegPlaq p := by
        unfold isBoxSlicePlaq at hs; unfold isBoxPosPlaq at hp; unfold isBoxNegPlaq
        by_cases h0 : p.1.2.1.1 = 0 <;> omega
      have hp_r : isBoxPosPlaq (boxReflPlaq p) := (boxReflPlaq_pos_iff_neg p).mpr hneg
      have hns_r : ¬ isBoxSlicePlaq (boxReflPlaq p) := fun h ↦ by
        unfold isBoxSlicePlaq at h; unfold isBoxPosPlaq at hp_r
        rcases hp_r with hgt | ⟨_, h0⟩
        · omega
        · exact h.2 h0
      by_cases h0 : p.1.2.1.1 = 0
      · simp only [boxReflAlpha, h0, ↓reduceIte, boxSplitAlpha, hs, hp, hns_r, hp_r,
          ↓reduceDIte]
      · simp only [boxReflAlpha, h0, ↓reduceIte, boxSplitAlpha, hs, hp, hns_r, hp_r,
          ↓reduceDIte]

/-- Equivalence splitting `BoxPlaq → Z` into `(Slice, Pos, Neg)`. -/
def boxSplitAlphaEquiv (T : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (({p : BoxPlaq (symCylDims T Ms) // isBoxSlicePlaq p} → Z) ×
      (({p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z) ×
       ({p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z))) ≃
      (BoxPlaq (symCylDims T Ms) → Z) where
  toFun := boxSplitAlpha
  invFun α :=
    (fun p ↦ α p.1, (fun p ↦ α p.1, fun p ↦ boxReflAlpha α p.1))
  left_inv := by
    rintro ⟨α₀, α_pos, α_neg⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext ⟨p, hs⟩
      simp only [boxSplitAlpha, hs, ↓reduceDIte]
    · funext ⟨p, hp⟩
      have hns : ¬ isBoxSlicePlaq p := fun h ↦ by
        unfold isBoxSlicePlaq at h; unfold isBoxPosPlaq at hp
        rcases hp with hgt | ⟨_, h0⟩
        · omega
        · exact h.2 h0
      simp only [boxSplitAlpha, hns, hp, ↓reduceDIte]
    · funext ⟨p, hp⟩
      change boxReflAlpha (boxSplitAlpha (α₀, α_pos, α_neg)) p = α_neg ⟨p, hp⟩
      rw [boxReflAlpha_boxSplitAlpha]
      have hns : ¬ isBoxSlicePlaq p := fun h ↦ by
        unfold isBoxSlicePlaq at h; unfold isBoxPosPlaq at hp
        rcases hp with hgt | ⟨_, h0⟩
        · omega
        · exact h.2 h0
      simp only [boxSplitAlpha, hns, hp, ↓reduceDIte]
  right_inv α := by
    funext p
    by_cases hs : isBoxSlicePlaq p
    · simp only [boxSplitAlpha, hs, ↓reduceDIte]
    · by_cases hp : isBoxPosPlaq p
      · simp only [boxSplitAlpha, hs, hp, ↓reduceDIte]
      · by_cases h0 : p.1.2.1.1 = 0
        · have hr0 : (boxReflPlaq p).1.2.1.1 = 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
          simp only [boxSplitAlpha, hs, hp, ↓reduceDIte, h0, ↓reduceIte,
            boxReflAlpha, hr0, boxReflPlaq_invol, neg_neg]
        · have hr0 : (boxReflPlaq p).1.2.1.1 ≠ 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
          simp only [boxSplitAlpha, hs, hp, ↓reduceDIte, h0, ↓reduceIte,
            boxReflAlpha, hr0, boxReflPlaq_invol]

end SymCylGeometry

section MackPetkovaSiteRP

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Z : Type*} [AddCommGroup Z]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Homeomorphism splitting `BoxLink → G` into `(Slice, Pos, Neg)`. -/
def boxSplitConfigHomeomorph (T : ℕ) (Ms : Fin 3 → ℕ) :
    (({e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} → G) ×
      (({e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G) ×
       ({e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G))) ≃ₜ
      (BoxLink (symCylDims T Ms) → G) where
  toFun := boxSplitConfig
  invFun U :=
    (fun e ↦ U e.1, (fun e ↦ U e.1, fun e ↦ boxReflConfig U e.1))
  left_inv := by
    rintro ⟨U₀, U_pos, U_neg⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext ⟨e, hs⟩
      simp only [boxSplitConfig, hs, ↓reduceDIte]
    · funext ⟨e, hp⟩
      have hns : ¬ isBoxSliceLink e := fun h ↦ by
        unfold isBoxSliceLink at h; unfold isBoxPosLink at hp
        rcases hp with hgt | ⟨_, h0⟩
        · omega
        · exact h.2 h0
      simp only [boxSplitConfig, hns, hp, ↓reduceDIte]
    · funext ⟨e, hp⟩
      change boxReflConfig (boxSplitConfig (U₀, U_pos, U_neg)) e = U_neg ⟨e, hp⟩
      rw [boxReflConfig_boxSplitConfig]
      have hns : ¬ isBoxSliceLink e := fun h ↦ by
        unfold isBoxSliceLink at h; unfold isBoxPosLink at hp
        rcases hp with hgt | ⟨_, h0⟩
        · omega
        · exact h.2 h0
      simp only [boxSplitConfig, hns, hp, ↓reduceDIte]
  right_inv U := by
    funext e
    by_cases hs : isBoxSliceLink e
    · simp only [boxSplitConfig, hs, ↓reduceDIte]
    · by_cases hp : isBoxPosLink e
      · simp only [boxSplitConfig, hs, hp, ↓reduceDIte]
      · by_cases h0 : e.1.2 = 0
        · have hr0 : (boxReflLink e).1.2 = 0 := by simp [boxReflLink, h0, mkBoxLink]
          simp only [boxSplitConfig, hs, hp, ↓reduceDIte, h0, ↓reduceIte,
            boxReflConfig, hr0, boxReflLink_invol, inv_inv]
        · have hr0 : (boxReflLink e).1.2 ≠ 0 := by simp [boxReflLink, h0, mkBoxLink]
          simp only [boxSplitConfig, hs, hp, ↓reduceDIte, h0, ↓reduceIte,
            boxReflConfig, hr0, boxReflLink_invol]
  continuous_toFun := by
    refine continuous_pi fun e ↦ ?_
    by_cases hs : isBoxSliceLink e
    · have hfn : (fun P ↦ boxSplitConfig (G := G) P e) = fun P ↦ P.1 ⟨e, hs⟩ := by
        ext P; simp only [boxSplitConfig, hs, ↓reduceDIte]
      rw [hfn]; exact (continuous_apply _).comp continuous_fst
    · by_cases hp : isBoxPosLink e
      · have hfn : (fun P ↦ boxSplitConfig (G := G) P e) = fun P ↦ P.2.1 ⟨e, hp⟩ := by
          ext P; simp only [boxSplitConfig, hs, hp, ↓reduceDIte]
        rw [hfn]; exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
      · have hneg : isBoxNegLink e := by
          unfold isBoxSliceLink at hs; unfold isBoxPosLink at hp; unfold isBoxNegLink
          by_cases h0 : e.1.2 = 0 <;> omega
        have hpr : isBoxPosLink (boxReflLink e) := (boxReflLink_pos_iff_neg e).mpr hneg
        by_cases h0 : e.1.2 = 0
        · have hfn : (fun P ↦ boxSplitConfig (G := G) P e) =
              fun P ↦ (P.2.2 ⟨boxReflLink e, hpr⟩)⁻¹ := by
            ext P; simp only [boxSplitConfig, hs, hp, ↓reduceDIte, h0, ↓reduceIte]
          rw [hfn]; exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).inv
        · have hfn : (fun P ↦ boxSplitConfig (G := G) P e) =
              fun P ↦ P.2.2 ⟨boxReflLink e, hpr⟩ := by
            ext P; simp only [boxSplitConfig, hs, hp, ↓reduceDIte, h0, ↓reduceIte]
          rw [hfn]; exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun e ↦ continuous_apply e.1)
      (Continuous.prodMk (continuous_pi fun e ↦ continuous_apply e.1)
        (continuous_pi fun e ↦ ?_))
    by_cases h0 : e.1.1.2 = 0
    · have hfn : (fun U : BoxLink (symCylDims T Ms) → G ↦ boxReflConfig U e.1) =
          fun U ↦ (U (boxReflLink e.1))⁻¹ := by
        ext U; simp only [boxReflConfig, h0, ↓reduceIte]
      rw [hfn]; exact (continuous_apply _).inv
    · have hfn : (fun U : BoxLink (symCylDims T Ms) → G ↦ boxReflConfig U e.1) =
          fun U ↦ U (boxReflLink e.1) := by
        ext U; simp only [boxReflConfig, h0, ↓reduceIte]
      rw [hfn]; exact continuous_apply _

omit [T2Space G] in
/-- Splitting `BoxLink → G` into `(Slice, Pos, Neg)` preserves product Haar measure. -/
lemma measurePreserving_boxSplitConfig (T : ℕ) (Ms : Fin 3 → ℕ) :
    let μ₀ : Measure ({e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} → G) :=
      Measure.pi fun _ ↦ probHaar G
    let μp : Measure ({e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G) :=
      Measure.pi fun _ ↦ probHaar G
    MeasurePreserving (boxSplitConfig (T := T) (Ms := Ms) (G := G))
      (μ₀.prod (μp.prod μp)) (boxHaar4D G (symCylDims T Ms)) := by
  intro μ₀ μp
  have : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have : IsProbabilityMeasure μp := by dsimp [μp]; infer_instance
  have hmeas : Measurable (boxSplitConfig (T := T) (Ms := Ms) (G := G)) :=
    (boxSplitConfigHomeomorph G T Ms).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold boxHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let s₀ : {e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} → Set G := fun e ↦ s e.1
  let sp : {e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → Set G := fun e ↦ s e.1
  let sn : {e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → Set G := fun e ↦
    if e.1.1.2 = 0 then Inv.inv ⁻¹' (s (boxReflLink e.1)) else s (boxReflLink e.1)
  have hpre : (boxSplitConfig (T := T) (Ms := Ms) (G := G)) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s₀) ×ˢ ((Set.univ.pi sp) ×ˢ (Set.univ.pi sn)) := by
    ext ⟨U₀, Upos, Uneg⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun ⟨e, hse⟩ ↦ ?_, fun ⟨e, hpe⟩ ↦ ?_, fun ⟨e, hpe⟩ ↦ ?_⟩
      · have he := h e; simpa only [boxSplitConfig, hse, ↓reduceDIte] using he
      · have hns : ¬ isBoxSliceLink e := fun h' ↦ by
          unfold isBoxSliceLink at h'; unfold isBoxPosLink at hpe
          rcases hpe with hgt | ⟨_, h0⟩
          · omega
          · exact h'.2 h0
        have he := h e; simpa only [boxSplitConfig, hns, hpe, ↓reduceDIte] using he
      · set e' := boxReflLink e
        have hneg' : isBoxNegLink e' := by
          rw [← boxReflLink_pos_iff_neg, boxReflLink_invol]; exact hpe
        have hns' : ¬ isBoxSliceLink e' := fun h' ↦ by
          unfold isBoxSliceLink at h'; unfold isBoxNegLink at hneg'; omega
        have hnp' : ¬ isBoxPosLink e' := fun h' ↦ by
          unfold isBoxPosLink at h'; unfold isBoxNegLink at hneg'; omega
        have he' := h e'
        by_cases h0 : e.1.2 = 0
        · have hr0 : e'.1.2 = 0 := by simp [e', boxReflLink, h0, mkBoxLink]
          simp only [sn, h0, ↓reduceIte, Set.mem_preimage]
          simpa only [boxSplitConfig, hns', hnp', ↓reduceDIte, hr0, ↓reduceIte,
            e', boxReflLink_invol] using he'
        · have hr0 : e'.1.2 ≠ 0 := by simp [e', boxReflLink, h0, mkBoxLink]
          simp only [sn, h0, ↓reduceIte]
          simpa only [boxSplitConfig, hns', hnp', ↓reduceDIte, hr0, ↓reduceIte,
            e', boxReflLink_invol] using he'
    · rintro ⟨h0s, hps, hns⟩ e
      by_cases hse : isBoxSliceLink e
      · simpa only [boxSplitConfig, hse, ↓reduceDIte] using h0s ⟨e, hse⟩
      · by_cases hpe : isBoxPosLink e
        · simpa only [boxSplitConfig, hse, hpe, ↓reduceDIte] using hps ⟨e, hpe⟩
        · have hneg : isBoxNegLink e := by
            unfold isBoxSliceLink at hse; unfold isBoxPosLink at hpe; unfold isBoxNegLink
            by_cases h0 : e.1.2 = 0 <;> omega
          have hpr : isBoxPosLink (boxReflLink e) := (boxReflLink_pos_iff_neg e).mpr hneg
          have hne := hns ⟨boxReflLink e, hpr⟩
          by_cases h0 : e.1.2 = 0
          · have hr0 : (boxReflLink e).1.2 = 0 := by simp [boxReflLink, h0, mkBoxLink]
            simp only [sn, hr0, ↓reduceIte, boxReflLink_invol, Set.mem_preimage] at hne
            simpa only [boxSplitConfig, hse, hpe, ↓reduceDIte, h0, ↓reduceIte] using hne
          · have hr0 : (boxReflLink e).1.2 ≠ 0 := by simp [boxReflLink, h0, mkBoxLink]
            simp only [sn, hr0, ↓reduceIte, boxReflLink_invol] at hne
            simpa only [boxSplitConfig, hse, hpe, ↓reduceDIte, h0, ↓reduceIte] using hne
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hsn : ∀ e : {e : BoxLink (symCylDims T Ms) // isBoxPosLink e},
      probHaar G (sn e) = probHaar G (s (boxReflLink e.1)) := by
    intro ⟨e, _⟩
    by_cases h0 : e.1.2 = 0
    · simp only [sn, h0, ↓reduceIte]
      have hmp_inv : MeasurePreserving Inv.inv (probHaar G) (probHaar G) :=
        ⟨continuous_inv.measurable, probHaar_inv G⟩
      exact hmp_inv.measure_preimage (hs (boxReflLink e)).nullMeasurableSet
    · simp only [sn, h0, ↓reduceIte]
  simp_rw [hsn]
  let S_sl := Finset.univ.filter (isBoxSliceLink (T := T) (Ms := Ms))
  let S_pos := Finset.univ.filter (isBoxPosLink (T := T) (Ms := Ms))
  let S_neg := Finset.univ.filter (isBoxNegLink (T := T) (Ms := Ms))
  have hp0 : (∏ e : {e : BoxLink (symCylDims T Ms) // isBoxSliceLink e}, probHaar G (s e.1)) =
      ∏ e ∈ S_sl, probHaar G (s e) := by
    refine Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro ⟨e, hse⟩ _; simp [S_sl, hse]
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; exact Subtype.ext heq
    · intro e he; simp only [S_sl, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hp1 : (∏ e : {e : BoxLink (symCylDims T Ms) // isBoxPosLink e}, probHaar G (s e.1)) =
      ∏ e ∈ S_pos, probHaar G (s e) := by
    refine Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro ⟨e, hpe⟩ _; simp [S_pos, hpe]
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; exact Subtype.ext heq
    · intro e he; simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hp2 : (∏ e : {e : BoxLink (symCylDims T Ms) // isBoxPosLink e},
        probHaar G (s (boxReflLink e.1))) = ∏ e ∈ S_neg, probHaar G (s e) := by
    refine Finset.prod_bij (fun e _ ↦ boxReflLink e.1) ?_ ?_ ?_ ?_
    · intro ⟨e, hpe⟩ _
      simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← boxReflLink_pos_iff_neg, boxReflLink_invol]; exact hpe
    · intro ⟨e1, _⟩ _ ⟨e2, _⟩ _ heq
      apply Subtype.ext
      have := congrArg boxReflLink heq
      simpa only [boxReflLink_invol] using this
    · intro e he
      simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨⟨boxReflLink e, (boxReflLink_pos_iff_neg e).mpr he⟩, Finset.mem_univ _,
        boxReflLink_invol e⟩
    · intro _ _; rfl
  rw [hp0, hp1, hp2]
  have hd_pn : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun e _ hp hn ↦ by
    unfold isBoxPosLink at hp; unfold isBoxNegLink at hn; omega
  have hd_spn : Disjoint S_sl (S_pos ∪ S_neg) := Finset.disjoint_left.mpr fun e hsl hpn ↦ by
    simp only [S_sl, S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hsl hpn
    unfold isBoxSliceLink at hsl; unfold isBoxPosLink isBoxNegLink at hpn
    rcases hpn with (hgt | ⟨_, h0⟩) | hlt
    · omega
    · exact hsl.2 h0
    · omega
  have huniv : S_sl ∪ (S_pos ∪ S_neg) = Finset.univ := by
    ext e
    simp only [S_sl, S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    unfold isBoxSliceLink isBoxPosLink isBoxNegLink
    by_cases h0 : e.1.2 = 0 <;> omega
  rw [← Finset.prod_union hd_pn, ← Finset.prod_union hd_spn, huniv]

/-- Every link on the boundary of a slice or positive-half plaquette is NOT a negative-half link. -/
lemma boxPlaq_links_not_neg {T : ℕ} {Ms : Fin 3 → ℕ} {p : BoxPlaq (symCylDims T Ms)}
    (hp : isBoxSlicePlaq p ∨ isBoxPosPlaq p) :
    let x := p.1.1
    let a := p.1.2.1.1
    let b := p.1.2.1.2
    have hne : a ≠ b := ne_of_lt p.1.2.2
    ¬ isBoxNegLink (mkBoxLink x a p.2.1) ∧
    ¬ isBoxNegLink (mkBoxLink (boxStep x a p.2.1) b
        (by rw [boxStep_apply_ne x p.2.1 hne.symm]; exact p.2.2)) ∧
    ¬ isBoxNegLink (mkBoxLink (boxStep x b p.2.2) a
        (by rw [boxStep_apply_ne x p.2.2 hne]; exact p.2.1)) ∧
    ¬ isBoxNegLink (mkBoxLink x b p.2.2) := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  have hge : T ≤ (x 0).val := by
    dsimp only [isBoxSlicePlaq, isBoxPosPlaq] at hp
    rcases hp with ⟨ht, _⟩ | (hgt | ⟨ht, _⟩) <;> omega
  have hb0 : b ≠ 0 := by intro h; rw [h] at hab; exact absurd hab (Fin.not_lt_zero _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold isBoxNegLink; dsimp only; omega
  · unfold isBoxNegLink; dsimp only
    by_cases ha0 : a = 0
    · subst ha0; rw [boxStep_apply_self]; dsimp only; omega
    · rw [boxStep_apply_ne _ _ (Ne.symm ha0)]; omega
  · unfold isBoxNegLink; dsimp only
    rw [boxStep_apply_ne _ _ hb0.symm]; omega
  · unfold isBoxNegLink; dsimp only; omega

/-- Every face of a slice or positive-half 3-cube is NOT a negative-half plaquette. -/
lemma boxCube_faces_not_neg {T : ℕ} {Ms : Fin 3 → ℕ} {c : BoxCube (symCylDims T Ms)}
    (hc : isBoxSliceCube c ∨ isBoxPosCube c) :
    let x := c.1.1
    let p := c.1.2.1.1
    let q := c.1.2.1.2.1
    let r := c.1.2.1.2.2
    have hpq : p < q := c.1.2.2.1
    have hqr : q < r := c.1.2.2.2
    have hpr : p < r := hpq.trans hqr
    ¬ isBoxNegPlaq (mkBoxPlaq (boxStep x p c.2.1) ⟨(q, r), hqr⟩
        (by rw [boxStep_apply_ne x c.2.1 (ne_of_lt hpq).symm]; exact c.2.2.1)
        (by rw [boxStep_apply_ne x c.2.1 (ne_of_lt hpr).symm]; exact c.2.2.2)) ∧
    ¬ isBoxNegPlaq (mkBoxPlaq x ⟨(q, r), hqr⟩ c.2.2.1 c.2.2.2) ∧
    ¬ isBoxNegPlaq (mkBoxPlaq (boxStep x q c.2.2.1) ⟨(p, r), hpr⟩
        (by rw [boxStep_apply_ne x c.2.2.1 (ne_of_lt hpq)]; exact c.2.1)
        (by rw [boxStep_apply_ne x c.2.2.1 (ne_of_lt hqr).symm]; exact c.2.2.2)) ∧
    ¬ isBoxNegPlaq (mkBoxPlaq x ⟨(p, r), hpr⟩ c.2.1 c.2.2.2) ∧
    ¬ isBoxNegPlaq (mkBoxPlaq (boxStep x r c.2.2.2) ⟨(p, q), hpq⟩
        (by rw [boxStep_apply_ne x c.2.2.2 (ne_of_lt hpr)]; exact c.2.1)
        (by rw [boxStep_apply_ne x c.2.2.2 (ne_of_lt hqr)]; exact c.2.2.1)) ∧
    ¬ isBoxNegPlaq (mkBoxPlaq x ⟨(p, q), hpq⟩ c.2.1 c.2.2.1) := by
  rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  have hge : T ≤ (x 0).val := by
    dsimp only [isBoxSliceCube, isBoxPosCube] at hc
    rcases hc with ⟨ht, _⟩ | (hgt | ⟨ht, _⟩) <;> omega
  have hq0 : q ≠ 0 := by intro h; rw [h] at hpq; exact absurd hpq (Fin.not_lt_zero _)
  have hr0 : r ≠ 0 := by intro h; rw [h] at hqr; exact absurd hqr (Fin.not_lt_zero _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold isBoxNegPlaq; dsimp only
    by_cases hp0 : p = 0
    · subst hp0; rw [boxStep_apply_self]; dsimp only; omega
    · rw [boxStep_apply_ne _ _ (Ne.symm hp0)]; omega
  · unfold isBoxNegPlaq; dsimp only; omega
  · unfold isBoxNegPlaq; dsimp only; rw [boxStep_apply_ne _ _ hq0.symm]; omega
  · unfold isBoxNegPlaq; dsimp only; omega
  · unfold isBoxNegPlaq; dsimp only; rw [boxStep_apply_ne _ _ hr0.symm]; omega
  · unfold isBoxNegPlaq; dsimp only; omega

lemma boxPlaquetteHolonomy_eq_of_eq_on_nonneg {T : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    {U V : BoxLink (symCylDims T Ms) → G}
    (hUV : ∀ e, ¬ isBoxNegLink e → U e = V e)
    {p : BoxPlaq (symCylDims T Ms)} (hp : isBoxSlicePlaq p ∨ isBoxPosPlaq p) :
    boxPlaquetteHolonomy U p = boxPlaquetteHolonomy V p := by
  obtain ⟨h1, h2, h3, h4⟩ := boxPlaq_links_not_neg hp
  unfold boxPlaquetteHolonomy; dsimp only at h1 h2 h3 h4 ⊢
  rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

lemma boxD2_eq_of_eq_on_nonneg {T : ℕ} {Ms : Fin 3 → ℕ} {Z : Type*} [AddCommGroup Z]
    {α β : BoxPlaq (symCylDims T Ms) → Z}
    (hαβ : ∀ p, ¬ isBoxNegPlaq p → α p = β p)
    {c : BoxCube (symCylDims T Ms)} (hc : isBoxSliceCube c ∨ isBoxPosCube c) :
    boxD2 (symCylDims T Ms) Z α c = boxD2 (symCylDims T Ms) Z β c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := boxCube_faces_not_neg hc
  simp only [boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hαβ _ h1, hαβ _ h2, hαβ _ h3, hαβ _ h4, hαβ _ h5, hαβ _ h6]

/-- Every link of a slice plaquette is a slice link. -/
lemma boxSlicePlaq_links_slice {T : ℕ} {Ms : Fin 3 → ℕ} {p : BoxPlaq (symCylDims T Ms)}
    (hp : isBoxSlicePlaq p) :
    let x := p.1.1
    let a := p.1.2.1.1
    let b := p.1.2.1.2
    have hne : a ≠ b := ne_of_lt p.1.2.2
    isBoxSliceLink (mkBoxLink x a p.2.1) ∧
    isBoxSliceLink (mkBoxLink (boxStep x a p.2.1) b
        (by rw [boxStep_apply_ne x p.2.1 hne.symm]; exact p.2.2)) ∧
    isBoxSliceLink (mkBoxLink (boxStep x b p.2.2) a
        (by rw [boxStep_apply_ne x p.2.2 hne]; exact p.2.1)) ∧
    isBoxSliceLink (mkBoxLink x b p.2.2) := by
  rcases p with ⟨⟨x, ⟨⟨a, b⟩, hab⟩⟩, ⟨ha, hb⟩⟩
  rcases hp with ⟨ht, ha0⟩
  dsimp only at ht ha0
  have hb0 : b ≠ 0 := by intro h; rw [h] at hab; exact absurd hab (Fin.not_lt_zero _)
  refine ⟨⟨ht, ha0⟩, ⟨?_, hb0⟩, ⟨?_, ha0⟩, ⟨ht, hb0⟩⟩
  · dsimp only; rw [boxStep_apply_ne _ _ ha0.symm]; exact ht
  · dsimp only; rw [boxStep_apply_ne _ _ hb0.symm]; exact ht

/-- Every face of a slice 3-cube is a slice plaquette. -/
lemma boxSliceCube_faces_slice {T : ℕ} {Ms : Fin 3 → ℕ} {c : BoxCube (symCylDims T Ms)}
    (hc : isBoxSliceCube c) :
    let x := c.1.1
    let p := c.1.2.1.1
    let q := c.1.2.1.2.1
    let r := c.1.2.1.2.2
    have hpq : p < q := c.1.2.2.1
    have hqr : q < r := c.1.2.2.2
    have hpr : p < r := hpq.trans hqr
    isBoxSlicePlaq (mkBoxPlaq (boxStep x p c.2.1) ⟨(q, r), hqr⟩
        (by rw [boxStep_apply_ne x c.2.1 (ne_of_lt hpq).symm]; exact c.2.2.1)
        (by rw [boxStep_apply_ne x c.2.1 (ne_of_lt hpr).symm]; exact c.2.2.2)) ∧
    isBoxSlicePlaq (mkBoxPlaq x ⟨(q, r), hqr⟩ c.2.2.1 c.2.2.2) ∧
    isBoxSlicePlaq (mkBoxPlaq (boxStep x q c.2.2.1) ⟨(p, r), hpr⟩
        (by rw [boxStep_apply_ne x c.2.2.1 (ne_of_lt hpq)]; exact c.2.1)
        (by rw [boxStep_apply_ne x c.2.2.1 (ne_of_lt hqr).symm]; exact c.2.2.2)) ∧
    isBoxSlicePlaq (mkBoxPlaq x ⟨(p, r), hpr⟩ c.2.1 c.2.2.2) ∧
    isBoxSlicePlaq (mkBoxPlaq (boxStep x r c.2.2.2) ⟨(p, q), hpq⟩
        (by rw [boxStep_apply_ne x c.2.2.2 (ne_of_lt hpr)]; exact c.2.1)
        (by rw [boxStep_apply_ne x c.2.2.2 (ne_of_lt hqr)]; exact c.2.2.1)) ∧
    isBoxSlicePlaq (mkBoxPlaq x ⟨(p, q), hpq⟩ c.2.1 c.2.2.1) := by
  rcases c with ⟨⟨x, ⟨⟨p, q, r⟩, ⟨hpq, hqr⟩⟩⟩, ⟨hp, hq, hr⟩⟩
  rcases hc with ⟨ht, hp0⟩
  dsimp only at ht hp0
  have hq0 : q ≠ 0 := by intro h; rw [h] at hpq; exact absurd hpq (Fin.not_lt_zero _)
  have hr0 : r ≠ 0 := by intro h; rw [h] at hqr; exact absurd hqr (Fin.not_lt_zero _)
  refine ⟨⟨?_, hq0⟩, ⟨ht, hq0⟩, ⟨?_, hp0⟩, ⟨ht, hp0⟩, ⟨?_, hp0⟩, ⟨ht, hp0⟩⟩
  · dsimp only; rw [boxStep_apply_ne _ _ hp0.symm]; exact ht
  · dsimp only; rw [boxStep_apply_ne _ _ hq0.symm]; exact ht
  · dsimp only; rw [boxStep_apply_ne _ _ hr0.symm]; exact ht

/-- Slice-only factor of `mpBoltzmann` on `symCylDims T Ms` (plaquettes and 3-cubes lying inside
    the spatial reflection hyperplane `t = T`). -/
def mpSliceWeight {T : ℕ} {Ms : Fin 3 → ℕ} (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (U : BoxLink (symCylDims T Ms) → G) (α : BoxPlaq (symCylDims T Ms) → Z) : ℝ :=
  Real.exp (β_G * ∑ p ∈ Finset.univ.filter isBoxSlicePlaq, s_G (boxPlaquetteHolonomy U p) +
      β_f * ∑ p ∈ Finset.univ.filter isBoxSlicePlaq,
        s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)) *
    ∏ c ∈ Finset.univ.filter isBoxSliceCube, W_c (boxD2 (symCylDims T Ms) Z α c)

/-- Strict positive-half factor of `mpBoltzmann` on `symCylDims T Ms`. -/
def mpPosWeight {T : ℕ} {Ms : Fin 3 → ℕ} (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (U : BoxLink (symCylDims T Ms) → G) (α : BoxPlaq (symCylDims T Ms) → Z) : ℝ :=
  Real.exp (β_G * ∑ p ∈ Finset.univ.filter isBoxPosPlaq, s_G (boxPlaquetteHolonomy U p) +
      β_f * ∑ p ∈ Finset.univ.filter isBoxPosPlaq,
        s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)) *
    ∏ c ∈ Finset.univ.filter isBoxPosCube, W_c (boxD2 (symCylDims T Ms) Z α c)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Exact factorization of `mpBoltzmann` across `t = T`:
    `mpBoltzmann U α = mpSliceWeight U α * mpPosWeight U α * mpPosWeight (Θ U) (Θ α)`. -/
lemma mpBoltzmann_factor_siteRP {T : ℕ} {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ}
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_inv : ∀ u, s_G u⁻¹ = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (hsf_inv : ∀ u, s_f u⁻¹ = s_f u)
    (β_G β_f : ℝ) {W_c : Z → ℝ} (hW_even : ∀ z, W_c (-z) = W_c z)
    (U : BoxLink (symCylDims T Ms) → G) (α : BoxPlaq (symCylDims T Ms) → Z) :
    mpBoltzmann G ι s_G s_f β_G β_f W_c U α =
      mpSliceWeight G ι s_G s_f β_G β_f W_c U α *
        mpPosWeight G ι s_G s_f β_G β_f W_c U α *
        mpPosWeight G ι s_G s_f β_G β_f W_c (boxReflConfig U) (boxReflAlpha α) := by
  have hsG_refl : ∀ p : BoxPlaq (symCylDims T Ms),
      s_G (boxPlaquetteHolonomy (boxReflConfig U) (boxReflPlaq p)) =
        s_G (boxPlaquetteHolonomy U p) := by
    intro p
    obtain ⟨hsp, htl⟩ := boxPlaquetteHolonomy_boxReflConfig U p
    by_cases h0 : p.1.2.1.1 = 0
    · obtain ⟨g, hg⟩ := htl h0
      rw [hg, hsG_conj, hsG_inv]
    · rw [hsp h0]
  have hsf_refl : ∀ p : BoxPlaq (symCylDims T Ms),
      s_f ((ι (boxReflAlpha α (boxReflPlaq p)))⁻¹ *
          boxPlaquetteHolonomy (boxReflConfig U) (boxReflPlaq p)) =
        s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p) := by
    intro p
    obtain ⟨hsp, htl⟩ := boxPlaquetteHolonomy_boxReflConfig U p
    by_cases h0 : p.1.2.1.1 = 0
    · have hr0 : (boxReflPlaq p).1.2.1.1 = 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
      obtain ⟨g, hg⟩ := htl h0
      simp only [boxReflAlpha, hr0, ↓reduceIte, boxReflPlaq_invol, hg]
      rw [center_hom_inv hι0 hι_add, inv_inv]
      have hcomm : ι (α p) * (g * (boxPlaquetteHolonomy U p)⁻¹ * g⁻¹) =
          g * ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)⁻¹ * g⁻¹ := by
        rw [_root_.mul_inv_rev, inv_inv]
        calc ι (α p) * (g * (boxPlaquetteHolonomy U p)⁻¹ * g⁻¹)
            = (ι (α p) * g) * (boxPlaquetteHolonomy U p)⁻¹ * g⁻¹ := by group
          _ = (g * ι (α p)) * (boxPlaquetteHolonomy U p)⁻¹ * g⁻¹ := by rw [hι_center]
          _ = g * (ι (α p) * (boxPlaquetteHolonomy U p)⁻¹) * g⁻¹ := by group
          _ = g * ((boxPlaquetteHolonomy U p)⁻¹ * ι (α p)) * g⁻¹ := by rw [hι_center]
      rw [hcomm, hsf_conj, hsf_inv]
    · have hr0 : (boxReflPlaq p).1.2.1.1 ≠ 0 := by simp [boxReflPlaq, h0, mkBoxPlaq]
      simp only [boxReflAlpha, hr0, ↓reduceIte, boxReflPlaq_invol, hsp h0]
  have hW_refl : ∀ c : BoxCube (symCylDims T Ms),
      W_c (boxD2 (symCylDims T Ms) Z (boxReflAlpha α) (boxReflCube c)) =
        W_c (boxD2 (symCylDims T Ms) Z α c) := by
    intro c
    rw [boxD2_boxReflAlpha]
    split_ifs
    · exact hW_even _
    · rfl
  have hplaq_sum : ∀ f : BoxPlaq (symCylDims T Ms) → ℝ,
      ∑ p : BoxPlaq (symCylDims T Ms), f p =
        (∑ p ∈ Finset.univ.filter isBoxSlicePlaq, f p) +
        (∑ p ∈ Finset.univ.filter isBoxPosPlaq, f p) +
        (∑ p ∈ Finset.univ.filter isBoxNegPlaq, f p) := by
    intro f
    have hd_pn : Disjoint (Finset.univ.filter (isBoxPosPlaq (T := T) (Ms := Ms)))
        (Finset.univ.filter isBoxNegPlaq) :=
      Finset.disjoint_filter.mpr fun p _ hp hn ↦ by
        unfold isBoxPosPlaq at hp; unfold isBoxNegPlaq at hn; omega
    have hd_spn : Disjoint (Finset.univ.filter (isBoxSlicePlaq (T := T) (Ms := Ms)))
        (Finset.univ.filter isBoxPosPlaq ∪ Finset.univ.filter isBoxNegPlaq) :=
      Finset.disjoint_left.mpr fun p hsl hpn ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hsl hpn
        unfold isBoxSlicePlaq at hsl; unfold isBoxPosPlaq isBoxNegPlaq at hpn
        rcases hpn with (hgt | ⟨_, h0⟩) | hlt
        · omega
        · exact hsl.2 h0
        · omega
    have huniv : Finset.univ.filter (isBoxSlicePlaq (T := T) (Ms := Ms)) ∪
        (Finset.univ.filter isBoxPosPlaq ∪ Finset.univ.filter isBoxNegPlaq) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      unfold isBoxSlicePlaq isBoxPosPlaq isBoxNegPlaq
      by_cases h0 : p.1.2.1.1 = 0 <;> omega
    calc ∑ p : BoxPlaq (symCylDims T Ms), f p
        = ∑ p ∈ Finset.univ.filter isBoxSlicePlaq ∪
            (Finset.univ.filter isBoxPosPlaq ∪ Finset.univ.filter isBoxNegPlaq), f p := by
          rw [huniv]
      _ = (∑ p ∈ Finset.univ.filter isBoxSlicePlaq, f p) +
          (∑ p ∈ Finset.univ.filter isBoxPosPlaq, f p) +
          (∑ p ∈ Finset.univ.filter isBoxNegPlaq, f p) := by
          rw [Finset.sum_union hd_spn, Finset.sum_union hd_pn, ← add_assoc]
  have hplaq_neg_bij : ∀ f : BoxPlaq (symCylDims T Ms) → ℝ,
      ∑ p ∈ Finset.univ.filter isBoxNegPlaq, f p =
        ∑ p ∈ Finset.univ.filter isBoxPosPlaq, f (boxReflPlaq p) := by
    intro f
    refine Finset.sum_bij (fun p _ ↦ boxReflPlaq p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (boxReflPlaq_pos_iff_neg p).mpr hp
    · intro p1 _ p2 _ heq
      have := congrArg boxReflPlaq heq; simpa only [boxReflPlaq_invol] using this
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨boxReflPlaq p, ?_, boxReflPlaq_invol p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← boxReflPlaq_pos_iff_neg, boxReflPlaq_invol]; exact hp
    · intro p _; rw [boxReflPlaq_invol]
  have hcube_prod : ∀ f : BoxCube (symCylDims T Ms) → ℝ,
      ∏ c : BoxCube (symCylDims T Ms), f c =
        (∏ c ∈ Finset.univ.filter isBoxSliceCube, f c) *
        (∏ c ∈ Finset.univ.filter isBoxPosCube, f c) *
        (∏ c ∈ Finset.univ.filter isBoxNegCube, f c) := by
    intro f
    have hd_pn : Disjoint (Finset.univ.filter (isBoxPosCube (T := T) (Ms := Ms)))
        (Finset.univ.filter isBoxNegCube) :=
      Finset.disjoint_filter.mpr fun c _ hp hn ↦ by
        unfold isBoxPosCube at hp; unfold isBoxNegCube at hn; omega
    have hd_spn : Disjoint (Finset.univ.filter (isBoxSliceCube (T := T) (Ms := Ms)))
        (Finset.univ.filter isBoxPosCube ∪ Finset.univ.filter isBoxNegCube) :=
      Finset.disjoint_left.mpr fun c hsl hpn ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hsl hpn
        unfold isBoxSliceCube at hsl; unfold isBoxPosCube isBoxNegCube at hpn
        rcases hpn with (hgt | ⟨_, h0⟩) | hlt
        · omega
        · exact hsl.2 h0
        · omega
    have huniv : Finset.univ.filter (isBoxSliceCube (T := T) (Ms := Ms)) ∪
        (Finset.univ.filter isBoxPosCube ∪ Finset.univ.filter isBoxNegCube) = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      unfold isBoxSliceCube isBoxPosCube isBoxNegCube
      by_cases h0 : c.1.2.1.1 = 0 <;> omega
    calc ∏ c : BoxCube (symCylDims T Ms), f c
        = ∏ c ∈ Finset.univ.filter isBoxSliceCube ∪
            (Finset.univ.filter isBoxPosCube ∪ Finset.univ.filter isBoxNegCube), f c := by
          rw [huniv]
      _ = (∏ c ∈ Finset.univ.filter isBoxSliceCube, f c) *
          (∏ c ∈ Finset.univ.filter isBoxPosCube, f c) *
          (∏ c ∈ Finset.univ.filter isBoxNegCube, f c) := by
          rw [Finset.prod_union hd_spn, Finset.prod_union hd_pn, ← mul_assoc]
  have hcube_neg_bij : ∀ f : BoxCube (symCylDims T Ms) → ℝ,
      ∏ c ∈ Finset.univ.filter isBoxNegCube, f c =
        ∏ c ∈ Finset.univ.filter isBoxPosCube, f (boxReflCube c) := by
    intro f
    refine Finset.prod_bij (fun c _ ↦ boxReflCube c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact (boxReflCube_pos_iff_neg c).mpr hc
    · intro c1 _ c2 _ heq
      have := congrArg boxReflCube heq; simpa only [boxReflCube_invol] using this
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      refine ⟨boxReflCube c, ?_, boxReflCube_invol c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← boxReflCube_pos_iff_neg, boxReflCube_invol]; exact hc
    · intro c _; rw [boxReflCube_invol]
  unfold mpBoltzmann mpSliceWeight mpPosWeight
  rw [hplaq_sum (fun p ↦ s_G (boxPlaquetteHolonomy U p)),
    hplaq_sum (fun p ↦ s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)),
    hplaq_neg_bij (fun p ↦ s_G (boxPlaquetteHolonomy U p)),
    hplaq_neg_bij (fun p ↦ s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)),
    hcube_prod (fun c ↦ W_c (boxD2 (symCylDims T Ms) Z α c)),
    hcube_neg_bij (fun c ↦ W_c (boxD2 (symCylDims T Ms) Z α c))]
  have hnegG : (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
        s_G (boxPlaquetteHolonomy U (boxReflPlaq p))) =
      ∑ p ∈ Finset.univ.filter isBoxPosPlaq,
        s_G (boxPlaquetteHolonomy (boxReflConfig U) p) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa only [boxReflPlaq_invol] using (hsG_refl (boxReflPlaq p)).symm
  have hnegf : (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
        s_f ((ι (α (boxReflPlaq p)))⁻¹ * boxPlaquetteHolonomy U (boxReflPlaq p))) =
      ∑ p ∈ Finset.univ.filter isBoxPosPlaq,
        s_f ((ι (boxReflAlpha α p))⁻¹ * boxPlaquetteHolonomy (boxReflConfig U) p) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa only [boxReflPlaq_invol] using (hsf_refl (boxReflPlaq p)).symm
  have hnegW : (∏ c ∈ Finset.univ.filter isBoxPosCube,
        W_c (boxD2 (symCylDims T Ms) Z α (boxReflCube c))) =
      ∏ c ∈ Finset.univ.filter isBoxPosCube,
        W_c (boxD2 (symCylDims T Ms) Z (boxReflAlpha α) c) := by
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simpa only [boxReflCube_invol] using (hW_refl (boxReflCube c)).symm
  rw [hnegG, hnegf, hnegW]
  have hexp :
      Real.exp (β_G * ((∑ p ∈ Finset.univ.filter isBoxSlicePlaq, s_G (boxPlaquetteHolonomy U p)) +
          (∑ p ∈ Finset.univ.filter isBoxPosPlaq, s_G (boxPlaquetteHolonomy U p)) +
          (∑ p ∈ Finset.univ.filter isBoxPosPlaq, s_G (boxPlaquetteHolonomy (boxReflConfig U) p))) +
        β_f * ((∑ p ∈ Finset.univ.filter isBoxSlicePlaq,
            s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)) +
          (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
            s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p)) +
          (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
            s_f ((ι (boxReflAlpha α p))⁻¹ * boxPlaquetteHolonomy (boxReflConfig U) p)))) =
      Real.exp (β_G * (∑ p ∈ Finset.univ.filter isBoxSlicePlaq, s_G (boxPlaquetteHolonomy U p)) +
          β_f * (∑ p ∈ Finset.univ.filter isBoxSlicePlaq,
            s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p))) *
      Real.exp (β_G * (∑ p ∈ Finset.univ.filter isBoxPosPlaq, s_G (boxPlaquetteHolonomy U p)) +
          β_f * (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
            s_f ((ι (α p))⁻¹ * boxPlaquetteHolonomy U p))) *
      Real.exp (β_G * (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
            s_G (boxPlaquetteHolonomy (boxReflConfig U) p)) +
          β_f * (∑ p ∈ Finset.univ.filter isBoxPosPlaq,
            s_f ((ι (boxReflAlpha α p))⁻¹ * boxPlaquetteHolonomy (boxReflConfig U) p))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp]
  ring

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_boxReflConfig (T : ℕ) (Ms : Fin 3 → ℕ) :
    Continuous (boxReflConfig (T := T) (Ms := Ms) (G := G)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases h0 : e.1.2 = 0
  · have hfn : (fun U ↦ boxReflConfig (T := T) (Ms := Ms) (G := G) U e) =
        fun U ↦ (U (boxReflLink e))⁻¹ := by
      ext U; simp only [boxReflConfig, h0, ↓reduceIte]
    rw [hfn]; exact (continuous_apply _).inv
  · have hfn : (fun U ↦ boxReflConfig (T := T) (Ms := Ms) (G := G) U e) =
        fun U ↦ U (boxReflLink e) := by
      ext U; simp only [boxReflConfig, h0, ↓reduceIte]
    rw [hfn]; exact continuous_apply _

private lemma mpSiteRP_fubini_nonneg
    {α₀ α₁ β₀ β₁ : Type*}
    [TopologicalSpace α₀] [CompactSpace α₀] [MeasurableSpace α₀] [BorelSpace α₀]
    [SecondCountableTopology α₀]
    [TopologicalSpace α₁] [CompactSpace α₁] [MeasurableSpace α₁] [BorelSpace α₁]
    [SecondCountableTopology α₁]
    [Fintype β₀] [Fintype β₁]
    (μ₀ : Measure α₀) [IsProbabilityMeasure μ₀]
    (μp : Measure α₁) [IsProbabilityMeasure μp]
    (W_sl : α₀ → β₀ → ℝ) (Gpos : α₀ → β₀ → α₁ → β₁ → ℝ)
    (hW_nn : ∀ u a, 0 ≤ W_sl u a)
    (hW_cont : ∀ a, Continuous (fun u ↦ W_sl u a))
    (hG_cont : ∀ a b, Continuous (fun q : α₀ × α₁ ↦ Gpos q.1 a q.2 b)) :
    0 ≤ ∑ A : β₀ × (β₁ × β₁),
      ∫ P : α₀ × (α₁ × α₁),
        W_sl P.1 A.1 * Gpos P.1 A.1 P.2.1 A.2.1 * Gpos P.1 A.1 P.2.2 A.2.2
        ∂(μ₀.prod (μp.prod μp)) := by
  have hFubini : ∀ (α₀' : β₀) (α_p α_n : β₁),
      (∫ P : α₀ × (α₁ × α₁),
          W_sl P.1 α₀' * Gpos P.1 α₀' P.2.1 α_p * Gpos P.1 α₀' P.2.2 α_n
          ∂(μ₀.prod (μp.prod μp))) =
      ∫ U₀ : α₀, W_sl U₀ α₀' *
        (∫ U_p : α₁, Gpos U₀ α₀' U_p α_p ∂μp) *
        (∫ U_n : α₁, Gpos U₀ α₀' U_n α_n ∂μp) ∂μ₀ := by
    intro α₀' α_p α_n
    have hcont3 : Continuous (fun P : α₀ × (α₁ × α₁) ↦
        W_sl P.1 α₀' * Gpos P.1 α₀' P.2.1 α_p * Gpos P.1 α₀' P.2.2 α_n) := by
      have hc1 : Continuous (fun P : α₀ × (α₁ × α₁) ↦ W_sl P.1 α₀') :=
        (hW_cont α₀').comp continuous_fst
      have hc2 : Continuous (fun P : α₀ × (α₁ × α₁) ↦ Gpos P.1 α₀' P.2.1 α_p) :=
        (hG_cont α₀' α_p).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hc3 : Continuous (fun P : α₀ × (α₁ × α₁) ↦ Gpos P.1 α₀' P.2.2 α_n) :=
        (hG_cont α₀' α_n).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (hc1.mul hc2).mul hc3
    have hint3 : Integrable (fun P : α₀ × (α₁ × α₁) ↦
        W_sl P.1 α₀' * Gpos P.1 α₀' P.2.1 α_p * Gpos P.1 α₀' P.2.2 α_n) (μ₀.prod (μp.prod μp)) :=
      hcont3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hint3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U₀ ↦ ?_)
    have hcont2 : Continuous (fun q : α₁ × α₁ ↦
        W_sl U₀ α₀' * Gpos U₀ α₀' q.1 α_p * Gpos U₀ α₀' q.2 α_n) := by
      have hc2 : Continuous (fun q : α₁ × α₁ ↦ Gpos U₀ α₀' q.1 α_p) :=
        (hG_cont α₀' α_p).comp (continuous_const.prodMk continuous_fst)
      have hc3 : Continuous (fun q : α₁ × α₁ ↦ Gpos U₀ α₀' q.2 α_n) :=
        (hG_cont α₀' α_n).comp (continuous_const.prodMk continuous_snd)
      exact (continuous_const.mul hc2).mul hc3
    have hint2 : Integrable (fun q : α₁ × α₁ ↦
        W_sl U₀ α₀' * Gpos U₀ α₀' q.1 α_p * Gpos U₀ α₀' q.2 α_n) (μp.prod μp) :=
      hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only
    rw [integral_prod _ hint2]
    simp_rw [integral_const_mul, integral_mul_const]
    rw [integral_const_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun α₀' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [hFubini α₀']
  have hint_slice : ∀ α_p α_n : β₁, Integrable (fun U₀ : α₀ ↦
      W_sl U₀ α₀' * (∫ U_p : α₁, Gpos U₀ α₀' U_p α_p ∂μp) *
        (∫ U_n : α₁, Gpos U₀ α₀' U_n α_n ∂μp)) μ₀ := by
    intro α_p α_n
    have hcont_I : ∀ α' : β₁, Continuous (fun U₀ : α₀ ↦
        ∫ U_p : α₁, Gpos U₀ α₀' U_p α' ∂μp) := by
      intro α'
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hG_cont α₀' α').continuousOn
      exact continuous_of_dominated (bound := fun _ ↦ C)
        (fun U₀ ↦ ((hG_cont α₀' α').comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun U₀ ↦ Filter.Eventually.of_forall fun U_p ↦ hC (U₀, U_p) (Set.mem_univ _))
        (integrable_const C)
        (Filter.Eventually.of_forall fun U_p ↦
          (hG_cont α₀' α').comp (continuous_id.prodMk continuous_const))
    exact (((hW_cont α₀').mul (hcont_I α_p)).mul (hcont_I α_n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hstep1 : ∀ α_p : β₁,
      (∑ α_n : β₁, ∫ U₀ : α₀,
        W_sl U₀ α₀' * (∫ U_p : α₁, Gpos U₀ α₀' U_p α_p ∂μp) *
          (∫ U_n : α₁, Gpos U₀ α₀' U_n α_n ∂μp) ∂μ₀) =
      ∫ U₀ : α₀, ∑ α_n : β₁,
        W_sl U₀ α₀' * (∫ U_p : α₁, Gpos U₀ α₀' U_p α_p ∂μp) *
          (∫ U_n : α₁, Gpos U₀ α₀' U_n α_n ∂μp) ∂μ₀ := fun α_p ↦
    (integral_finsetSum Finset.univ fun α_n _ ↦ hint_slice α_p α_n).symm
  simp_rw [hstep1]
  rw [← integral_finsetSum Finset.univ fun α_p _ ↦
    integrable_finsetSum _ fun α_n _ ↦ hint_slice α_p α_n]
  refine integral_nonneg fun U₀ ↦ ?_
  have hsq :
      (∑ α_p : β₁, ∑ α_n : β₁,
        W_sl U₀ α₀' * (∫ U_p : α₁, Gpos U₀ α₀' U_p α_p ∂μp) *
          (∫ U_n : α₁, Gpos U₀ α₀' U_n α_n ∂μp)) =
      W_sl U₀ α₀' * (∑ α_p : β₁, ∫ U_p : α₁, Gpos U₀ α₀' U_p α_p ∂μp) ^ 2 := by
    let I : β₁ → ℝ := fun α' ↦ ∫ U_p : α₁, Gpos U₀ α₀' U_p α' ∂μp
    change (∑ α_p : β₁, ∑ α_n : β₁, W_sl U₀ α₀' * I α_p * I α_n) =
      W_sl U₀ α₀' * (∑ α_p : β₁, I α_p) ^ 2
    calc (∑ α_p : β₁, ∑ α_n : β₁, W_sl U₀ α₀' * I α_p * I α_n)
        = ∑ α_p : β₁, (W_sl U₀ α₀' * I α_p) * ∑ α_n : β₁, I α_n :=
          Finset.sum_congr rfl fun α_p _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ α_p : β₁, W_sl U₀ α₀' * I α_p) * ∑ α_n : β₁, I α_n :=
          (Finset.sum_mul _ _ _).symm
      _ = (W_sl U₀ α₀' * ∑ α_p : β₁, I α_p) * ∑ α_n : β₁, I α_n := by
          rw [← Finset.mul_sum]
      _ = W_sl U₀ α₀' * (∑ α_p : β₁, I α_p) ^ 2 := by rw [sq]; ring
  rw [hsq]
  exact mul_nonneg (hW_nn U₀ α₀') (sq_nonneg _)

omit [T2Space G] in
/-- **(b1) Mack-Petkova / de Forcrand-Jahn Site Reflection Positivity (`mpExpect_site_reflection_positive`):**
    On ANY symmetric open 4D cylinder `symCylDims T Ms` across the spatial hyperplane `t = T`
    (where NO 3-cube crosses `t = T`), for ANY reflection-even nonnegative cube weight `W_c`
    (including both hard `mpHardCubeWeight` and soft `mpSoftZ2CubeWeight lam`), EVERY continuous
    positive-half observable `F(U, α)` satisfies `0 ≤ ⟨(Θ F) · F⟩_MP` unconditionally! -/
theorem mpExpect_site_reflection_positive [Fintype Z] {T : ℕ} {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_inv : ∀ u, s_G u⁻¹ = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (hsf_inv : ∀ u, s_f u⁻¹ = s_f u)
    (β_G β_f : ℝ) {W_c : Z → ℝ}
    (hW_nn : ∀ z, 0 ≤ W_c z) (hW0 : 0 < W_c 0) (hW_even : ∀ z, W_c (-z) = W_c z)
    {F : (BoxLink (symCylDims T Ms) → G) → (BoxPlaq (symCylDims T Ms) → Z) → ℝ}
    (hF_cont : ∀ α, Continuous (fun U ↦ F U α))
    (hF_supp : ∀ U V α β,
      (∀ e, ¬ isBoxNegLink e → U e = V e) →
      (∀ p, ¬ isBoxNegPlaq p → α p = β p) → F U α = F V β) :
    0 ≤ mpExpect G (symCylDims T Ms) ι s_G s_f β_G β_f W_c
      (fun U α ↦ F (boxReflConfig U) (boxReflAlpha α) * F U α) := by
  classical
  unfold mpExpect
  refine div_nonneg ?_ (mpPartition_pos G hsG hsf β_G β_f hW_nn hW0 ι (symCylDims T Ms)).le
  let SliceU := {e : BoxLink (symCylDims T Ms) // isBoxSliceLink e} → G
  let PosU := {e : BoxLink (symCylDims T Ms) // isBoxPosLink e} → G
  let SliceA := {p : BoxPlaq (symCylDims T Ms) // isBoxSlicePlaq p} → Z
  let PosA := {p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z
  have : Fintype SliceA := by dsimp only [SliceA]; infer_instance
  have : Fintype PosA := by dsimp only [PosA]; infer_instance
  have : Fintype ({p : BoxPlaq (symCylDims T Ms) // isBoxSlicePlaq p} → Z) := inferInstance
  have : Fintype ({p : BoxPlaq (symCylDims T Ms) // isBoxPosPlaq p} → Z) := inferInstance
  let μ₀ : Measure SliceU := Measure.pi fun _ ↦ probHaar G
  let μp : Measure PosU := Measure.pi fun _ ↦ probHaar G
  have : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have : IsProbabilityMeasure μp := by dsimp [μp]; infer_instance
  have hmp : MeasurePreserving (boxSplitConfig (T := T) (Ms := Ms) (G := G))
      (μ₀.prod (μp.prod μp)) (boxHaar4D G (symCylDims T Ms)) :=
    measurePreserving_boxSplitConfig G T Ms
  have hsum_eq :
      (∑ α : BoxPlaq (symCylDims T Ms) → Z,
        ∫ U : BoxLink (symCylDims T Ms) → G,
          mpBoltzmann G ι s_G s_f β_G β_f W_c U α *
            (F (boxReflConfig U) (boxReflAlpha α) * F U α) ∂(boxHaar4D G (symCylDims T Ms))) =
      ∑ A : SliceA × (PosA × PosA),
        ∫ P : SliceU × (PosU × PosU),
          mpBoltzmann G ι s_G s_f β_G β_f W_c (boxSplitConfig P) (boxSplitAlpha A) *
            (F (boxReflConfig (boxSplitConfig P)) (boxReflAlpha (boxSplitAlpha A)) *
              F (boxSplitConfig P) (boxSplitAlpha A)) ∂(μ₀.prod (μp.prod μp)) := by
    rw [← Equiv.sum_comp (boxSplitAlphaEquiv T Ms Z)]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hcont_int : Continuous (fun U : BoxLink (symCylDims T Ms) → G ↦
        mpBoltzmann G ι s_G s_f β_G β_f W_c U (boxSplitAlpha A) *
          (F (boxReflConfig U) (boxReflAlpha (boxSplitAlpha A)) * F U (boxSplitAlpha A))) :=
      (continuous_mpBoltzmann G hsG hsf β_G β_f W_c (boxSplitAlpha A)).mul
        (((hF_cont _).comp (continuous_boxReflConfig G T Ms)).mul (hF_cont _))
    exact (integral_comp_of_measurePreserving hmp hcont_int.aestronglyMeasurable).symm
  rw [hsum_eq]
  -- Define slice weight W_sl(U₀, α₀) and positive-half integrand Gpos(U₀, α₀, U_pos, α_pos)
  let W_sl : SliceU → SliceA → ℝ := fun U₀ α₀ ↦
    mpSliceWeight G ι s_G s_f β_G β_f W_c
      (boxSplitConfig (U₀, fun _ ↦ 1, fun _ ↦ 1))
      (boxSplitAlpha (α₀, fun _ ↦ 0, fun _ ↦ 0))
  let Gpos : SliceU → SliceA → PosU → PosA → ℝ := fun U₀ α₀ U_p α_p ↦
    mpPosWeight G ι s_G s_f β_G β_f W_c
      (boxSplitConfig (U₀, U_p, fun _ ↦ 1))
      (boxSplitAlpha (α₀, α_p, fun _ ↦ 0)) *
    F (boxSplitConfig (U₀, U_p, fun _ ↦ 1))
      (boxSplitAlpha (α₀, α_p, fun _ ↦ 0))
  have hW_sl_nn : ∀ U₀ α₀, 0 ≤ W_sl U₀ α₀ := fun U₀ α₀ ↦
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ hW_nn _)
  have hW_sl_eq : ∀ U₀ U_p U_n α₀ α_p α_n,
      mpSliceWeight G ι s_G s_f β_G β_f W_c
        (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)) = W_sl U₀ α₀ := by
    intro U₀ U_p U_n α₀ α_p α_n
    unfold W_sl mpSliceWeight
    have hU_sl : ∀ e, isBoxSliceLink e →
        boxSplitConfig (U₀, U_p, U_n) e = boxSplitConfig (U₀, fun _ ↦ 1, fun _ ↦ 1) e := by
      intro e hs; simp only [boxSplitConfig, hs, ↓reduceDIte]
    have hA_sl : ∀ p, isBoxSlicePlaq p →
        boxSplitAlpha (α₀, α_p, α_n) p = boxSplitAlpha (α₀, fun _ ↦ 0, fun _ ↦ 0) p := by
      intro p hs; simp only [boxSplitAlpha, hs, ↓reduceDIte]
    refine congrArg₂ (· * ·) (congrArg Real.exp (congrArg₂ (· + ·)
      (congrArg (β_G * ·) ?_) (congrArg (β_f * ·) ?_))) ?_
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hsp : isBoxSlicePlaq p := (Finset.mem_filter.mp hp).2
      obtain ⟨h1, h2, h3, h4⟩ := boxSlicePlaq_links_slice hsp
      unfold boxPlaquetteHolonomy; dsimp only at h1 h2 h3 h4 ⊢
      rw [hU_sl _ h1, hU_sl _ h2, hU_sl _ h3, hU_sl _ h4]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hsp : isBoxSlicePlaq p := (Finset.mem_filter.mp hp).2
      obtain ⟨h1, h2, h3, h4⟩ := boxSlicePlaq_links_slice hsp
      rw [hA_sl p hsp]
      unfold boxPlaquetteHolonomy; dsimp only at h1 h2 h3 h4 ⊢
      rw [hU_sl _ h1, hU_sl _ h2, hU_sl _ h3, hU_sl _ h4]
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      have hsc : isBoxSliceCube c := (Finset.mem_filter.mp hc).2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := boxSliceCube_faces_slice hsc
      simp only [boxD2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hA_sl _ h1, hA_sl _ h2, hA_sl _ h3, hA_sl _ h4, hA_sl _ h5, hA_sl _ h6]
  have hPos_eq : ∀ U₀ U_p U_n α₀ α_p α_n,
      mpPosWeight G ι s_G s_f β_G β_f W_c
          (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)) *
        F (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)) =
      Gpos U₀ α₀ U_p α_p := by
    intro U₀ U_p U_n α₀ α_p α_n
    have hU_nn : ∀ e, ¬ isBoxNegLink e →
        boxSplitConfig (U₀, U_p, U_n) e = boxSplitConfig (U₀, U_p, fun _ ↦ 1) e := by
      intro e hne
      by_cases hs : isBoxSliceLink e
      · simp only [boxSplitConfig, hs, ↓reduceDIte]
      · have hp : isBoxPosLink e := by
          unfold isBoxSliceLink at hs; unfold isBoxNegLink at hne; unfold isBoxPosLink
          by_cases h0 : e.1.2 = 0 <;> omega
        simp only [boxSplitConfig, hs, hp, ↓reduceDIte]
    have hA_nn : ∀ p, ¬ isBoxNegPlaq p →
        boxSplitAlpha (α₀, α_p, α_n) p = boxSplitAlpha (α₀, α_p, fun _ ↦ 0) p := by
      intro p hnp
      by_cases hs : isBoxSlicePlaq p
      · simp only [boxSplitAlpha, hs, ↓reduceDIte]
      · have hp : isBoxPosPlaq p := by
          unfold isBoxSlicePlaq at hs; unfold isBoxNegPlaq at hnp; unfold isBoxPosPlaq
          by_cases h0 : p.1.2.1.1 = 0 <;> omega
        simp only [boxSplitAlpha, hs, hp, ↓reduceDIte]
    dsimp only [Gpos]
    refine congrArg₂ (· * ·) ?_ (hF_supp _ _ _ _ hU_nn hA_nn)
    unfold mpPosWeight
    refine congrArg₂ (· * ·) (congrArg Real.exp (congrArg₂ (· + ·)
      (congrArg (β_G * ·) ?_) (congrArg (β_f * ·) ?_))) ?_
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [boxPlaquetteHolonomy_eq_of_eq_on_nonneg hU_nn (Or.inr (Finset.mem_filter.mp hp).2)]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hnp : ¬ isBoxNegPlaq p := by
        unfold isBoxPosPlaq at hpp; unfold isBoxNegPlaq; omega
      rw [hA_nn p hnp, boxPlaquetteHolonomy_eq_of_eq_on_nonneg hU_nn (Or.inr hpp)]
    · refine Finset.prod_congr rfl fun c hc ↦ ?_
      rw [boxD2_eq_of_eq_on_nonneg hA_nn (Or.inr (Finset.mem_filter.mp hc).2)]
  have hfactor_pt : ∀ (U₀ : SliceU) (U_p U_n : PosU) (α₀ : SliceA) (α_p α_n : PosA),
      mpBoltzmann G ι s_G s_f β_G β_f W_c
          (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)) *
        (F (boxReflConfig (boxSplitConfig (U₀, U_p, U_n)))
            (boxReflAlpha (boxSplitAlpha (α₀, α_p, α_n))) *
          F (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n))) =
      W_sl U₀ α₀ * Gpos U₀ α₀ U_p α_p * Gpos U₀ α₀ U_n α_n := by
    intro U₀ U_p U_n α₀ α_p α_n
    rw [mpBoltzmann_factor_siteRP G hι0 hι_add hι_center hsG_conj hsG_inv hsf_conj hsf_inv
      β_G β_f hW_even, hW_sl_eq, boxReflConfig_boxSplitConfig, boxReflAlpha_boxSplitAlpha]
    have h1 := hPos_eq U₀ U_p U_n α₀ α_p α_n
    have h2 := hPos_eq U₀ U_n U_p α₀ α_n α_p
    calc W_sl U₀ α₀ *
            mpPosWeight G ι s_G s_f β_G β_f W_c
              (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)) *
            mpPosWeight G ι s_G s_f β_G β_f W_c
              (boxSplitConfig (U₀, U_n, U_p)) (boxSplitAlpha (α₀, α_n, α_p)) *
            (F (boxSplitConfig (U₀, U_n, U_p)) (boxSplitAlpha (α₀, α_n, α_p)) *
              F (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)))
        = W_sl U₀ α₀ *
            (mpPosWeight G ι s_G s_f β_G β_f W_c
              (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n)) *
              F (boxSplitConfig (U₀, U_p, U_n)) (boxSplitAlpha (α₀, α_p, α_n))) *
            (mpPosWeight G ι s_G s_f β_G β_f W_c
              (boxSplitConfig (U₀, U_n, U_p)) (boxSplitAlpha (α₀, α_n, α_p)) *
              F (boxSplitConfig (U₀, U_n, U_p)) (boxSplitAlpha (α₀, α_n, α_p))) := by ring
      _ = W_sl U₀ α₀ * Gpos U₀ α₀ U_p α_p * Gpos U₀ α₀ U_n α_n := by rw [h1, h2]
  have hW_sl_cont : ∀ α₀, Continuous (fun U₀ : SliceU ↦ W_sl U₀ α₀) := by
    intro α₀
    have hemb : Continuous (fun U₀ : SliceU ↦
        boxSplitConfig (T := T) (Ms := Ms) (G := G) (U₀, fun _ ↦ 1, fun _ ↦ 1)) :=
      (boxSplitConfigHomeomorph G T Ms).continuous.comp
        (continuous_id.prodMk continuous_const)
    unfold W_sl mpSliceWeight
    refine (Real.continuous_exp.comp ?_).mul continuous_const
    refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
    · exact continuous_finsetSum _ fun p _ ↦
        hsG.comp ((continuous_boxPlaquetteHolonomy G p).comp hemb)
    · exact continuous_finsetSum _ fun p _ ↦
        hsf.comp (continuous_const.mul ((continuous_boxPlaquetteHolonomy G p).comp hemb))
  have hGpos_cont : ∀ α₀ α_p, Continuous (fun q : SliceU × PosU ↦ Gpos q.1 α₀ q.2 α_p) := by
    intro α₀ α_p
    have hemb : Continuous (fun q : SliceU × PosU ↦
        boxSplitConfig (T := T) (Ms := Ms) (G := G) (q.1, q.2, fun _ ↦ 1)) :=
      (boxSplitConfigHomeomorph G T Ms).continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    dsimp only [Gpos]
    refine Continuous.mul ?_ ((hF_cont _).comp hemb)
    unfold mpPosWeight
    refine (Real.continuous_exp.comp ?_).mul continuous_const
    refine (continuous_const.mul ?_).add (continuous_const.mul ?_)
    · exact continuous_finsetSum _ fun p _ ↦
        hsG.comp ((continuous_boxPlaquetteHolonomy G p).comp hemb)
    · exact continuous_finsetSum _ fun p _ ↦
        hsf.comp (continuous_const.mul ((continuous_boxPlaquetteHolonomy G p).comp hemb))
  have hrewrite_sum :
      (∑ A : SliceA × (PosA × PosA),
        ∫ P : SliceU × (PosU × PosU),
          mpBoltzmann G ι s_G s_f β_G β_f W_c (boxSplitConfig P) (boxSplitAlpha A) *
            (F (boxReflConfig (boxSplitConfig P)) (boxReflAlpha (boxSplitAlpha A)) *
              F (boxSplitConfig P) (boxSplitAlpha A)) ∂(μ₀.prod (μp.prod μp))) =
      ∑ A : SliceA × (PosA × PosA),
        ∫ P : SliceU × (PosU × PosU),
          W_sl P.1 A.1 * Gpos P.1 A.1 P.2.1 A.2.1 * Gpos P.1 A.1 P.2.2 A.2.2
          ∂(μ₀.prod (μp.prod μp)) := by
    refine Finset.sum_congr rfl fun ⟨α₀, α_p, α_n⟩ _ ↦ ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨U₀, U_p, U_n⟩ ↦ ?_)
    exact hfactor_pt U₀ U_p U_n α₀ α_p α_n
  rw [hrewrite_sum]
  exact mpSiteRP_fubini_nonneg μ₀ μp W_sl Gpos hW_sl_nn hW_sl_cont hGpos_cont

/-- **(b2) Site Reflection Positivity for Pure-Link `G = G_tilde / Z` Observables (`mpQuotExpect_site_reflection_positive`).** -/
theorem mpQuotExpect_site_reflection_positive [Fintype Z] {T : ℕ} {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_inv : ∀ u, s_G u⁻¹ = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (hsf_inv : ∀ u, s_f u⁻¹ = s_f u)
    (β_G β_f : ℝ) {W_c : Z → ℝ}
    (hW_nn : ∀ z, 0 ≤ W_c z) (hW0 : 0 < W_c 0) (hW_even : ∀ z, W_c (-z) = W_c z)
    {F : (BoxLink (symCylDims T Ms) → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V, (∀ e, ¬ isBoxNegLink e → U e = V e) → F U = F V) :
    0 ≤ mpQuotExpect G (symCylDims T Ms) ι s_G s_f β_G β_f W_c
      (fun U ↦ F (boxReflConfig U) * F U) := by
  have hFprod : Continuous (fun U : BoxLink (symCylDims T Ms) → G ↦
      F (boxReflConfig U) * F U) := (hF.comp (continuous_boxReflConfig G T Ms)).mul hF
  have hEq : mpExpect G (symCylDims T Ms) ι s_G s_f β_G β_f W_c
        (fun U _ ↦ F (boxReflConfig U) * F U) =
      mpQuotExpect G (symCylDims T Ms) ι s_G s_f β_G β_f W_c
        (fun U ↦ F (boxReflConfig U) * F U) :=
    mpExpect_eq_mpQuotExpect (L := symCylDims T Ms) G hsG hsf β_G β_f W_c ι hFprod
  rw [← hEq]
  exact mpExpect_site_reflection_positive (T := T) (Ms := Ms) G hι0 hι_add hι_center hsG hsf
    hsG_conj hsG_inv hsf_conj hsf_inv β_G β_f hW_nn hW0 hW_even
    (F := fun U _ ↦ F U) (fun _ ↦ hF) (fun U V _ _ hUV _ ↦ hF_supp U V hUV)

end MackPetkovaSiteRP

/-! ### 3.4 Positive Semidefinite 1-Step Transfer Operator `T ≥ 0` & Explicit Two-Sided Refusals -/

section MackPetkovaTransferMatrix

private lemma grp_slab_inv_swap {G : Type*} [Group G] (vx vy u0 u1 : G) :
    vx⁻¹ * u1 * (vy⁻¹)⁻¹ * u0⁻¹ = vx⁻¹ * (vx * u0 * vy⁻¹ * u1⁻¹)⁻¹ * (vx⁻¹)⁻¹ := by
  group

private lemma grp_slab_gauge_split {G : Type*} [Group G] (w0x w0y w1x w1y u0 u1 : G) :
    w0x * ((w0x⁻¹ * w1x) * u1 * (w0y⁻¹ * w1y)⁻¹ * u0⁻¹) * w0x⁻¹ =
      (w1x * u1 * w1y⁻¹) * (w0x * u0 * w0y⁻¹)⁻¹ := by
  group

private lemma grp_center_conj_inv {G : Type*} [Group G] {a b u : G}
    (h1 : a * b = b * a) (h2 : a * u⁻¹ = u⁻¹ * a) :
    a * (b * u⁻¹ * b⁻¹) = b * (a⁻¹ * u)⁻¹ * b⁻¹ := by
  rw [_root_.mul_inv_rev, inv_inv]
  calc a * (b * u⁻¹ * b⁻¹) = (a * b) * u⁻¹ * b⁻¹ := by group
    _ = (b * a) * u⁻¹ * b⁻¹ := by rw [h1]
    _ = b * (a * u⁻¹) * b⁻¹ := by group
    _ = b * (u⁻¹ * a) * b⁻¹ := by rw [h2]

private lemma finset_sum_swap4 {j₁ j₂ j₃ j₄ j₅ : Type*}
    (s₁ : Finset j₁) (s₂ : Finset j₂) (s₃ : Finset j₃) (s₄ : Finset j₄) (s₅ : Finset j₅)
    (f : j₅ → j₁ → j₂ → j₃ → j₄ → ℝ) :
    (∑ a ∈ s₅, ∑ b ∈ s₁, ∑ c ∈ s₂, ∑ d ∈ s₃, ∑ e ∈ s₄, f a b c d e) =
    ∑ b ∈ s₁, ∑ c ∈ s₂, ∑ d ∈ s₃, ∑ e ∈ s₄, ∑ a ∈ s₅, f a b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm

private lemma finset_sq_double_sum {ιA ιH : Type*} (sA : Finset ιA) (sH : Finset ιH)
    (c : ℝ) (g : ιA → ιH → ℝ) :
    c * (∑ α ∈ sA, ∑ η ∈ sH, g α η) ^ 2 =
    ∑ α₀ ∈ sA, ∑ α₁ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH, c * g α₁ η₁ * g α₀ η₀ := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ α₁ : ιA,
      c * ((∑ η₁ ∈ sH, g α₁ η₁) * ∑ α₀ ∈ sA, ∑ η₀ ∈ sH, g α₀ η₀) =
      ∑ α₀ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH, c * g α₁ η₁ * g α₀ η₀ := by
    intro α₁
    rw [Finset.sum_mul, Finset.mul_sum]
    have h2 : ∀ η₁ : ιH,
        c * (g α₁ η₁ * ∑ α₀ ∈ sA, ∑ η₀ ∈ sH, g α₀ η₀) =
        ∑ α₀ ∈ sA, ∑ η₀ ∈ sH, c * g α₁ η₁ * g α₀ η₀ := by
      intro η₁
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₀ _ ↦ Finset.mul_sum _ _ _
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α₀ _ ↦ Finset.sum_comm
  simp_rw [h1]
  exact Finset.sum_comm

private lemma mp_sum_prod_sq_nonneg
    {ιA ιH ιC ιS ιI : Type*}
    (sA : Finset ιA) (sH : Finset ιH) (sC : Finset ιC) (sS : Finset ιS)
    (sI : ∀ k : ℕ, Finset (Fin k → ιI))
    (N : ℕ) (C_Z : ℝ) (hCZ : 0 ≤ C_Z)
    (w : ιC → ℝ) (hw : ∀ c, 0 ≤ w c)
    (chiVal : ιC → ιS → ιA → ιH → ℝ)
    (I_ku : ∀ k : ℕ, (Fin k → ιI) → ιA → ιH → ℝ) :
    0 ≤ ∑ α₀ ∈ sA, ∑ α₁ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH,
      (C_Z * ∑ χ ∈ sC, ∑ σ ∈ sS, w χ * chiVal χ σ α₁ η₁ * chiVal χ σ α₀ η₀) *
      (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
        ∑ u ∈ sI k, I_ku k u α₁ η₁ * I_ku k u α₀ η₀) := by
  have htotal :
      C_Z * ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
        ∑ u ∈ sI k, ∑ χ ∈ sC, ∑ σ ∈ sS,
          w χ * (∑ α ∈ sA, ∑ η ∈ sH, chiVal χ σ α η * I_ku k u α η) ^ 2 =
      ∑ α₀ ∈ sA, ∑ α₁ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH,
        (C_Z * ∑ χ ∈ sC, ∑ σ ∈ sS, w χ * chiVal χ σ α₁ η₁ * chiVal χ σ α₀ η₀) *
        (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
          ∑ u ∈ sI k, I_ku k u α₁ η₁ * I_ku k u α₀ η₀) := by
    calc C_Z * ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
            ∑ u ∈ sI k, ∑ χ ∈ sC, ∑ σ ∈ sS,
              w χ * (∑ α ∈ sA, ∑ η ∈ sH, chiVal χ σ α η * I_ku k u α η) ^ 2
        = ∑ k ∈ Finset.range N, ∑ u ∈ sI k, ∑ χ ∈ sC, ∑ σ ∈ sS,
            ∑ α₀ ∈ sA, ∑ α₁ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH,
              C_Z * ((k.factorial : ℝ)⁻¹) * w χ *
                (chiVal χ σ α₁ η₁ * I_ku k u α₁ η₁) *
                (chiVal χ σ α₀ η₀ * I_ku k u α₀ η₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← mul_assoc, finset_sq_double_sum]
      _ = ∑ α₀ ∈ sA, ∑ α₁ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH,
            ∑ k ∈ Finset.range N, ∑ u ∈ sI k, ∑ χ ∈ sC, ∑ σ ∈ sS,
              C_Z * ((k.factorial : ℝ)⁻¹) * w χ *
                (chiVal χ σ α₁ η₁ * I_ku k u α₁ η₁) *
                (chiVal χ σ α₀ η₀ * I_ku k u α₀ η₀) := by
          have h1 := fun k u χ ↦ finset_sum_swap4 sA sA sH sH sS
            (fun (σ : ιS) (α₀ α₁ : ιA) (η₀ η₁ : ιH) ↦ C_Z * ((k.factorial : ℝ)⁻¹) * w χ *
              (chiVal χ σ α₁ η₁ * I_ku k u α₁ η₁) * (chiVal χ σ α₀ η₀ * I_ku k u α₀ η₀))
          simp_rw [h1]
          have h2 := fun k u ↦ finset_sum_swap4 sA sA sH sH sC
            (fun (χ : ιC) (α₀ α₁ : ιA) (η₀ η₁ : ιH) ↦ ∑ σ ∈ sS, C_Z * ((k.factorial : ℝ)⁻¹) * w χ *
              (chiVal χ σ α₁ η₁ * I_ku k u α₁ η₁) * (chiVal χ σ α₀ η₀ * I_ku k u α₀ η₀))
          simp_rw [h2]
          have h3 := fun k ↦ finset_sum_swap4 sA sA sH sH (sI k)
            (fun (u : Fin k → ιI) (α₀ α₁ : ιA) (η₀ η₁ : ιH) ↦ ∑ χ ∈ sC, ∑ σ ∈ sS,
              C_Z * ((k.factorial : ℝ)⁻¹) * w χ *
              (chiVal χ σ α₁ η₁ * I_ku k u α₁ η₁) * (chiVal χ σ α₀ η₀ * I_ku k u α₀ η₀))
          simp_rw [h3]
          exact finset_sum_swap4 sA sA sH sH (Finset.range N)
            (fun (k : ℕ) (α₀ α₁ : ιA) (η₀ η₁ : ιH) ↦ ∑ u ∈ sI k, ∑ χ ∈ sC, ∑ σ ∈ sS,
              C_Z * ((k.factorial : ℝ)⁻¹) * w χ *
              (chiVal χ σ α₁ η₁ * I_ku k u α₁ η₁) * (chiVal χ σ α₀ η₀ * I_ku k u α₀ η₀))
      _ = ∑ α₀ ∈ sA, ∑ α₁ ∈ sA, ∑ η₀ ∈ sH, ∑ η₁ ∈ sH,
            (C_Z * ∑ χ ∈ sC, ∑ σ ∈ sS, w χ * chiVal χ σ α₁ η₁ * chiVal χ σ α₀ η₀) *
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
              ∑ u ∈ sI k, I_ku k u α₁ η₁ * I_ku k u α₀ η₀) := by
          refine Finset.sum_congr rfl fun α₀ _ ↦ Finset.sum_congr rfl fun α₁ _ ↦
            Finset.sum_congr rfl fun η₀ _ ↦ Finset.sum_congr rfl fun η₁ _ ↦ ?_
          symm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum (s := sI k) (a := (k.factorial : ℝ)⁻¹), Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum (s := sC) (a := C_Z), Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [Finset.mul_sum (s := sS) (a := C_Z), Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [← htotal]
  refine mul_nonneg hCZ (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_)
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun χ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw χ) (sq_nonneg _)

private lemma tendsto_const_mul_expSeries (c y : ℝ) :
    Tendsto (fun N : ℕ ↦ c * ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * y ^ k)
      atTop (𝓝 (c * Real.exp y)) := by
  refine tendsto_const_nhds.mul ?_
  have hhas : HasSum (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) * y ^ k) =
      fun N ↦ ∑ k ∈ Finset.range N, y ^ k / (k.factorial : ℝ) := by
    funext N; refine Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_inv_mul, mul_comm]
  rw [heq]
  exact hhas.tendsto_sum_nat

private lemma mpTransfer_tendsto_taylor
    {ΩU ΩW : Type*}
    [TopologicalSpace ΩU] [CompactSpace ΩU] [MeasurableSpace ΩU] [BorelSpace ΩU]
    [SecondCountableTopology ΩU]
    [TopologicalSpace ΩW] [CompactSpace ΩW] [MeasurableSpace ΩW] [BorelSpace ΩW]
    [SecondCountableTopology ΩW]
    {ιA ιH ιI : Type*} [Fintype ιA] [Fintype ιH] [Fintype ιI]
    (μU : Measure ΩU) [IsProbabilityMeasure μU]
    (μW : Measure ΩW) [IsProbabilityMeasure μW]
    (c : ℝ) (Wprod : ιA → ιH → ιA → ιH → ℝ)
    (Φ : ΩU → ιA → ℝ) (hΦ : ∀ α, Continuous (fun U ↦ Φ U α))
    (sqW : ΩU → ιA → ℝ) (hsqW : ∀ α, Continuous (fun U ↦ sqW U α))
    (feat : ιI → ΩU → ΩW → ιH → ℝ)
    (hfeat : ∀ a η, Continuous (fun UW : ΩU × ΩW ↦ feat a UW.1 UW.2 η))
    (K : ΩU → ιA → ΩU → ιA → ℝ)
    (hK_sep : ∀ U₀ U₁ α₀ α₁,
      K U₀ α₀ U₁ α₁ = c * sqW U₀ α₀ * sqW U₁ α₁ *
        ∑ η₀ : ιH, ∑ η₁ : ιH,
          (∫ W₀ : ΩW, ∫ W₁ : ΩW,
            Real.exp (∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀) ∂μW ∂μW) *
          Wprod α₁ η₁ α₀ η₀)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ U₀ U₁ W₀ W₁ η₀ η₁, |∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀| ≤ B) :
    Tendsto
      (fun N : ℕ ↦ c * ∑ α₀ : ιA, ∑ α₁ : ιA, ∑ η₀ : ιH, ∑ η₁ : ιH,
        Wprod α₁ η₁ α₀ η₀ *
        ∫ P : (ΩU × ΩW) × (ΩU × ΩW),
          (sqW P.1.1 α₀ * Φ P.1.1 α₀) * (sqW P.2.1 α₁ * Φ P.2.1 α₁) *
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
              (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k)
          ∂((μU.prod μW).prod (μU.prod μW)))
      atTop
      (𝓝 (∑ α₀ : ιA, ∫ U₀ : ΩU, Φ U₀ α₀ *
        (∑ α₁ : ιA, ∫ U₁ : ΩU, K U₀ α₀ U₁ α₁ * Φ U₁ α₁ ∂μU) ∂μU)) := by
  let Ψ : ΩU → ιA → ℝ := fun U α ↦ sqW U α * Φ U α
  have hΨ_cont : ∀ α, Continuous (fun U ↦ Ψ U α) := fun α ↦ (hsqW α).mul (hΦ α)
  have hcont4 : ∀ α₀ α₁ η₀ η₁,
      Continuous (fun P : (ΩU × ΩW) × (ΩU × ΩW) ↦
        Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
          Real.exp (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀)) := by
    intro α₀ α₁ η₀ η₁
    refine (((hΨ_cont α₀).comp (continuous_fst.comp continuous_fst)).mul
      ((hΨ_cont α₁).comp (continuous_fst.comp continuous_snd))).mul
      (Real.continuous_exp.comp (continuous_finsetSum _ fun a _ ↦
        ((hfeat a η₁).comp continuous_snd).mul ((hfeat a η₀).comp continuous_fst)))
  have hcont_inner : ∀ η₀ η₁ : ιH,
      Continuous (fun U : ΩU × ΩU ↦
        ∫ W₀ : ΩW, ∫ W₁ : ΩW,
          Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) := by
    intro η₀ η₁
    have hjoint : Continuous (fun q : (ΩU × ΩU) × (ΩW × ΩW) ↦
        Real.exp (∑ a : ιI, feat a q.1.2 q.2.2 η₁ * feat a q.1.1 q.2.1 η₀)) := by
      refine Real.continuous_exp.comp (continuous_finsetSum _ fun a _ ↦ ?_)
      exact ((hfeat a η₁).comp ((continuous_snd.comp continuous_fst).prodMk
          (continuous_snd.comp continuous_snd))).mul
        ((hfeat a η₀).comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd)))
    have heq_p : (fun U : ΩU × ΩU ↦
        ∫ W₀ : ΩW, ∫ W₁ : ΩW,
          Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) =
        fun U ↦ ∫ W : ΩW × ΩW,
          Real.exp (∑ a : ιI, feat a U.2 W.2 η₁ * feat a U.1 W.1 η₀) ∂(μW.prod μW) := by
      funext U
      exact (integral_prod _ ((hjoint.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    rw [heq_p]
    exact continuous_of_dominated (bound := fun _ ↦ Real.exp B)
      (fun U ↦ (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U ↦ Filter.Eventually.of_forall fun W ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((abs_le.mp (hB U.1 U.2 W.1 W.2 η₀ η₁)).2))
      (integrable_const (Real.exp B))
      (Filter.Eventually.of_forall fun W ↦ hjoint.comp (continuous_id.prodMk continuous_const))
  have hK_cont : ∀ α₀ α₁, Continuous (fun U : ΩU × ΩU ↦ Φ U.1 α₀ * (K U.1 α₀ U.2 α₁ * Φ U.2 α₁)) := by
    intro α₀ α₁
    have hfn : (fun U : ΩU × ΩU ↦ Φ U.1 α₀ * (K U.1 α₀ U.2 α₁ * Φ U.2 α₁)) =
        fun U ↦ c * Ψ U.1 α₀ * Ψ U.2 α₁ *
          ∑ η₀ : ιH, ∑ η₁ : ιH,
            (∫ W₀ : ΩW, ∫ W₁ : ΩW,
              Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) *
            Wprod α₁ η₁ α₀ η₀ := by
      funext U; rw [hK_sep U.1 U.2 α₀ α₁]; dsimp only [Ψ]; ring
    rw [hfn]
    exact ((continuous_const.mul ((hΨ_cont α₀).comp continuous_fst)).mul
      ((hΨ_cont α₁).comp continuous_snd)).mul
      (continuous_finsetSum _ fun η₀ _ ↦ continuous_finsetSum _ fun η₁ _ ↦
        (hcont_inner η₀ η₁).mul continuous_const)
  have hform_eq :
      (∑ α₀ : ιA, ∫ U₀ : ΩU, Φ U₀ α₀ *
        (∑ α₁ : ιA, ∫ U₁ : ΩU, K U₀ α₀ U₁ α₁ * Φ U₁ α₁ ∂μU) ∂μU) =
      c * ∑ α₀ : ιA, ∑ α₁ : ιA, ∑ η₀ : ιH, ∑ η₁ : ιH,
        Wprod α₁ η₁ α₀ η₀ *
        ∫ P : (ΩU × ΩW) × (ΩU × ΩW),
          Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
            Real.exp (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀)
          ∂((μU.prod μW).prod (μU.prod μW)) := by
    have hterm_eq : ∀ α₀ : ιA,
        (∫ U₀ : ΩU, Φ U₀ α₀ * (∑ α₁ : ιA, ∫ U₁ : ΩU, K U₀ α₀ U₁ α₁ * Φ U₁ α₁ ∂μU) ∂μU) =
        ∑ α₁ : ιA, ∑ η₀ : ιH, ∑ η₁ : ιH,
          c * Wprod α₁ η₁ α₀ η₀ *
          ∫ P : (ΩU × ΩW) × (ΩU × ΩW),
            Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
              Real.exp (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀)
            ∂((μU.prod μW).prod (μU.prod μW)) := by
      intro α₀
      have hdist : ∀ U₀ : ΩU,
          Φ U₀ α₀ * (∑ α₁ : ιA, ∫ U₁ : ΩU, K U₀ α₀ U₁ α₁ * Φ U₁ α₁ ∂μU) =
          ∑ α₁ : ιA, ∫ U₁ : ΩU, Φ U₀ α₀ * (K U₀ α₀ U₁ α₁ * Φ U₁ α₁) ∂μU := by
        intro U₀; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α₁ _ ↦ (integral_const_mul _ _).symm
      simp_rw [hdist]
      rw [integral_finsetSum Finset.univ fun α₁ _ ↦
        ((hK_cont α₀ α₁).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integral_prod_left]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [← integral_prod _ ((hK_cont α₀ α₁).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      have hexpand_U :
          (fun U : ΩU × ΩU ↦ Φ U.1 α₀ * (K U.1 α₀ U.2 α₁ * Φ U.2 α₁)) =
          fun U ↦ ∑ η₀ : ιH, ∑ η₁ : ιH,
            c * Wprod α₁ η₁ α₀ η₀ *
            ∫ W₀ : ΩW, ∫ W₁ : ΩW,
              Ψ U.1 α₀ * Ψ U.2 α₁ *
                Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW := by
        funext U
        rw [hK_sep U.1 U.2 α₀ α₁]
        have hlhs :
            Φ U.1 α₀ * (c * sqW U.1 α₀ * sqW U.2 α₁ *
              (∑ η₀ : ιH, ∑ η₁ : ιH,
                (∫ W₀ : ΩW, ∫ W₁ : ΩW,
                  Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) *
                Wprod α₁ η₁ α₀ η₀) * Φ U.2 α₁) =
            ∑ η₀ : ιH, ∑ η₁ : ιH,
              c * Wprod α₁ η₁ α₀ η₀ *
              ((Ψ U.1 α₀ * Ψ U.2 α₁) *
                ∫ W₀ : ΩW, ∫ W₁ : ΩW,
                  Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) := by
          dsimp only [Ψ]
          rw [Finset.mul_sum (s := Finset.univ) (a := c * sqW U.1 α₀ * sqW U.2 α₁),
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
          rw [Finset.mul_sum (s := Finset.univ) (a := c * sqW U.1 α₀ * sqW U.2 α₁),
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η₁ _ ↦ by ring
        rw [hlhs]
        refine Finset.sum_congr rfl fun η₀ _ ↦ Finset.sum_congr rfl fun η₁ _ ↦ ?_
        apply congrArg (HMul.hMul _)
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun W₀ ↦ ?_)
        dsimp only
        rw [← integral_const_mul]
      have hint_term : ∀ η₀ η₁ : ιH,
          Integrable (fun U : ΩU × ΩU ↦
            c * Wprod α₁ η₁ α₀ η₀ *
            ∫ W₀ : ΩW, ∫ W₁ : ΩW,
              Ψ U.1 α₀ * Ψ U.2 α₁ *
                Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) (μU.prod μU) := by
        intro η₀ η₁
        have hct : Continuous (fun U : ΩU × ΩU ↦
            c * Wprod α₁ η₁ α₀ η₀ *
            ((Ψ U.1 α₀ * Ψ U.2 α₁) *
              ∫ W₀ : ΩW, ∫ W₁ : ΩW,
                Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW)) :=
          continuous_const.mul ((((hΨ_cont α₀).comp continuous_fst).mul
            ((hΨ_cont α₁).comp continuous_snd)).mul (hcont_inner η₀ η₁))
        have heq_t : (fun U : ΩU × ΩU ↦
            c * Wprod α₁ η₁ α₀ η₀ *
            ∫ W₀ : ΩW, ∫ W₁ : ΩW,
              Ψ U.1 α₀ * Ψ U.2 α₁ *
                Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) =
            fun U ↦ c * Wprod α₁ η₁ α₀ η₀ *
              ((Ψ U.1 α₀ * Ψ U.2 α₁) *
                ∫ W₀ : ΩW, ∫ W₁ : ΩW,
                  Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW) := by
          funext U; apply congrArg (HMul.hMul _)
          simp_rw [integral_const_mul]
        rw [heq_t]
        exact hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hexpand_U, integral_finsetSum Finset.univ fun η₀ _ ↦
        integrable_finsetSum _ fun η₁ _ ↦ hint_term η₀ η₁]
      refine Finset.sum_congr rfl fun η₀ _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun η₁ _ ↦ hint_term η₀ η₁]
      refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
      rw [integral_const_mul]
      apply congrArg (HMul.hMul _)
      -- Fubini permute (U₀, U₁, W₀, W₁) ↔ ((U₀, W₀), (U₁, W₁)) via integral_prod & integral_prod_symm
      let F : ΩU → ΩW → ΩU → ΩW → ℝ := fun U₀ W₀ U₁ W₁ ↦
        Ψ U₀ α₀ * Ψ U₁ α₁ * Real.exp (∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀)
      have hF4 : Continuous (fun P : (ΩU × ΩW) × (ΩU × ΩW) ↦ F P.1.1 P.1.2 P.2.1 P.2.2) :=
        hcont4 α₀ α₁ η₀ η₁
      have hF_U1W0 : ∀ U₀ : ΩU, Continuous (fun q : ΩU × ΩW ↦ ∫ W₁ : ΩW, F U₀ q.2 q.1 W₁ ∂μW) := by
        intro U₀
        have hq : Continuous (fun r : (ΩU × ΩW) × ΩW ↦ F U₀ r.1.2 r.1.1 r.2) :=
          hF4.comp ((continuous_const.prodMk (continuous_snd.comp continuous_fst)).prodMk
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
        exact continuous_of_dominated (bound := fun _ ↦ C)
          (fun q ↦ (hq.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun q ↦ Filter.Eventually.of_forall fun W₁ ↦ hC (q, W₁) (Set.mem_univ _))
          (integrable_const C)
          (Filter.Eventually.of_forall fun W₁ ↦ hq.comp (continuous_id.prodMk continuous_const))
      have hF_UU : Continuous (fun U : ΩU × ΩU ↦ ∫ W₀ : ΩW, ∫ W₁ : ΩW, F U.1 W₀ U.2 W₁ ∂μW ∂μW) := by
        have heq_u : (fun U : ΩU × ΩU ↦ ∫ W₀ : ΩW, ∫ W₁ : ΩW, F U.1 W₀ U.2 W₁ ∂μW ∂μW) =
            fun U ↦ (Ψ U.1 α₀ * Ψ U.2 α₁) *
              ∫ W₀ : ΩW, ∫ W₁ : ΩW,
                Real.exp (∑ a : ιI, feat a U.2 W₁ η₁ * feat a U.1 W₀ η₀) ∂μW ∂μW := by
          funext U; simp_rw [F, integral_const_mul]
        rw [heq_u]
        exact (((hΨ_cont α₀).comp continuous_fst).mul ((hΨ_cont α₁).comp continuous_snd)).mul
          (hcont_inner η₀ η₁)
      calc (∫ U : ΩU × ΩU, ∫ W₀ : ΩW, ∫ W₁ : ΩW, F U.1 W₀ U.2 W₁ ∂μW ∂μW ∂(μU.prod μU))
          = ∫ U₀ : ΩU, ∫ U₁ : ΩU, ∫ W₀ : ΩW, ∫ W₁ : ΩW, F U₀ W₀ U₁ W₁ ∂μW ∂μW ∂μU ∂μU :=
            integral_prod _ (hF_UU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        _ = ∫ U₀ : ΩU, ∫ W₀ : ΩW, ∫ U₁ : ΩU, ∫ W₁ : ΩW, F U₀ W₀ U₁ W₁ ∂μW ∂μU ∂μW ∂μU := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U₀ ↦ ?_)
            dsimp only
            have hint_uw : Integrable (fun q : ΩU × ΩW ↦ ∫ W₁ : ΩW, F U₀ q.2 q.1 W₁ ∂μW)
                (μU.prod μW) :=
              (hF_U1W0 U₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
            rw [← integral_prod _ hint_uw, integral_prod_symm _ hint_uw]
        _ = ∫ U₀ : ΩU, ∫ W₀ : ΩW,
              (∫ q₁ : ΩU × ΩW, F U₀ W₀ q₁.1 q₁.2 ∂(μU.prod μW)) ∂μW ∂μU := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun U₀ ↦
              integral_congr_ae (Filter.Eventually.of_forall fun W₀ ↦ ?_))
            have hc1 : Continuous (fun q₁ : ΩU × ΩW ↦ F U₀ W₀ q₁.1 q₁.2) :=
              hF4.comp ((continuous_const (y := (U₀, W₀))).prodMk continuous_id)
            exact (integral_prod _ (hc1.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))).symm
        _ = ∫ q₀ : ΩU × ΩW, (∫ q₁ : ΩU × ΩW, F q₀.1 q₀.2 q₁.1 q₁.2 ∂(μU.prod μW)) ∂(μU.prod μW) := by
            have hc0 : Continuous (fun q₀ : ΩU × ΩW ↦
                ∫ q₁ : ΩU × ΩW, F q₀.1 q₀.2 q₁.1 q₁.2 ∂(μU.prod μW)) := by
              obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF4.continuousOn
              exact continuous_of_dominated (bound := fun _ ↦ C)
                (fun q₀ ↦ (hF4.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
                (fun q₀ ↦ Filter.Eventually.of_forall fun q₁ ↦ hC (q₀, q₁) (Set.mem_univ _))
                (integrable_const C)
                (Filter.Eventually.of_forall fun q₁ ↦ hF4.comp (continuous_id.prodMk continuous_const))
            exact (integral_prod _ (hc0.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))).symm
        _ = ∫ P : (ΩU × ΩW) × (ΩU × ΩW), F P.1.1 P.1.2 P.2.1 P.2.2 ∂((μU.prod μW).prod (μU.prod μW)) :=
            (integral_prod _ (hF4.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))).symm
    simp_rw [hterm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₀ _ ↦ Finset.sum_congr rfl fun α₁ _ ↦
      Finset.sum_congr rfl fun η₀ _ ↦ Finset.sum_congr rfl fun η₁ _ ↦ by ring
  rw [hform_eq]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun α₀ _ ↦
    tendsto_finsetSum _ fun α₁ _ ↦ tendsto_finsetSum _ fun η₀ _ ↦
    tendsto_finsetSum _ fun η₁ _ ↦ tendsto_const_nhds.mul ?_)
  obtain ⟨MΨ₀, hMΨ₀⟩ := isCompact_univ.exists_bound_of_continuousOn (hΨ_cont α₀).continuousOn
  obtain ⟨MΨ₁, hMΨ₁⟩ := isCompact_univ.exists_bound_of_continuousOn (hΨ_cont α₁).continuousOn
  have hM0_nn : 0 ≤ max MΨ₀ 0 := le_max_right _ _
  have hM1_nn : 0 ≤ max MΨ₁ 0 := le_max_right _ _
  refine tendsto_integral_of_dominated_convergence
    (fun _ ↦ max MΨ₀ 0 * max MΨ₁ 0 * Real.exp B) ?_ (integrable_const _) ?_ ?_
  · intro N
    have hcontN : Continuous (fun P : (ΩU × ΩW) × (ΩU × ΩW) ↦
        Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
          ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
            (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k) :=
      (((hΨ_cont α₀).comp (continuous_fst.comp continuous_fst)).mul
        ((hΨ_cont α₁).comp (continuous_fst.comp continuous_snd))).mul
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
          ((continuous_finsetSum _ fun a _ ↦
            ((hfeat a η₁).comp continuous_snd).mul ((hfeat a η₀).comp continuous_fst)).pow k))
    exact hcontN.aestronglyMeasurable
  · intro N
    refine Filter.Eventually.of_forall fun P ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h0 : |Ψ P.1.1 α₀| ≤ max MΨ₀ 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hMΨ₀ P.1.1 (Set.mem_univ _)) (le_max_left _ _)
    have h1 : |Ψ P.2.1 α₁| ≤ max MΨ₁ 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hMΨ₁ P.2.1 (Set.mem_univ _)) (le_max_left _ _)
    have hexp_bd :
        |∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
          (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k| ≤ Real.exp B := by
      have hhasB : HasSum (fun k : ℕ ↦ B ^ k / (k.factorial : ℝ)) (Real.exp B) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp B
      calc |∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
              (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k|
          ≤ ∑ k ∈ Finset.range N, |((k.factorial : ℝ)⁻¹) *
              (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, B ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_pow,
              div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hB P.1.1 P.2.1 P.1.2 P.2.2 η₀ η₁) k)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ Real.exp B :=
            ge_of_tendsto hhasB.tendsto_sum_nat (Filter.eventually_atTop.mpr
              ⟨N, fun M hNM ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono hNM) fun _ _ _ ↦ by positivity⟩)
    exact mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) hM0_nn) hexp_bd
      (abs_nonneg _) (mul_nonneg hM0_nn hM1_nn)
  · exact Filter.Eventually.of_forall fun P ↦
      tendsto_const_mul_expSeries (Ψ P.1.1 α₀ * Ψ P.2.1 α₁)
        (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀)

private lemma mpTransfer_taylor_nonneg
    {ΩU ΩW : Type*}
    [TopologicalSpace ΩU] [CompactSpace ΩU] [MeasurableSpace ΩU] [BorelSpace ΩU]
    [SecondCountableTopology ΩU]
    [TopologicalSpace ΩW] [CompactSpace ΩW] [MeasurableSpace ΩW] [BorelSpace ΩW]
    [SecondCountableTopology ΩW]
    {ιA ιH ιI ιC ιS : Type*} [Fintype ιA] [Fintype ιH] [Fintype ιI] [Fintype ιC] [Fintype ιS]
    (μU : Measure ΩU) [IsProbabilityMeasure μU]
    (μW : Measure ΩW) [IsProbabilityMeasure μW]
    (c : ℝ) (hc : 0 ≤ c) (C_Z : ℝ) (hCZ : 0 ≤ C_Z)
    (w : ιC → ℝ) (hw : ∀ χ, 0 ≤ w χ)
    (chiVal : ιC → ιS → ιA → ιH → ℝ)
    (Wprod : ιA → ιH → ιA → ιH → ℝ)
    (hW_gram : ∀ α₀ α₁ η₀ η₁, Wprod α₁ η₁ α₀ η₀ =
      C_Z * ∑ χ : ιC, ∑ σ : ιS, w χ * chiVal χ σ α₁ η₁ * chiVal χ σ α₀ η₀)
    (Ψ : ΩU → ιA → ℝ) (hΨ : ∀ α, Continuous (fun U ↦ Ψ U α))
    (feat : ιI → ΩU → ΩW → ιH → ℝ)
    (hfeat : ∀ a η, Continuous (fun UW : ΩU × ΩW ↦ feat a UW.1 UW.2 η))
    (N : ℕ) :
    0 ≤ c * ∑ α₀ : ιA, ∑ α₁ : ιA, ∑ η₀ : ιH, ∑ η₁ : ιH,
      Wprod α₁ η₁ α₀ η₀ *
      ∫ P : (ΩU × ΩW) × (ΩU × ΩW),
        Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
            (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k)
        ∂((μU.prod μW).prod (μU.prod μW)) := by
  refine mul_nonneg hc ?_
  have hexpN_gram : ∀ (U₀ U₁ : ΩU) (W₀ W₁ : ΩW) (η₀ η₁ : ιH),
      (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
        (∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀) ^ k) =
      ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
        ∑ u : Fin k → ιI,
          (∏ j : Fin k, feat (u j) U₁ W₁ η₁) * (∏ j : Fin k, feat (u j) U₀ W₀ η₀) := by
    intro U₀ U₁ W₀ W₁ η₀ η₁
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    apply congrArg (HMul.hMul _)
    calc (∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀) ^ k
        = ∏ _j : Fin k, ∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀ := by simp
      _ = ∑ u : Fin k → ιI, ∏ j : Fin k, (feat (u j) U₁ W₁ η₁ * feat (u j) U₀ W₀ η₀) :=
          Fintype.prod_sum _
      _ = ∑ u : Fin k → ιI,
            (∏ j : Fin k, feat (u j) U₁ W₁ η₁) * (∏ j : Fin k, feat (u j) U₀ W₀ η₀) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.prod_mul_distrib
  let I_ku : ∀ (k : ℕ) (u : Fin k → ιI) (α : ιA) (η : ιH), ℝ :=
    fun k u α η ↦ ∫ UW : ΩU × ΩW, Ψ UW.1 α * (∏ j : Fin k, feat (u j) UW.1 UW.2 η) ∂(μU.prod μW)
  have hint_split : ∀ (α₀ α₁ : ιA) (η₀ η₁ : ιH),
      (∫ P : (ΩU × ΩW) × (ΩU × ΩW),
          Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
              (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k)
          ∂((μU.prod μW).prod (μU.prod μW))) =
      ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
        ∑ u : Fin k → ιI, I_ku k u α₁ η₁ * I_ku k u α₀ η₀ := by
    intro α₀ α₁ η₀ η₁
    have hterm_cont : ∀ (k : ℕ) (u : Fin k → ιI),
        Continuous (fun P : (ΩU × ΩW) × (ΩU × ΩW) ↦
          (Ψ P.1.1 α₀ * (∏ j : Fin k, feat (u j) P.1.1 P.1.2 η₀)) *
          (Ψ P.2.1 α₁ * (∏ j : Fin k, feat (u j) P.2.1 P.2.2 η₁))) := by
      intro k u
      have hc0 : Continuous (fun UW : ΩU × ΩW ↦
          Ψ UW.1 α₀ * (∏ j : Fin k, feat (u j) UW.1 UW.2 η₀)) :=
        ((hΨ α₀).comp continuous_fst).mul (continuous_finsetProd _ fun j _ ↦ hfeat (u j) η₀)
      have hc1 : Continuous (fun UW : ΩU × ΩW ↦
          Ψ UW.1 α₁ * (∏ j : Fin k, feat (u j) UW.1 UW.2 η₁)) :=
        ((hΨ α₁).comp continuous_fst).mul (continuous_finsetProd _ fun j _ ↦ hfeat (u j) η₁)
      exact (hc0.comp continuous_fst).mul (hc1.comp continuous_snd)
    have hrewrite :
        (fun P : (ΩU × ΩW) × (ΩU × ΩW) ↦
          Ψ P.1.1 α₀ * Ψ P.2.1 α₁ *
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
              (∑ a : ιI, feat a P.2.1 P.2.2 η₁ * feat a P.1.1 P.1.2 η₀) ^ k)) =
        fun P ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) *
          ∑ u : Fin k → ιI,
            (Ψ P.1.1 α₀ * (∏ j : Fin k, feat (u j) P.1.1 P.1.2 η₀)) *
            (Ψ P.2.1 α₁ * (∏ j : Fin k, feat (u j) P.2.1 P.2.2 η₁)) := by
      funext P
      rw [hexpN_gram, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, mul_comm (Ψ P.1.1 α₀ * Ψ P.2.1 α₁), mul_assoc, Finset.mul_sum]
      apply congrArg (HMul.hMul _)
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hrewrite, integral_finsetSum (Finset.range N)
      (f := fun k (P : (ΩU × ΩW) × (ΩU × ΩW)) ↦
        ((k.factorial : ℝ)⁻¹) * ∑ u : Fin k → ιI,
          (Ψ P.1.1 α₀ * (∏ j : Fin k, feat (u j) P.1.1 P.1.2 η₀)) *
          (Ψ P.2.1 α₁ * (∏ j : Fin k, feat (u j) P.2.1 P.2.2 η₁)))
      fun k _ ↦
        (continuous_const.mul (continuous_finsetSum _ fun u _ ↦ hterm_cont k u)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ
      (f := fun (u : Fin k → ιI) (P : (ΩU × ΩW) × (ΩU × ΩW)) ↦
        (Ψ P.1.1 α₀ * (∏ j : Fin k, feat (u j) P.1.1 P.1.2 η₀)) *
        (Ψ P.2.1 α₁ * (∏ j : Fin k, feat (u j) P.2.1 P.2.2 η₁)))
      fun u _ ↦ (hterm_cont k u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_prod_mul
      (f := fun UW : ΩU × ΩW ↦ Ψ UW.1 α₀ * ∏ j : Fin k, feat (u j) UW.1 UW.2 η₀)
      (g := fun UW : ΩU × ΩW ↦ Ψ UW.1 α₁ * ∏ j : Fin k, feat (u j) UW.1 UW.2 η₁),
      mul_comm]
  simp_rw [hint_split, hW_gram]
  exact mp_sum_prod_sq_nonneg Finset.univ Finset.univ Finset.univ Finset.univ (fun _ ↦ Finset.univ)
    N C_Z hCZ w hw chiVal I_ku

private lemma mpTransfer_gram_posSemidef
    {ΩU ΩW : Type*}
    [TopologicalSpace ΩU] [CompactSpace ΩU] [MeasurableSpace ΩU] [BorelSpace ΩU]
    [SecondCountableTopology ΩU]
    [TopologicalSpace ΩW] [CompactSpace ΩW] [MeasurableSpace ΩW] [BorelSpace ΩW]
    [SecondCountableTopology ΩW]
    {ιA ιH ιI ιC ιS : Type*} [Fintype ιA] [Fintype ιH] [Fintype ιI] [Fintype ιC] [Fintype ιS]
    (μU : Measure ΩU) [IsProbabilityMeasure μU]
    (μW : Measure ΩW) [IsProbabilityMeasure μW]
    (c : ℝ) (hc : 0 ≤ c) (C_Z : ℝ) (hCZ : 0 ≤ C_Z)
    (w : ιC → ℝ) (hw : ∀ χ, 0 ≤ w χ)
    (chiVal : ιC → ιS → ιA → ιH → ℝ)
    (Wprod : ιA → ιH → ιA → ιH → ℝ)
    (hW_gram : ∀ α₀ α₁ η₀ η₁, Wprod α₁ η₁ α₀ η₀ =
      C_Z * ∑ χ : ιC, ∑ σ : ιS, w χ * chiVal χ σ α₁ η₁ * chiVal χ σ α₀ η₀)
    (Φ : ΩU → ιA → ℝ) (hΦ : ∀ α, Continuous (fun U ↦ Φ U α))
    (sqW : ΩU → ιA → ℝ) (hsqW : ∀ α, Continuous (fun U ↦ sqW U α))
    (feat : ιI → ΩU → ΩW → ιH → ℝ)
    (hfeat : ∀ a η, Continuous (fun UW : ΩU × ΩW ↦ feat a UW.1 UW.2 η))
    (K : ΩU → ιA → ΩU → ιA → ℝ)
    (hK_sep : ∀ U₀ U₁ α₀ α₁,
      K U₀ α₀ U₁ α₁ = c * sqW U₀ α₀ * sqW U₁ α₁ *
        ∑ η₀ : ιH, ∑ η₁ : ιH,
          (∫ W₀ : ΩW, ∫ W₁ : ΩW,
            Real.exp (∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀) ∂μW ∂μW) *
          Wprod α₁ η₁ α₀ η₀) :
    0 ≤ ∑ α₀ : ιA, ∫ U₀ : ΩU, Φ U₀ α₀ *
      (∑ α₁ : ιA, ∫ U₁ : ΩU, K U₀ α₀ U₁ α₁ * Φ U₁ α₁ ∂μU) ∂μU := by
  have hB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ (U₀ U₁ : ΩU) (W₀ W₁ : ΩW) (η₀ η₁ : ιH),
      |∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀| ≤ B := by
    have hbd : ∀ (a : ιI) (η : ιH), ∃ C : ℝ, ∀ (U : ΩU) (W : ΩW), |feat a U W η| ≤ C := by
      intro a η
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hfeat a η).continuousOn
      exact ⟨C, fun U W ↦ by simpa [Real.norm_eq_abs] using hC (U, W) (Set.mem_univ _)⟩
    choose C hC using hbd
    let M : ℝ := ∑ a : ιI, (∑ η : ιH, |C a η|) ^ 2
    refine ⟨M, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun U₀ U₁ W₀ W₁ η₀ η₁ ↦ ?_⟩
    calc |∑ a : ιI, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀|
        ≤ ∑ a : ιI, |feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ M := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul]
          have h1 : |feat a U₁ W₁ η₁| ≤ ∑ η : ιH, |C a η| :=
            le_trans (hC a η₁ U₁ W₁) (le_trans (le_abs_self _)
              (Finset.single_le_sum (f := fun η ↦ |C a η|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ η₁)))
          have h2 : |feat a U₀ W₀ η₀| ≤ ∑ η : ιH, |C a η| :=
            le_trans (hC a η₀ U₀ W₀) (le_trans (le_abs_self _)
              (Finset.single_le_sum (f := fun η ↦ |C a η|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_univ η₀)))
          rw [sq]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  obtain ⟨B, hB0, hB⟩ := hB_ex
  exact ge_of_tendsto'
    (mpTransfer_tendsto_taylor μU μW c Wprod Φ hΦ sqW hsqW feat hfeat K hK_sep B hB0 hB)
    (fun N ↦ mpTransfer_taylor_nonneg μU μW c hc C_Z hCZ w hw chiVal Wprod hW_gram
      (fun U α ↦ sqW U α * Φ U α) (fun α ↦ (hsqW α).mul (hΦ α)) feat hfeat N)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Z : Type*} [AddCommGroup Z] [Fintype Z]

/-- Dimensions of a 3D spatial time-slice embedded as `BoxSite (spatialBoxDims Ms)` (with `L_0 = 0`
    so there are zero timelike edges/plaquettes/cubes). -/
def spatialBoxDims (Ms : Fin 3 → ℕ) : Fin 4 → ℕ :=
  ![0, Ms 0, Ms 1, Ms 2]

/-- Slice configuration space `(U_sp, α_sp)` on a 3D spatial open box `[0, M_1] × [0, M_2] × [0, M_3]`. -/
abbrev SliceState (Ms : Fin 3 → ℕ) (G : Type*) (Z : Type*) : Type _ :=
  (BoxLink (spatialBoxDims Ms) → G) × (BoxPlaq (spatialBoxDims Ms) → Z)

/-- Product Haar measure on spatial slice sites `BoxSite (spatialBoxDims Ms) → G` (temporal links). -/
def sliceSiteHaar (Ms : Fin 3 → ℕ) : Measure (BoxSite (spatialBoxDims Ms) → G) :=
  Measure.pi (fun _ : BoxSite (spatialBoxDims Ms) ↦ probHaar G)

instance instIsProbSliceSiteHaar (Ms : Fin 3 → ℕ) :
    IsProbabilityMeasure (sliceSiteHaar G Ms) := by
  unfold sliceSiteHaar; infer_instance

/-- Timelike plaquette holonomy between spatial slice `0` (`U₀`) and spatial slice `1` (`U₁`)
    connected by temporal links `V : BoxSite (spatialBoxDims Ms) → G`. -/
def mpSlabPlaqHol {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (V : BoxSite (spatialBoxDims Ms) → G)
    (U₀ U₁ : BoxLink (spatialBoxDims Ms) → G)
    (e : BoxLink (spatialBoxDims Ms)) : G :=
  V e.1.1 * U₁ e * (V (boxStep e.1.1 e.1.2 e.2))⁻¹ * (U₀ e)⁻¹

/-- Spatial slice weight `W_sl(U, α)` (spatial plaquettes and spatial 3-cubes). -/
def mpSpatialSliceWeight {Ms : Fin 3 → ℕ} (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (s : SliceState Ms G Z) : ℝ :=
  mpBoltzmann G ι s_G s_f β_G β_f W_c s.1 s.2

/-- Exact 1-step Mack-Petkova slab transfer kernel `K(s₀, s₁)` between adjacent 3D spatial slices:
    integrates temporal links `V` and sums temporal plaquette center variables `γ : E_sp → Z`. -/
def mpTransferKernel {Ms : Fin 3 → ℕ} (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (s₀ s₁ : SliceState Ms G Z) : ℝ :=
  Real.sqrt (mpSpatialSliceWeight G ι s_G s_f β_G β_f W_c s₀) *
  Real.sqrt (mpSpatialSliceWeight G ι s_G s_f β_G β_f W_c s₁) *
  ∑ γ : BoxLink (spatialBoxDims Ms) → Z,
    (∫ V : BoxSite (spatialBoxDims Ms) → G,
      Real.exp (β_G * ∑ e : BoxLink (spatialBoxDims Ms),
          s_G (mpSlabPlaqHol V s₀.1 s₁.1 e) +
        β_f * ∑ e : BoxLink (spatialBoxDims Ms),
          s_f ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₀.1 s₁.1 e)) ∂(sliceSiteHaar G Ms)) *
    ∏ p : BoxPlaq (spatialBoxDims Ms),
      W_c (s₁.2 p - s₀.2 p - boxD1 (spatialBoxDims Ms) Z γ p)

omit [T2Space G] in
/-- **(c1) Exact Symmetry of the 1-Step Transfer Kernel (`mpTransferKernel_symm`):**
    `K(s₀, s₁) = K(s₁, s₀)` for every pair of slice states `s₀, s₁`. -/
theorem mpTransferKernel_symm {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ}
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_inv : ∀ u, s_G u⁻¹ = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (hsf_inv : ∀ u, s_f u⁻¹ = s_f u)
    (β_G β_f : ℝ) {W_c : Z → ℝ} (hW_even : ∀ z, W_c (-z) = W_c z)
    (s₀ s₁ : SliceState Ms G Z) :
    mpTransferKernel G ι s_G s_f β_G β_f W_c s₀ s₁ =
      mpTransferKernel G ι s_G s_f β_G β_f W_c s₁ s₀ := by
  unfold mpTransferKernel
  have hsqrt :
      Real.sqrt (mpSpatialSliceWeight G ι s_G s_f β_G β_f W_c s₀) *
        Real.sqrt (mpSpatialSliceWeight G ι s_G s_f β_G β_f W_c s₁) =
      Real.sqrt (mpSpatialSliceWeight G ι s_G s_f β_G β_f W_c s₁) *
        Real.sqrt (mpSpatialSliceWeight G ι s_G s_f β_G β_f W_c s₀) := mul_comm _ _
  rw [hsqrt]
  apply congrArg (HMul.hMul _)
  -- Substitute γ ↦ -γ in the outer sum and V ↦ V⁻¹ in the Haar integral
  let eNeg : (BoxLink (spatialBoxDims Ms) → Z) ≃ (BoxLink (spatialBoxDims Ms) → Z) := Equiv.neg _
  rw [← Equiv.sum_comp eNeg]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  let meInv : (BoxSite (spatialBoxDims Ms) → G) ≃ᵐ (BoxSite (spatialBoxDims Ms) → G) :=
    (Homeomorph.piCongrRight (fun _ : BoxSite (spatialBoxDims Ms) ↦ Homeomorph.inv G)).toMeasurableEquiv
  have hinv_mp : MeasurePreserving meInv (sliceSiteHaar G Ms) (sliceSiteHaar G Ms) := by
    refine ⟨meInv.measurable, ?_⟩
    unfold sliceSiteHaar
    symm
    refine Measure.pi_eq fun t ht ↦ ?_
    rw [Measure.map_apply meInv.measurable (MeasurableSet.univ_pi ht)]
    have hpre : meInv ⁻¹' (Set.univ.pi t) = Set.univ.pi (fun x ↦ Inv.inv ⁻¹' (t x)) := by
      ext V; simp [meInv]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    exact (⟨continuous_inv.measurable, probHaar_inv G⟩ :
      MeasurePreserving Inv.inv (probHaar G) (probHaar G)).measure_preimage
      (ht x).nullMeasurableSet
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← hinv_mp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    have hmeV : ∀ x, meInv V x = (V x)⁻¹ := fun _ ↦ rfl
    have hhol_swap : ∀ e : BoxLink (spatialBoxDims Ms),
        mpSlabPlaqHol (meInv V) s₀.1 s₁.1 e =
          (V e.1.1)⁻¹ * (mpSlabPlaqHol V s₁.1 s₀.1 e)⁻¹ * ((V e.1.1)⁻¹)⁻¹ := by
      intro e
      unfold mpSlabPlaqHol
      simp only [hmeV]
      exact grp_slab_inv_swap (V e.1.1) (V (boxStep e.1.1 e.1.2 e.2)) (s₀.1 e) (s₁.1 e)
    refine congrArg Real.exp (congrArg₂ (· + ·) (congrArg (β_G * ·) ?_) (congrArg (β_f * ·) ?_))
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hhol_swap e, hsG_conj, hsG_inv]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hneg_e : (eNeg γ) e = -γ e := rfl
      rw [hneg_e, center_hom_inv hι0 hι_add, inv_inv, hhol_swap e]
      have hcomm : ι (γ e) * ((V e.1.1)⁻¹ * (mpSlabPlaqHol V s₁.1 s₀.1 e)⁻¹ * ((V e.1.1)⁻¹)⁻¹) =
          (V e.1.1)⁻¹ * ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₁.1 s₀.1 e)⁻¹ * ((V e.1.1)⁻¹)⁻¹ :=
        grp_center_conj_inv (hι_center _ _) (hι_center _ _)
      rw [hcomm, hsf_conj, hsf_inv]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hneg_d1 : boxD1 (spatialBoxDims Ms) Z (eNeg γ) p = -(boxD1 (spatialBoxDims Ms) Z γ p) := by
      change boxD1 (spatialBoxDims Ms) Z (-γ) p = _; simp only [map_neg, Pi.neg_apply]
    rw [hneg_d1]
    have heq_neg : s₁.2 p - s₀.2 p - -(boxD1 (spatialBoxDims Ms) Z γ p) =
        -(s₀.2 p - s₁.2 p - boxD1 (spatialBoxDims Ms) Z γ p) := by abel
    rw [heq_neg, hW_even]

/-- 1-step transfer operator `(mpTransferOp ... Φ)(s₀) = ∑_{α₁} ∫_{U₁} K(s₀, (U₁, α₁)) Φ(U₁, α₁) dU₁`. -/
def mpTransferOp {Ms : Fin 3 → ℕ} (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (Φ : SliceState Ms G Z → ℝ) (s₀ : SliceState Ms G Z) : ℝ :=
  ∑ α₁ : BoxPlaq (spatialBoxDims Ms) → Z,
    ∫ U₁ : BoxLink (spatialBoxDims Ms) → G,
      mpTransferKernel G ι s_G s_f β_G β_f W_c s₀ (U₁, α₁) * Φ (U₁, α₁)
        ∂(boxHaar4D G (spatialBoxDims Ms))

/-- Quadratic form `⟨Φ, T Ψ⟩` of the 1-step Mack-Petkova transfer operator on `SliceState Ms G Z`. -/
def mpTransferForm {Ms : Fin 3 → ℕ} (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    (W_c : Z → ℝ) (Φ Ψ : SliceState Ms G Z → ℝ) : ℝ :=
  ∑ α₀ : BoxPlaq (spatialBoxDims Ms) → Z,
    ∫ U₀ : BoxLink (spatialBoxDims Ms) → G,
      Φ (U₀, α₀) * mpTransferOp G ι s_G s_f β_G β_f W_c Ψ (U₀, α₀)
        ∂(boxHaar4D G (spatialBoxDims Ms))

/-- Finite abelian real Fourier coefficient `Ŵ_c(χ) = ∑_{z ∈ Z} W_c(z) Re χ(z)` for an even weight
    `W_c(-z) = W_c(z)`. -/
def zHatWeight (W_c : Z → ℝ) (χ : AddChar Z ℂ) : ℝ :=
  ∑ z : Z, W_c z * (χ z).re

omit [Fintype Z] in
lemma addChar_fin_norm_eq_one [Finite Z] (χ : AddChar Z ℂ) (z : Z) : ‖χ z‖ = 1 := by
  have : Fintype Z := Fintype.ofFinite Z
  have hpow : χ z ^ Fintype.card Z = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hn : ‖χ z‖ ^ Fintype.card Z = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnn : 0 ≤ ‖χ z‖ := norm_nonneg _
  have hcard : 0 < Fintype.card Z := Fintype.card_pos
  rcases lt_trichotomy ‖χ z‖ 1 with hlt | heq | hgt
  · exfalso
    have : ‖χ z‖ ^ Fintype.card Z < 1 ^ Fintype.card Z :=
      pow_lt_pow_left₀ hlt hnn hcard.ne'
    simp only [one_pow] at this; linarith
  · exact heq
  · exfalso
    have : (1 : ℝ) ^ Fintype.card Z < ‖χ z‖ ^ Fintype.card Z :=
      pow_lt_pow_left₀ hgt zero_le_one hcard.ne'
    simp only [one_pow] at this; linarith

omit [Fintype Z] in
lemma addChar_fin_neg_eq_conj [Finite Z] (χ : AddChar Z ℂ) (z : Z) : χ (-z) = star (χ z) := by
  have h1 : χ (-z) * χ z = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : star (χ z) * χ z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      addChar_fin_norm_eq_one, one_pow, Complex.ofReal_one]
  have hne : χ z ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Exact real Fourier inversion for any reflection-even weight `W_c(-z) = W_c(z)` on a finite
    abelian group `Z`:
    `W_c(a - b) = |Z|⁻¹ ∑_χ Ŵ_c(χ) (Re χ(a) Re χ(b) + Im χ(a) Im χ(b))`. -/
theorem zWeight_fourier_expansion {W_c : Z → ℝ} (hW_even : ∀ z, W_c (-z) = W_c z) (a b : Z) :
    W_c (a - b) = (Fintype.card Z : ℝ)⁻¹ * ∑ χ : AddChar Z ℂ,
      zHatWeight W_c χ * ((χ a).re * (χ b).re + (χ a).im * (χ b).im) := by
  classical
  have hcard : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hre_sub : ∀ χ : AddChar Z ℂ,
      (χ (a - b)).re = (χ a).re * (χ b).re + (χ a).im * (χ b).im := by
    intro χ
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, addChar_fin_neg_eq_conj, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hsum_im : ∀ χ : AddChar Z ℂ, ∑ z : Z, W_c z * (χ z).im = 0 := by
    intro χ
    have hneg : (∑ z : Z, W_c z * (χ z).im) = -(∑ z : Z, W_c z * (χ z).im) := by
      rw [← Finset.sum_neg_distrib]
      refine Equiv.sum_comp (Equiv.neg Z) (fun z ↦ W_c z * (χ z).im) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change W_c (-z) * (χ (-z)).im = -(W_c z * (χ z).im)
      rw [hW_even z, addChar_fin_neg_eq_conj, Complex.star_def, Complex.conj_im]
      ring
    linarith
  have horth : ∀ x : Z,
      ∑ χ : AddChar Z ℂ, (χ x).re = if x = 0 then (Fintype.card Z : ℝ) else 0 := by
    intro x
    have h := congrArg Complex.re (AddChar.sum_apply_eq_ite x)
    rw [Complex.re_sum] at h
    rw [h]
    split_ifs <;> simp
  have hexp :
      (∑ χ : AddChar Z ℂ, zHatWeight W_c χ * (χ (a - b)).re) =
      ∑ z : Z, W_c z * ∑ χ : AddChar Z ℂ, (χ (a - b - z)).re := by
    unfold zHatWeight
    have hstep : ∀ χ : AddChar Z ℂ,
        (∑ z : Z, W_c z * (χ z).re) * (χ (a - b)).re =
        ∑ z : Z, W_c z * (χ (a - b - z)).re := by
      intro χ
      have hre_diff : ∀ z : Z,
          (χ (a - b - z)).re = (χ (a - b)).re * (χ z).re + (χ (a - b)).im * (χ z).im := by
        intro z
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, addChar_fin_neg_eq_conj, Complex.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hre_diff, mul_add, Finset.sum_add_distrib]
      have hzero : (∑ z : Z, W_c z * ((χ (a - b)).im * (χ z).im)) = 0 := by
        calc ∑ z : Z, W_c z * ((χ (a - b)).im * (χ z).im)
            = (χ (a - b)).im * ∑ z : Z, W_c z * (χ z).im := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ = 0 := by rw [hsum_im χ, mul_zero]
      rw [hzero, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.mul_sum]
  simp_rw [← hre_sub]
  rw [hexp]
  simp_rw [horth]
  have hsingle : (∑ z : Z, W_c z * if a - b - z = 0 then (Fintype.card Z : ℝ) else 0) =
      W_c (a - b) * (Fintype.card Z : ℝ) := by
    rw [Finset.sum_eq_single (a - b)]
    · simp
    · intro z _ hne
      have : a - b - z ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  field_simp [hcard]

/-- Hard monopole suppression `1_{z = 0}` has strictly positive Fourier transform `Ŵ_c(χ) = 1 ≥ 0`. -/
theorem mpHardCubeWeight_fourier_nonneg [DecidableEq Z] (χ : AddChar Z ℂ) :
    0 ≤ zHatWeight (mpHardCubeWeight (Z := Z)) χ := by
  unfold zHatWeight mpHardCubeWeight
  rw [Finset.sum_eq_single (0 : Z)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Soft `Z_2` monopole suppression `exp(λ * (-1)^z)` has nonnegative Fourier transform for all `λ ≥ 0`. -/
theorem mpSoftZ2CubeWeight_fourier_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (χ : AddChar (ZMod 2) ℂ) :
    0 ≤ zHatWeight (mpSoftZ2CubeWeight lam) χ := by
  unfold zHatWeight mpSoftZ2CubeWeight
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have h1sq : χ 1 ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, (by decide : (1 : ZMod 2) + 1 = 0), AddChar.map_zero_eq_one]
  rcases sq_eq_one_iff.mp h1sq with h1 | h1
  · simp only [AddChar.map_zero_eq_one, Complex.one_re, ↓reduceIte, mul_one,
      (by decide : (1 : ZMod 2) ≠ 0), h1]
    positivity
  · simp only [AddChar.map_zero_eq_one, Complex.one_re, ↓reduceIte, mul_one,
      (by decide : (1 : ZMod 2) ≠ 0), h1, Complex.neg_re, mul_neg_one]
    have hle : Real.exp (-lam) ≤ Real.exp lam := Real.exp_le_exp.mpr (by linarith)
    linarith

omit [T2Space G] in
/-- **(c2) Positive Semidefiniteness of the Mack-Petkova Transfer Operator (`mpTransferOp_posSemidef`):**
    For ANY compact group `G`, ANY finite central subgroup `ι : Z → G`, ANY two continuous unitary
    representations `R_G, R_f` at couplings `0 ≤ β_G, 0 ≤ β_f`, and ANY reflection-even
    monopole cube weight `W_c` with nonnegative Fourier coefficients `∀ χ, 0 ≤ zHatWeight W_c χ`
    (satisfied unconditionally by BOTH hard suppression `mpHardCubeWeight` AND soft `Z_2`
    suppression `mpSoftZ2CubeWeight lam` at `lam ≥ 0`!), the 1-step transfer operator is positive
    semidefinite: `0 ≤ ⟨Φ, T Φ⟩` for EVERY continuous slice function `Φ`! -/
theorem mpTransferOp_posSemidef {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {dG df : ℕ} (R_G : ContUnitaryRep G dG) (R_f : ContUnitaryRep G df)
    {β_G β_f : ℝ} (hβG : 0 ≤ β_G) (hβf : 0 ≤ β_f)
    {W_c : Z → ℝ} (hW_even : ∀ z, W_c (-z) = W_c z)
    (hW_hat : ∀ χ : AddChar Z ℂ, 0 ≤ zHatWeight W_c χ)
    {Φ : SliceState Ms G Z → ℝ}
    (hΦ : ∀ α : BoxPlaq (spatialBoxDims Ms) → Z, Continuous (fun U ↦ Φ (U, α))) :
    0 ≤ mpTransferForm G ι (charPlaq G R_G) (charPlaq G R_f) β_G β_f W_c Φ Φ := by
  classical
  let L3 := spatialBoxDims Ms
  let E3 := BoxLink L3
  let P3 := BoxPlaq L3
  let S3 := BoxSite L3
  let μU : Measure (E3 → G) := boxHaar4D G L3
  let μW : Measure (S3 → G) := sliceSiteHaar G Ms
  have : IsProbabilityMeasure μU := by dsimp [μU]; infer_instance
  have : IsProbabilityMeasure μW := by dsimp [μW]; infer_instance
  let sG := charPlaq G R_G
  let sf := charPlaq G R_f
  have hsG : Continuous sG := continuous_charPlaq G R_G
  have hsf : Continuous sf := continuous_charPlaq G R_f
  have hsG_conj : ∀ g u : G, sG (g * u * g⁻¹) = sG u := fun g u ↦ by
    unfold sG charPlaq ContUnitaryRep.char
    rw [R_G.ρ_mul, R_G.ρ_mul, R_G.ρ_inv, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      R_G.ρ_conjTranspose_mul, Matrix.one_mul]
  have hsf_conj : ∀ g u : G, sf (g * u * g⁻¹) = sf u := fun g u ↦ by
    unfold sf charPlaq ContUnitaryRep.char
    rw [R_f.ρ_mul, R_f.ρ_mul, R_f.ρ_inv, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      R_f.ρ_conjTranspose_mul, Matrix.one_mul]
  -- Define separated slice variables:
  -- h_G(U, W, e) = (boxGaugeTransform W U) e
  -- h_f(U, W, η, e) = (ι (η e))⁻¹ * (boxGaugeTransform W U) e
  -- β_α(α, η, p) = α p - boxD1 L3 Z η p
  let hG : (E3 → G) → (S3 → G) → E3 → G := fun U W e ↦ boxGaugeTransform W U e
  let hf : (E3 → G) → (S3 → G) → (E3 → Z) → E3 → G := fun U W η e ↦
    (ι (η e))⁻¹ * boxGaugeTransform W U e
  let βA : (P3 → Z) → (E3 → Z) → P3 → Z := fun α η p ↦ α p - boxD1 L3 Z η p
  -- Real Gram features for the exponent β_G ∑ s_G(hG1 * hG0⁻¹) + β_f ∑ s_f(hf1 * hf0⁻¹):
  let IdxG := E3 × ((Fin dG ⊕ Fin dG) × (Fin dG ⊕ Fin dG))
  let IdxF := E3 × ((Fin df ⊕ Fin df) × (Fin df ⊕ Fin df))
  let Idx := IdxG ⊕ IdxF
  let feat : Idx → (E3 → G) → (S3 → G) → (E3 → Z) → ℝ
    | Sum.inl (e, (i, j)), U, W, _ => Real.sqrt (β_G / 2) * reBlocks (R_G.ρ (hG U W e)) i j
    | Sum.inr (e, (i, j)), U, W, η => Real.sqrt (β_f / 2) * reBlocks (R_f.ρ (hf U W η e)) i j
  have hgram_exp : ∀ (U₀ U₁ : E3 → G) (W₀ W₁ : S3 → G) (η₀ η₁ : E3 → Z),
      β_G * (∑ e : E3, sG (hG U₁ W₁ e * (hG U₀ W₀ e)⁻¹)) +
        β_f * (∑ e : E3, sf (hf U₁ W₁ η₁ e * (hf U₀ W₀ η₀ e)⁻¹)) =
      ∑ a : Idx, feat a U₁ W₁ η₁ * feat a U₀ W₀ η₀ := by
    intro U₀ U₁ W₀ W₁ η₀ η₁
    have hreG : ∀ a b : G, sG (a * b⁻¹) =
        (1 / 2 : ℝ) * ∑ p : (Fin dG ⊕ Fin dG) × (Fin dG ⊕ Fin dG),
          reBlocks (R_G.ρ a) p.1 p.2 * reBlocks (R_G.ρ b) p.1 p.2 := by
      intro a b
      have h2 : 2 * (R_G.ρ (a * b⁻¹)).trace.re =
          ∑ p : (Fin dG ⊕ Fin dG) × (Fin dG ⊕ Fin dG),
            reBlocks (R_G.ρ a) p.1 p.2 * reBlocks (R_G.ρ b) p.1 p.2 := by
        rw [← trace_reBlocks (R_G.ρ (a * b⁻¹)), R_G.ρ_mul, R_G.ρ_inv,
          reBlocks_mul, ← reBlocks_transpose]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Fintype.sum_prod_type]
      change (R_G.ρ (a * b⁻¹)).trace.re = _; linarith
    have hreF : ∀ a b : G, sf (a * b⁻¹) =
        (1 / 2 : ℝ) * ∑ p : (Fin df ⊕ Fin df) × (Fin df ⊕ Fin df),
          reBlocks (R_f.ρ a) p.1 p.2 * reBlocks (R_f.ρ b) p.1 p.2 := by
      intro a b
      have h2 : 2 * (R_f.ρ (a * b⁻¹)).trace.re =
          ∑ p : (Fin df ⊕ Fin df) × (Fin df ⊕ Fin df),
            reBlocks (R_f.ρ a) p.1 p.2 * reBlocks (R_f.ρ b) p.1 p.2 := by
        rw [← trace_reBlocks (R_f.ρ (a * b⁻¹)), R_f.ρ_mul, R_f.ρ_inv,
          reBlocks_mul, ← reBlocks_transpose]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Fintype.sum_prod_type]
      change (R_f.ρ (a * b⁻¹)).trace.re = _; linarith
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ e : E3, ∑ p : (Fin dG ⊕ Fin dG) × (Fin dG ⊕ Fin dG),
          feat (Sum.inl (e, p)) U₁ W₁ η₁ * feat (Sum.inl (e, p)) U₀ W₀ η₀) =
        β_G * ∑ e : E3, sG (hG U₁ W₁ e * (hG U₀ W₀ e)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hreG]
      have hsq : Real.sqrt (β_G / 2) * Real.sqrt (β_G / 2) = β_G / 2 :=
        Real.mul_self_sqrt (by linarith)
      simp only [feat]
      have hfac : ∀ p : (Fin dG ⊕ Fin dG) × (Fin dG ⊕ Fin dG),
          (Real.sqrt (β_G / 2) * reBlocks (R_G.ρ (hG U₁ W₁ e)) p.1 p.2) *
            (Real.sqrt (β_G / 2) * reBlocks (R_G.ρ (hG U₀ W₀ e)) p.1 p.2) =
          (β_G / 2) * (reBlocks (R_G.ρ (hG U₁ W₁ e)) p.1 p.2 *
            reBlocks (R_G.ρ (hG U₀ W₀ e)) p.1 p.2) := fun p ↦ by
        calc _ = (Real.sqrt (β_G / 2) * Real.sqrt (β_G / 2)) *
              (reBlocks (R_G.ρ (hG U₁ W₁ e)) p.1 p.2 *
                reBlocks (R_G.ρ (hG U₀ W₀ e)) p.1 p.2) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hfac, ← Finset.mul_sum]; ring
    have h2 : (∑ e : E3, ∑ p : (Fin df ⊕ Fin df) × (Fin df ⊕ Fin df),
          feat (Sum.inr (e, p)) U₁ W₁ η₁ * feat (Sum.inr (e, p)) U₀ W₀ η₀) =
        β_f * ∑ e : E3, sf (hf U₁ W₁ η₁ e * (hf U₀ W₀ η₀ e)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hreF]
      have hsq : Real.sqrt (β_f / 2) * Real.sqrt (β_f / 2) = β_f / 2 :=
        Real.mul_self_sqrt (by linarith)
      simp only [feat]
      have hfac : ∀ p : (Fin df ⊕ Fin df) × (Fin df ⊕ Fin df),
          (Real.sqrt (β_f / 2) * reBlocks (R_f.ρ (hf U₁ W₁ η₁ e)) p.1 p.2) *
            (Real.sqrt (β_f / 2) * reBlocks (R_f.ρ (hf U₀ W₀ η₀ e)) p.1 p.2) =
          (β_f / 2) * (reBlocks (R_f.ρ (hf U₁ W₁ η₁ e)) p.1 p.2 *
            reBlocks (R_f.ρ (hf U₀ W₀ η₀ e)) p.1 p.2) := fun p ↦ by
        calc _ = (Real.sqrt (β_f / 2) * Real.sqrt (β_f / 2)) *
              (reBlocks (R_f.ρ (hf U₁ W₁ η₁ e)) p.1 p.2 *
                reBlocks (R_f.ρ (hf U₀ W₀ η₀ e)) p.1 p.2) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hfac, ← Finset.mul_sum]; ring
    rw [h1, h2]
  -- Continuity of feat a in (U, W)
  have hfeat_cont : ∀ (a : Idx) (η : E3 → Z),
      Continuous (fun UW : (E3 → G) × (S3 → G) ↦ feat a UW.1 UW.2 η) := by
    intro a η
    have hcont_reBlocks : ∀ {d : ℕ} (R : ContUnitaryRep G d) (i j : Fin d ⊕ Fin d),
        Continuous (fun g : G ↦ reBlocks (R.ρ g) i j) := by
      intro d R i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [reBlocks, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      · exact Complex.continuous_re.comp (R.ρ_cont i j)
      · exact (Complex.continuous_im.comp (R.ρ_cont i j)).neg
      · exact Complex.continuous_im.comp (R.ρ_cont i j)
      · exact Complex.continuous_re.comp (R.ρ_cont i j)
    have hcont_hG : ∀ e : E3, Continuous (fun UW : (E3 → G) × (S3 → G) ↦ hG UW.1 UW.2 e) := by
      intro e
      unfold hG boxGaugeTransform
      exact (((continuous_apply e.1.1).comp continuous_snd).mul
        ((continuous_apply e).comp continuous_fst)).mul
        ((continuous_apply _).comp continuous_snd).inv
    rcases a with ⟨e, ⟨i, j⟩⟩ | ⟨e, ⟨i, j⟩⟩
    · exact continuous_const.mul ((hcont_reBlocks R_G i j).comp (hcont_hG e))
    · exact continuous_const.mul
        ((hcont_reBlocks R_f i j).comp (continuous_const.mul (hcont_hG e)))
  -- Rewrite the kernel K(s₀, s₁) using V = W₀⁻¹ * W₁ and γ = η₁ - η₀!
  have hK_sep : ∀ (s₀ s₁ : SliceState Ms G Z),
      mpTransferKernel G ι sG sf β_G β_f W_c s₀ s₁ =
      ((Fintype.card (E3 → Z) : ℝ)⁻¹) *
        Real.sqrt (mpSpatialSliceWeight G ι sG sf β_G β_f W_c s₀) *
        Real.sqrt (mpSpatialSliceWeight G ι sG sf β_G β_f W_c s₁) *
        ∑ η₀ : E3 → Z, ∑ η₁ : E3 → Z,
          (∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
            Real.exp (∑ a : Idx, feat a s₁.1 W₁ η₁ * feat a s₀.1 W₀ η₀) ∂μW ∂μW) *
          ∏ p : P3, W_c (βA s₁.2 η₁ p - βA s₀.2 η₀ p) := by
    intro s₀ s₁
    have hcardE : (Fintype.card (E3 → Z) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold mpTransferKernel
    -- Step A: For any fixed W₀, ∫_V f(V) = ∫_{W₁} f(W₀⁻¹ * W₁), so averaging over W₀ gives the double integral
    have hV_split : ∀ (γ : E3 → Z),
        (∫ V : S3 → G,
          Real.exp (β_G * ∑ e : E3, sG (mpSlabPlaqHol V s₀.1 s₁.1 e) +
            β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₀.1 s₁.1 e)) ∂μW) =
        ∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
          Real.exp (β_G * ∑ e : E3, sG (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹) +
            β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹))) ∂μW ∂μW := by
      intro γ
      have hinner : ∀ W₀ : S3 → G,
          (∫ V : S3 → G,
            Real.exp (β_G * ∑ e : E3, sG (mpSlabPlaqHol V s₀.1 s₁.1 e) +
              β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₀.1 s₁.1 e)) ∂μW) =
          ∫ W₁ : S3 → G,
            Real.exp (β_G * ∑ e : E3, sG (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹) +
              β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹))) ∂μW := by
        intro W₀
        let meL : (S3 → G) ≃ᵐ (S3 → G) :=
          (Homeomorph.piCongrRight (fun x : S3 ↦ Homeomorph.mulLeft (W₀ x)⁻¹)).toMeasurableEquiv
        have hmpL : MeasurePreserving meL μW μW := by
          refine ⟨meL.measurable, ?_⟩
          dsimp [μW]; unfold sliceSiteHaar; symm
          refine Measure.pi_eq fun t ht ↦ ?_
          rw [Measure.map_apply meL.measurable (MeasurableSet.univ_pi ht)]
          have hpre : meL ⁻¹' (Set.univ.pi t) =
              Set.univ.pi (fun x ↦ (fun u : G ↦ (W₀ x)⁻¹ * u) ⁻¹' (t x)) := by
            ext W₁; simp [meL]
          rw [hpre, Measure.pi_pi]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          exact (⟨measurable_const_mul _, probHaar_mul_left G _⟩ :
            MeasurePreserving (fun u : G ↦ (W₀ x)⁻¹ * u) (probHaar G) (probHaar G)).measure_preimage
            (ht x).nullMeasurableSet
        rw [← hmpL.integral_comp']
        refine integral_congr_ae (Filter.Eventually.of_forall fun W₁ ↦ ?_)
        have hmeL : ∀ x, meL W₁ x = (W₀ x)⁻¹ * W₁ x := fun _ ↦ rfl
        have hconj_e : ∀ e : E3,
            W₀ e.1.1 * mpSlabPlaqHol (meL W₁) s₀.1 s₁.1 e * (W₀ e.1.1)⁻¹ =
              hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹ := by
          intro e
          dsimp [hG]; unfold mpSlabPlaqHol boxGaugeTransform
          simp only [hmeL]
          exact grp_slab_gauge_split (W₀ e.1.1) (W₀ (boxStep e.1.1 e.1.2 e.2))
            (W₁ e.1.1) (W₁ (boxStep e.1.1 e.1.2 e.2)) (s₀.1 e) (s₁.1 e)
        refine congrArg Real.exp (congrArg₂ (· + ·) (congrArg (β_G * ·) ?_) (congrArg (β_f * ·) ?_))
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← hconj_e e, hsG_conj]
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hinv_c : (ι (γ e))⁻¹ * W₀ e.1.1 = W₀ e.1.1 * (ι (γ e))⁻¹ := by
            rw [← center_hom_inv hι0 hι_add]; exact hι_center _ _
          have hc2 : W₀ e.1.1 * ((ι (γ e))⁻¹ *
                mpSlabPlaqHol (meL W₁) s₀.1 s₁.1 e) * (W₀ e.1.1)⁻¹ =
              (ι (γ e))⁻¹ * (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹) := by
            rw [← hconj_e e]
            set w := W₀ e.1.1
            set z := (ι (γ e))⁻¹
            set m := mpSlabPlaqHol (meL W₁) s₀.1 s₁.1 e
            calc w * (z * m) * w⁻¹ = (w * z) * m * w⁻¹ := by group
              _ = (z * w) * m * w⁻¹ := by rw [← hinv_c]
              _ = z * (w * m * w⁻¹) := by group
          rw [← hc2, hsf_conj]
      have hconst : (∫ _ : S3 → G, (∫ V : S3 → G,
          Real.exp (β_G * ∑ e : E3, sG (mpSlabPlaqHol V s₀.1 s₁.1 e) +
            β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₀.1 s₁.1 e)) ∂μW) ∂μW) =
          ∫ V : S3 → G,
            Real.exp (β_G * ∑ e : E3, sG (mpSlabPlaqHol V s₀.1 s₁.1 e) +
              β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₀.1 s₁.1 e)) ∂μW := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [← hconst]
      exact integral_congr_ae (Filter.Eventually.of_forall hinner)
    -- Step B: Average γ = η₁ - η₀ over η₀, η₁ : E3 → Z
    have hγ_split : ∀ Fγ : (E3 → Z) → ℝ,
        (∑ γ : E3 → Z, Fγ γ) =
        (Fintype.card (E3 → Z) : ℝ)⁻¹ * ∑ η₀ : E3 → Z, ∑ η₁ : E3 → Z, Fγ (η₁ - η₀) := by
      intro Fγ
      have hinner : ∀ η₀ : E3 → Z, ∑ η₁ : E3 → Z, Fγ (η₁ - η₀) = ∑ γ : E3 → Z, Fγ γ := fun η₀ ↦
        Equiv.sum_comp (Equiv.subRight η₀) Fγ
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcardE]
    have hsub_eq : ∀ η₀ η₁ : E3 → Z,
        (∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
          Real.exp (β_G * ∑ e : E3, sG (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹) +
            β_f * ∑ e : E3, sf ((ι ((η₁ - η₀) e))⁻¹ * (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹)))
            ∂μW ∂μW) *
          ∏ p : P3, W_c (s₁.2 p - s₀.2 p - boxD1 L3 Z (η₁ - η₀) p) =
        (∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
          Real.exp (∑ a : Idx, feat a s₁.1 W₁ η₁ * feat a s₀.1 W₀ η₀) ∂μW ∂μW) *
          ∏ p : P3, W_c (βA s₁.2 η₁ p - βA s₀.2 η₀ p) := by
      intro η₀ η₁
      refine congrArg₂ (· * ·) ?_ ?_
      · refine integral_congr_ae (Filter.Eventually.of_forall fun W₀ ↦ ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun W₁ ↦ ?_)
        dsimp only
        rw [← hgram_exp s₀.1 s₁.1 W₀ W₁ η₀ η₁]
        refine congrArg Real.exp (congrArg₂ (· + ·) rfl (congrArg (β_f * ·) ?_))
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        apply congrArg sf
        dsimp only [hf]
        simp only [Pi.sub_apply]
        rw [center_hom_sub hι0 hι_add, _root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev]
        set z0 := ι (η₀ e)
        set z1 := (ι (η₁ e))⁻¹
        set g1 := hG s₁.1 W₁ e
        set g0 := (hG s₀.1 W₀ e)⁻¹
        have hc : z0 * (g1 * g0) = (g1 * g0) * z0 := hι_center _ _
        have hcc : z0 * z1 = z1 * z0 := hι_center _ _
        calc z0 * z1 * (g1 * g0) = z1 * (z0 * (g1 * g0)) := by rw [hcc]; group
          _ = z1 * ((g1 * g0) * z0) := by rw [hc]
          _ = z1 * g1 * (g0 * z0) := by group
          _ = z1 * g1 * (g0 * z0⁻¹⁻¹) := by rw [inv_inv]
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [map_sub]
        dsimp only [βA, Pi.sub_apply]
        apply congrArg W_c; abel
    have hV_split' : ∀ (γ : E3 → Z),
        (∫ V : BoxSite (spatialBoxDims Ms) → G,
          Real.exp (β_G * ∑ e : BoxLink (spatialBoxDims Ms),
              sG (mpSlabPlaqHol V s₀.1 s₁.1 e) +
            β_f * ∑ e : BoxLink (spatialBoxDims Ms),
              sf ((ι (γ e))⁻¹ * mpSlabPlaqHol V s₀.1 s₁.1 e)) ∂(sliceSiteHaar G Ms)) =
        ∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
          Real.exp (β_G * ∑ e : E3, sG (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹) +
            β_f * ∑ e : E3, sf ((ι (γ e))⁻¹ * (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹))) ∂μW ∂μW :=
      hV_split
    simp_rw [hV_split']
    rw [hγ_split]
    have hsum_sub :
        (∑ η₀ : E3 → Z, ∑ η₁ : E3 → Z,
          (∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
            Real.exp (β_G * ∑ e : E3, sG (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹) +
              β_f * ∑ e : E3, sf ((ι ((η₁ - η₀) e))⁻¹ * (hG s₁.1 W₁ e * (hG s₀.1 W₀ e)⁻¹)))
              ∂μW ∂μW) *
            ∏ p : P3, W_c (s₁.2 p - s₀.2 p - boxD1 L3 Z (η₁ - η₀) p)) =
        ∑ η₀ : E3 → Z, ∑ η₁ : E3 → Z,
          (∫ W₀ : S3 → G, ∫ W₁ : S3 → G,
            Real.exp (∑ a : Idx, feat a s₁.1 W₁ η₁ * feat a s₀.1 W₀ η₀) ∂μW ∂μW) *
            ∏ p : P3, W_c (βA s₁.2 η₁ p - βA s₀.2 η₀ p) :=
      Finset.sum_congr rfl fun η₀ _ ↦ Finset.sum_congr rfl fun η₁ _ ↦ hsub_eq η₀ η₁
    rw [hsum_sub]
    ring
  -- Now prove ⟨Φ, T Φ⟩ ≥ 0 via Fourier Gram expansion of W_c + mpTransfer_gram_posSemidef!
  have : Fintype (P3 → AddChar Z ℂ) := inferInstance
  have : Fintype (P3 → Bool) := inferInstance
  let C_Z : ℝ := (Fintype.card Z : ℝ)⁻¹ ^ Fintype.card P3
  let chiVal : (P3 → AddChar Z ℂ) → (P3 → Bool) → (P3 → Z) → (E3 → Z) → ℝ :=
    fun χ σ α η ↦ ∏ p : P3, if σ p then (χ p (βA α η p)).re else (χ p (βA α η p)).im
  have hW_gram : ∀ (α₀ α₁ : P3 → Z) (η₀ η₁ : E3 → Z),
      (∏ p : P3, W_c (βA α₁ η₁ p - βA α₀ η₀ p)) =
      C_Z * ∑ χ : P3 → AddChar Z ℂ, ∑ σ : P3 → Bool,
        (∏ p : P3, zHatWeight W_c (χ p)) * chiVal χ σ α₁ η₁ * chiVal χ σ α₀ η₀ := by
    intro α₀ α₁ η₀ η₁
    have h1 : ∀ p : P3, W_c (βA α₁ η₁ p - βA α₀ η₀ p) =
        (Fintype.card Z : ℝ)⁻¹ * ∑ c : AddChar Z ℂ × Bool,
          zHatWeight W_c c.1 *
            ((if c.2 then (c.1 (βA α₁ η₁ p)).re else (c.1 (βA α₁ η₁ p)).im) *
             (if c.2 then (c.1 (βA α₀ η₀ p)).re else (c.1 (βA α₀ η₀ p)).im)) := by
      intro p
      rw [zWeight_fourier_expansion hW_even]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum]
    apply congrArg (HMul.hMul _)
    let ePair : (P3 → AddChar Z ℂ × Bool) ≃ (P3 → AddChar Z ℂ) × (P3 → Bool) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    rw [← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [ePair, Equiv.arrowProdEquivProdArrow_symm_apply, chiVal]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
  have hsqW_cont : ∀ α : P3 → Z,
      Continuous (fun U : E3 → G ↦ Real.sqrt (mpSpatialSliceWeight G ι sG sf β_G β_f W_c (U, α))) :=
    fun α ↦ Real.continuous_sqrt.comp (continuous_mpBoltzmann G hsG hsf β_G β_f W_c α)
  exact mpTransfer_gram_posSemidef μU μW
    ((Fintype.card (E3 → Z) : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))
    C_Z (by positivity)
    (fun χ ↦ ∏ p : P3, zHatWeight W_c (χ p))
    (fun χ ↦ Finset.prod_nonneg fun p _ ↦ hW_hat (χ p))
    chiVal
    (fun α₁ η₁ α₀ η₀ ↦ ∏ p : P3, W_c (βA α₁ η₁ p - βA α₀ η₀ p))
    hW_gram
    (fun U α ↦ Φ (U, α)) hΦ
    (fun U α ↦ Real.sqrt (mpSpatialSliceWeight G ι sG sf β_G β_f W_c (U, α))) hsqW_cont
    feat hfeat_cont
    (fun U₀ α₀ U₁ α₁ ↦ mpTransferKernel G ι sG sf β_G β_f W_c (U₀, α₀) (U₁, α₁))
    (fun U₀ U₁ α₀ α₁ ↦ hK_sep (U₀, α₀) (U₁, α₁))

/-! #### Explicit Two-Sided Refusals (Deliverable 2d) -/

/-- **(d1) Wrong-Sign Monopole Coupling (`λ < 0`) Violates Transfer Positivity
    (`wrongSign_monopole_transfer_not_posSemidef`):**
    On the 1-cube `Z_2` transfer matrix `M_λ(a, b) = exp(λ * (-1)^{b - a})`, the odd eigenvector
    `v(0) = 1, v(1) = -1` gives `⟨v, M_λ v⟩ = 4 * sinh λ < 0` whenever `λ < 0`! -/
theorem wrongSign_monopole_transfer_not_posSemidef {lam : ℝ} (hlam : lam < 0) :
    ∃ v : ZMod 2 → ℝ,
      (∑ a : ZMod 2, ∑ b : ZMod 2, v a * mpSoftZ2CubeWeight lam (b - a) * v b) =
        4 * Real.sinh lam ∧
      (∑ a : ZMod 2, ∑ b : ZMod 2, v a * mpSoftZ2CubeWeight lam (b - a) * v b) < 0 := by
  let v : ZMod 2 → ℝ := fun z ↦ if z = 0 then 1 else -1
  have hsum : (∑ a : ZMod 2, ∑ b : ZMod 2, v a * mpSoftZ2CubeWeight lam (b - a) * v b) =
      4 * Real.sinh lam := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp only [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), v, mpSoftZ2CubeWeight]
    have h00 : (0 : ZMod 2) - 0 = 0 := by decide
    have h10 : (1 : ZMod 2) - 0 = 1 := by decide
    have h01 : (0 : ZMod 2) - 1 = 1 := by decide
    have h11 : (1 : ZMod 2) - 1 = 0 := by decide
    have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
    rw [h00, h10, h01, h11]
    simp only [↓reduceIte, h1ne0, mul_one, mul_neg_one, Real.sinh_eq]
    ring
  refine ⟨v, hsum, ?_⟩
  rw [hsum]
  have hlt : Real.exp lam < Real.exp (-lam) := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.sinh_eq]; linarith

/-- **(d2) Unconstrained (`λ = 0`) `Z_2` Monopole Cube Density Is `1/2 > 0`
    (`unconstrained_monopole_density_pos`):**
    Without monopole suppression, exactly half (`32 / 64 = 1/2`) of all `Z_2` cube face sign
    configurations carry a monopole `(∑_{i=0}^5 α_i = 1)`. -/
theorem unconstrained_monopole_density_pos :
    ((Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1)).card : ℝ) /
      (Fintype.card (Fin 6 → ZMod 2) : ℝ) = 1 / 2 ∧
    (0 : ℝ) < ((Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1)).card : ℝ) /
      (Fintype.card (Fin 6 → ZMod 2) : ℝ) := by
  have hcard : (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1)).card = 32 := by
    let e : (Fin 6 → ZMod 2) ≃ (Fin 6 → ZMod 2) := {
      toFun := fun α i ↦ if i = 0 then α 0 + 1 else α i
      invFun := fun α i ↦ if i = 0 then α 0 + 1 else α i
      left_inv := fun α ↦ by
        funext i; by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte]; rw [add_assoc, (by decide : (1 : ZMod 2) + 1 = 0), add_zero]
        · simp [hi]
      right_inv := fun α ↦ by
        funext i; by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte]; rw [add_assoc, (by decide : (1 : ZMod 2) + 1 = 0), add_zero]
        · simp [hi]
    }
    have hsum_e : ∀ α : Fin 6 → ZMod 2, (∑ i : Fin 6, e α i) = (∑ i : Fin 6, α i) + 1 := by
      intro α
      simp only [Fin.sum_univ_six, e, Equiv.coe_fn_mk, ↓reduceIte,
        (by decide : (1 : Fin 6) ≠ 0), (by decide : (2 : Fin 6) ≠ 0),
        (by decide : (3 : Fin 6) ≠ 0), (by decide : (4 : Fin 6) ≠ 0),
        (by decide : (5 : Fin 6) ≠ 0)]
      ring
    have hbij : (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1)).card =
        (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 0)).card := by
      refine Finset.card_bij (fun α _ ↦ e α) ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        rw [hsum_e, hα]; decide
      · intro α₁ _ α₂ _ heq; exact e.injective heq
      · intro β hβ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
        refine ⟨e β, ?_, e.right_inv β⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsum_e, hβ]; decide
    have htot :
        (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1)).card +
        (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 0)).card = 64 := by
      have hd : Disjoint
          (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1))
          (Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 0)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (h1.symm.trans h0)
      have hu : Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 1) ∪
          Finset.univ.filter (fun α : Fin 6 → ZMod 2 ↦ ∑ i : Fin 6, α i = 0) = Finset.univ := by
        ext α
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases (by decide : ∀ z : ZMod 2, z = 1 ∨ z = 0) (∑ i : Fin 6, α i) with h | h
        · exact Or.inl h
        · exact Or.inr h
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card 2]
      norm_num
    omega
  have htot : Fintype.card (Fin 6 → ZMod 2) = 64 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 2]; norm_num
  rw [hcard, htot]
  norm_num

/-- **(d3) Reflection-Asymmetric Positive Weight Violates Site-RP (`asymmetric_weight_violates_siteRP`):**
    On two half-lattice spins `(a, b) ∈ Bool × Bool` with time reflection `Θ(a, b) = (b, a)`, the
    strictly positive asymmetric weight `w(false, true) = 4, w(other) = 1` gives
    `⟨(Θ F) · F⟩_w = -3/7 < 0` for the positive-half observable `F(a, b) = if a then 1 else -1`. -/
theorem asymmetric_weight_violates_siteRP :
    ∃ (w : Bool × Bool → ℝ) (F : Bool × Bool → ℝ),
      (∀ x, 0 < w x) ∧
      (∀ a b₁ b₂, F (a, b₁) = F (a, b₂)) ∧
      (∑ x : Bool × Bool, w x * (F (x.2, x.1) * F x)) / (∑ x : Bool × Bool, w x) = -3 / 7 ∧
      (∑ x : Bool × Bool, w x * (F (x.2, x.1) * F x)) / (∑ x : Bool × Bool, w x) < 0 := by
  let w : Bool × Bool → ℝ := fun x ↦ if x = (false, true) then 4 else 1
  let F : Bool × Bool → ℝ := fun x ↦ if x.1 then 1 else -1
  refine ⟨w, F, ?_, fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro x; dsimp only [w]; split_ifs <;> norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, F]
    norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, F]
    norm_num

end MackPetkovaTransferMatrix

/-! ### 3.5 Open-Cylinder Exact Equivalence (`G = G_tilde/Z` vs `G_tilde`) & Genuine F2 Cocycle-Partition Theorem -/

section OpenCylinderEquivalenceAndF2

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Z : Type*} [AddCommGroup Z] [Fintype Z] [DecidableEq Z]

/-- **(Deliverable 3b — Exact Open-Cylinder Equivalence, `monopoleFree_expect_eq_simplyConnected_on_openCylinder`):**
    On ANY finite open 4D box `B(L)` (in particular `[0, T] × [0, 2N]^3`), because `H^2(B(L); Z) = 0`
    (`box_H2_exact`), EVERY closed 2-cocycle `α ∈ ker d_2` is an exact coboundary `α = d_1(s_2 α)`
    absorbed into a Haar-preserving link-wise center flip `U ↦ ι(s_2 α) U`.
    Consequently, for EVERY continuous `Z`-center-invariant observable `F`, the hard
    monopole-suppressed `G = G_tilde / Z` expectation equals the simply-connected `G_tilde`
    expectation `boxExpect4D` IDENTICALLY! -/
theorem monopoleFree_expect_eq_simplyConnected_on_openCylinder (L : Fin 4 → ℕ)
    {ι : Z → G} (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (hsG_blind : ∀ z u, s_G (ι z * u) = s_G u)
    (β_G β_f : ℝ)
    {F : (BoxLink L → G) → ℝ} (hF : Continuous F)
    (hF_center : ∀ (η : BoxLink L → Z) (U : BoxLink L → G),
      F (boxCenterFlip ι η U) = F U) :
    mpQuotExpect G L ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) F =
      boxExpect4D G (fun u ↦ β_G * s_G u + β_f * s_f u) 1 L F := by
  let s_tot : G → ℝ := fun u ↦ β_G * s_G u + β_f * s_f u
  have hα0_eq : ∀ U : BoxLink L → G,
      mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U 0 =
        boxBoltzmann4D G s_tot 1 U := by
    intro U
    unfold mpBoltzmann boxBoltzmann4D
    have hprod1 : (∏ c : BoxCube L, mpHardCubeWeight (boxD2 L Z (0 : BoxPlaq L → Z) c)) = 1 := by
      refine Finset.prod_eq_one fun c _ ↦ ?_
      simp [mpHardCubeWeight]
    rw [hprod1, mul_one, one_mul]
    congr 1
    simp only [Pi.zero_apply, hι0, inv_one, one_mul, s_tot, Finset.sum_add_distrib,
      Finset.mul_sum]
  -- Key identity: for EVERY α : BoxPlaq L → Z and EVERY continuous Z-invariant observable K:
  -- ∫ mpBoltzmann U α * K U dU = if boxD2 α = 0 then ∫ boxBoltzmann U * K U dU else 0!
  have hint_alpha : ∀ (K : (BoxLink L → G) → ℝ), Continuous K →
      (∀ η U, K (boxCenterFlip ι η U) = K U) →
      ∀ α : BoxPlaq L → Z,
        (∫ U : BoxLink L → G,
            mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α * K U
            ∂(boxHaar4D G L)) =
          if boxD2 L Z α = 0 then
            ∫ U : BoxLink L → G, boxBoltzmann4D G s_tot 1 U * K U ∂(boxHaar4D G L)
          else 0 := by
    intro K hK hK_inv α
    by_cases hcoc : boxD2 L Z α = 0
    · simp only [hcoc, ↓reduceIte]
      have hα_exact : boxD1 L Z (boxHomotopy2 α) = α := box_H2_exact α hcoc
      let η : BoxLink L → Z := boxHomotopy2 α
      have hmp := measurePreserving_boxCenterFlip G (L := L) ι η
      have hcont_g : Continuous (fun V : BoxLink L → G ↦
          mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) V α * K V) :=
        (continuous_mpBoltzmann G hsG hsf β_G β_f _ α).mul hK
      rw [← integral_comp_of_measurePreserving hmp hcont_g.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      have hα_eq : α = 0 + boxD1 L Z η := by rw [zero_add]; exact hα_exact.symm
      rw [hα_eq, mpBoltzmann_center_flip_invariant G hι0 hι_add hι_center hsG_blind,
        hα0_eq, hK_inv η U]
    · simp only [hcoc, ↓reduceIte]
      have hzero : ∀ U : BoxLink L → G,
          mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α * K U = 0 := by
        intro U
        have hex : ∃ c : BoxCube L, boxD2 L Z α c ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hcoc (funext hall)
        obtain ⟨c₀, hc₀⟩ := hex
        have hprod0 : (∏ c : BoxCube L, mpHardCubeWeight (boxD2 L Z α c)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [mpHardCubeWeight, hc₀])
        unfold mpBoltzmann
        rw [hprod0, mul_zero, zero_mul]
      simp_rw [hzero, integral_zero]
  let kerSet := Finset.univ.filter (fun α : BoxPlaq L → Z ↦ boxD2 L Z α = 0)
  have hker_pos : (0 : ℝ) < (kerSet.card : ℝ) := by
    have h0mem : (0 : BoxPlaq L → Z) ∈ kerSet := by
      simp [kerSet]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0mem⟩)
  have hnum :
      (∫ U : BoxLink L → G,
        mpQuotBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U * F U
        ∂(boxHaar4D G L)) =
      (kerSet.card : ℝ) *
        ∫ U : BoxLink L → G, boxBoltzmann4D G s_tot 1 U * F U ∂(boxHaar4D G L) := by
    unfold mpQuotBoltzmann
    have hsum_in : (fun U : BoxLink L → G ↦
        (∑ α : BoxPlaq L → Z, mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α) *
          F U) =
        fun U ↦ ∑ α : BoxPlaq L → Z,
          mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α * F U := by
      funext U; rw [Finset.sum_mul]
    rw [hsum_in, integral_finsetSum Finset.univ
      (f := fun α U ↦ mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α * F U)
      fun α _ ↦ integrable_continuous_boxHaar4D G
        ((continuous_mpBoltzmann G hsG hsf β_G β_f _ α).mul hF)]
    simp_rw [hint_alpha F hF hF_center]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hden :
      mpPartition G L ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) =
      (kerSet.card : ℝ) * boxPartition4D G s_tot 1 L := by
    unfold mpPartition mpQuotBoltzmann boxPartition4D
    rw [integral_finsetSum Finset.univ
      (f := fun α U ↦ mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α)
      fun α _ ↦ integrable_continuous_boxHaar4D G (continuous_mpBoltzmann G hsG hsf β_G β_f _ α)]
    have h1 : ∀ α : BoxPlaq L → Z,
        (∫ U : BoxLink L → G, mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α
          ∂(boxHaar4D G L)) =
        if boxD2 L Z α = 0 then
          ∫ U : BoxLink L → G, boxBoltzmann4D G s_tot 1 U ∂(boxHaar4D G L)
        else 0 := by
      intro α
      have h := hint_alpha (fun _ ↦ (1 : ℝ)) continuous_const (fun _ _ ↦ rfl) α
      simpa only [mul_one] using h
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold mpQuotExpect boxExpect4D
  rw [hnum, hden, mul_div_mul_left _ _ hker_pos.ne']

/-- Explicit central embedding `ZMod 2 → SU2Group` sending `0 ↦ I_2`, `1 ↦ -I_2`. -/
def su2CenterHom (z : ZMod 2) : SU2Group :=
  if z = 0 then 1 else su2DiagI ^ 2

lemma su2CenterHom_zero : su2CenterHom 0 = 1 := rfl

lemma su2CenterHom_add (a b : ZMod 2) : su2CenterHom (a + b) = su2CenterHom a * su2CenterHom b := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) b with rfl | rfl
  · simp [su2CenterHom]
  · simp [su2CenterHom]
  · simp [su2CenterHom]
  · simp only [su2CenterHom, (by decide : (1 : ZMod 2) + 1 = 0), ↓reduceIte,
      (by decide : (1 : ZMod 2) ≠ 0)]
    apply Subtype.ext; apply Subtype.ext
    rw [su2_coe_mul, su2_neg_one_mat]
    simp

lemma su2CenterHom_center (z : ZMod 2) (g : SU2Group) :
    su2CenterHom z * g = g * su2CenterHom z := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) z with rfl | rfl
  · simp [su2CenterHom]
  · simp only [su2CenterHom, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]
    apply Subtype.ext; apply Subtype.ext
    rw [su2_coe_mul, su2_coe_mul, su2_neg_one_mat]
    simp

/-- Deterministic `Z_2` plaquette sign cochain on `BoxPlaq L`: `0` if `su2HalfTrace ≥ 0`, `1` if `< 0`. -/
def su2PlaqSign {L : Fin 4 → ℕ} (U : BoxLink L → SU2Group) (p : BoxPlaq L) : ZMod 2 :=
  if 0 ≤ su2HalfTrace (boxPlaquetteHolonomy U p) then 0 else 1

/-- **Deterministic `SU(2) / SO(3)` Positive-Plaquette Lift Equivalence on the Open Cylinder
    (`su2_openCylinder_monopoleFree_iff_positivePlaq_lift`):**
    For ANY `SU(2)` configuration `U` on `B(L)` with nonzero plaquette traces, `U` is monopole-free
    (`boxD2 L (ZMod 2) (su2PlaqSign U) = 0`) if and only if `U` is `Z_2`-center-flip equivalent to
    an `SU(2)` configuration with strictly positive trace on EVERY plaquette! -/
theorem su2_openCylinder_monopoleFree_iff_positivePlaq_lift (L : Fin 4 → ℕ)
    (U : BoxLink L → SU2Group)
    (hnz : ∀ p : BoxPlaq L, su2HalfTrace (boxPlaquetteHolonomy U p) ≠ 0) :
    boxD2 L (ZMod 2) (su2PlaqSign U) = 0 ↔
      ∃ η : BoxLink L → ZMod 2, ∀ p : BoxPlaq L,
        0 < su2HalfTrace (boxPlaquetteHolonomy (boxCenterFlip su2CenterHom η U) p) := by
  constructor
  · intro hcoc
    refine ⟨boxHomotopy2 (su2PlaqSign U), fun p ↦ ?_⟩
    rw [boxPlaquetteHolonomy_centerFlip su2CenterHom_zero su2CenterHom_add su2CenterHom_center,
      box_H2_exact (su2PlaqSign U) hcoc]
    unfold su2PlaqSign
    split_ifs with hnn
    · rw [su2CenterHom_zero, one_mul]
      exact lt_of_le_of_ne hnn (hnz p).symm
    · have hlt : su2HalfTrace (boxPlaquetteHolonomy U p) < 0 := not_le.mp hnn
      simp only [su2CenterHom, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte]
      rw [su2_halfTrace_neg_mul]
      linarith
  · rintro ⟨η, hpos⟩
    have hsign_eq : su2PlaqSign U = boxD1 L (ZMod 2) η := by
      funext p
      have hp := hpos p
      rw [boxPlaquetteHolonomy_centerFlip su2CenterHom_zero su2CenterHom_add su2CenterHom_center] at hp
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (boxD1 L (ZMod 2) η p) with hd | hd
      · rw [hd, su2CenterHom_zero, one_mul] at hp
        simp [su2PlaqSign, hp.le, hd]
      · rw [hd] at hp ⊢
        simp only [su2CenterHom, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte] at hp
        rw [su2_halfTrace_neg_mul] at hp
        have hneg : ¬ (0 ≤ su2HalfTrace (boxPlaquetteHolonomy U p)) := by linarith
        simp [su2PlaqSign, hneg]
    rw [hsign_eq, boxD2_comp_boxD1]

/-- **Genuine Cocycle-Class Partition Function on `BoxH2 L Z` (Addressing Audit F2):**
    Partitions the ACTUAL open-cylinder Mack-Petkova Haar partition function over cohomology classes
    `q : BoxH2 L Z = ker d_2 / im d_1`, with zero free parameters. -/
def boxCocycleClassPartition (L : Fin 4 → ℕ) (ι : Z → G) (s_G s_f : G → ℝ) (β_G β_f : ℝ)
    [DecidableEq (BoxH2 L Z)] (q : BoxH2 L Z) : ℝ :=
  ∑ α : BoxPlaq L → Z,
    if h : boxD2 L Z α = 0 then
      if QuotientAddGroup.mk'
          (AddSubgroup.comap (boxD2 L Z).ker.subtype (boxD1 L Z).range) ⟨α, h⟩ = q then
        ∫ U : BoxLink L → G,
          mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α ∂(boxHaar4D G L)
      else 0
    else 0

/-- The cohomology-class partition weights sum identically to the full open-cylinder hard
    monopole-suppressed partition function `mpPartition`. -/
theorem boxCocycleClassPartition_sum (L : Fin 4 → ℕ) (ι : Z → G)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ)
    [Fintype (BoxH2 L Z)] [DecidableEq (BoxH2 L Z)] :
    (∑ q : BoxH2 L Z, boxCocycleClassPartition G L ι s_G s_f β_G β_f q) =
      mpPartition G L ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) := by
  unfold boxCocycleClassPartition mpPartition mpQuotBoltzmann
  rw [Finset.sum_comm]
  rw [integral_finsetSum Finset.univ
    (f := fun α U ↦ mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α)
    fun α _ ↦ integrable_continuous_boxHaar4D G (continuous_mpBoltzmann G hsG hsf β_G β_f _ α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : boxD2 L Z α = 0
  · simp only [h, ↓reduceDIte, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
    have hex : ∃ c : BoxCube L, boxD2 L Z α c ≠ 0 := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨c₀, hc₀⟩ := hex
    have h0 : ∀ U : BoxLink L → G,
        mpBoltzmann G ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) U α = 0 := fun U ↦ by
      unfold mpBoltzmann
      rw [Finset.prod_eq_zero (Finset.mem_univ c₀) (by simp [mpHardCubeWeight, hc₀]), mul_zero]
    simp_rw [h0, integral_zero]

/-- **Genuine Open-Cylinder `H^2` Cocycle-Partition Flux Entropy = 0 (Addressing Audit F2):**
    For the ACTUAL Haar-integral cocycle-class partition function `boxCocycleClassPartition` on
    `BoxLink L → G`, the `0`-class weight equals the full positive `mpPartition > 0` and
    `SectorPurity.fluxEntropy (boxCocycleClassPartition ...) = 0`, `collision = 1`.
    (Law-51 / F2 candid distinction: on the periodic torus, `ColdBoxCompanionSpecs4D.fluxEntropy_of_blind`
    shows that electric centre-twist `fluxEntropy` is ALREADY `0` for any centre-blind carrier while
    magnetic `TorusH2 N Z` classes (`|TorusH2| ≥ |Z|^6`) remain nontrivial.) -/
theorem boxCocycleClassPartition_fluxEntropy_zero (L : Fin 4 → ℕ) (ι : Z → G)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ)
    [Fintype (BoxH2 L Z)] [DecidableEq (BoxH2 L Z)] :
    0 < boxCocycleClassPartition G L ι s_G s_f β_G β_f 0 ∧
    boxCocycleClassPartition G L ι s_G s_f β_G β_f 0 =
      mpPartition G L ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) ∧
    fluxEntropy (boxCocycleClassPartition G L ι s_G s_f β_G β_f) = 0 ∧
    collision (boxCocycleClassPartition G L ι s_G s_f β_G β_f) = 1 := by
  have : Subsingleton (BoxH2 L Z) := box_H2_subsingleton L Z
  have hconc : ∀ q : BoxH2 L Z, q ≠ 0 → boxCocycleClassPartition G L ι s_G s_f β_G β_f q = 0 :=
    fun q hq ↦ absurd (Subsingleton.elim q 0) hq
  have hsum := boxCocycleClassPartition_sum G L ι hsG hsf β_G β_f
  have heq0 : boxCocycleClassPartition G L ι s_G s_f β_G β_f 0 =
      mpPartition G L ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z)) := by
    rw [← hsum]
    symm
    exact Finset.sum_eq_single (0 : BoxH2 L Z) (fun q _ hq ↦ hconc q hq)
      (fun h0 ↦ absurd (Finset.mem_univ 0) h0)
  have hpos0 : 0 < boxCocycleClassPartition G L ι s_G s_f β_G β_f 0 := by
    rw [heq0]
    exact mpPartition_pos G hsG hsf β_G β_f mpHardCubeWeight_nonneg
      (by simp [mpHardCubeWeight]) ι L
  exact ⟨hpos0, heq0, fluxEntropy_of_concentrated hconc hpos0, collision_of_concentrated hconc hpos0⟩

end OpenCylinderEquivalenceAndF2

/-! ### 3.6 Audit F3: Exact Free-End vs Periodic-Time Sign Laws AND Periodic-Time / Open-Space
    Cylinder `S^1_{N_0} × [0, M_1] × [0, M_2] × [0, M_3]` Having `H^2 = 0` (`H^1 ≠ 0`) -/

section FreeEndSignsAndPeriodicTimeCylinder

/-- **F3a — Free-End First Difference Is NON-POSITIVE (`freeEnd_first_diff_nonpos`):**
    For a free-end partition function `Z_free(T) = ∑ i, w_i λ_i^T` (`w_i ≥ 0, λ_i ≥ 0`) with
    boundary norm `∑ i, w_i ≤ 1` (e.g. `Z_free(T) = ⟨b, T^T b⟩` with `‖b‖ ≤ 1`), Cauchy-Schwarz
    forces `Z_free(T)^2 ≤ Z_free(2T)`, hence `2 log Z_free(T) - log Z_free(2T) ≤ 0` (the OPPOSITE
    sign from the periodic trace defect!). -/
theorem freeEnd_first_diff_nonpos {ι : Type*} [Fintype ι] (w lam : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hlam : ∀ i, 0 ≤ lam i) (hw_le1 : ∑ i, w i ≤ 1)
    (T : ℕ) (hZpos : 0 < ∑ i, w i * lam i ^ T) :
    (∑ i, w i * lam i ^ T) ^ 2 ≤ ∑ i, w i * lam i ^ (2 * T) ∧
    2 * Real.log (∑ i, w i * lam i ^ T) - Real.log (∑ i, w i * lam i ^ (2 * T)) ≤ 0 := by
  have hcs : (∑ i, w i * lam i ^ T) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * lam i ^ (2 * T)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * lam i ^ T)
    have hlhs : (∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * lam i ^ T)) =
        ∑ i : ι, w i * lam i ^ T := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    have hr1 : (∑ i : ι, Real.sqrt (w i) ^ 2) = ∑ i : ι, w i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw i)
    have hr2 : (∑ i : ι, (Real.sqrt (w i) * lam i ^ T) ^ 2) = ∑ i : ι, w i * lam i ^ (2 * T) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw i), ← pow_mul, mul_comm T 2]
    rw [hlhs, hr1, hr2] at h
    exact h
  have hZ2_nn : 0 ≤ ∑ i, w i * lam i ^ (2 * T) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (pow_nonneg (hlam i) _)
  have hle : (∑ i, w i * lam i ^ T) ^ 2 ≤ ∑ i, w i * lam i ^ (2 * T) :=
    le_trans hcs (by nlinarith)
  have hZ2_pos : 0 < ∑ i, w i * lam i ^ (2 * T) := lt_of_lt_of_le (sq_pos_of_pos hZpos) hle
  refine ⟨hle, ?_⟩
  have hlog : Real.log ((∑ i, w i * lam i ^ T) ^ 2) ≤ Real.log (∑ i, w i * lam i ^ (2 * T)) :=
    Real.log_le_log (sq_pos_of_pos hZpos) hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **F3b — Free-End SECOND Difference Is NON-NEGATIVE (`freeEnd_second_diff_nonneg`):**
    The reflection-positive, non-negative quantity for free ends is log-convexity (second
    difference): `Z_free(2T)^2 ≤ Z_free(T) Z_free(3T)`, hence
    `0 ≤ log Z_free(T) + log Z_free(3T) - 2 log Z_free(2T)` for ALL `T` (without any boundary
    normalization assumption on `∑ w_i`)! -/
theorem freeEnd_second_diff_nonneg {ι : Type*} [Fintype ι] (w lam : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hlam : ∀ i, 0 ≤ lam i) (T : ℕ)
    (hZ1 : 0 < ∑ i, w i * lam i ^ T) (hZ2 : 0 < ∑ i, w i * lam i ^ (2 * T))
    (hZ3 : 0 < ∑ i, w i * lam i ^ (3 * T)) :
    (∑ i, w i * lam i ^ (2 * T)) ^ 2 ≤
      (∑ i, w i * lam i ^ T) * (∑ i, w i * lam i ^ (3 * T)) ∧
    0 ≤ Real.log (∑ i, w i * lam i ^ T) + Real.log (∑ i, w i * lam i ^ (3 * T)) -
      2 * Real.log (∑ i, w i * lam i ^ (2 * T)) := by
  have hcs : (∑ i, w i * lam i ^ (2 * T)) ^ 2 ≤
      (∑ i, w i * lam i ^ T) * (∑ i, w i * lam i ^ (3 * T)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i ↦ Real.sqrt (w i * lam i ^ T)) (fun i ↦ Real.sqrt (w i * lam i ^ (3 * T)))
    have hlhs : (∑ i : ι, Real.sqrt (w i * lam i ^ T) * Real.sqrt (w i * lam i ^ (3 * T))) =
        ∑ i : ι, w i * lam i ^ (2 * T) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.sqrt_mul (mul_nonneg (hw i) (pow_nonneg (hlam i) _))]
      have hsq : (w i * lam i ^ T) * (w i * lam i ^ (3 * T)) = (w i * lam i ^ (2 * T)) ^ 2 := by
        have hp : lam i ^ T * lam i ^ (3 * T) = (lam i ^ (2 * T)) ^ 2 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        calc (w i * lam i ^ T) * (w i * lam i ^ (3 * T))
            = w i ^ 2 * (lam i ^ T * lam i ^ (3 * T)) := by ring
          _ = w i ^ 2 * (lam i ^ (2 * T)) ^ 2 := by rw [hp]
          _ = (w i * lam i ^ (2 * T)) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (hw i) (pow_nonneg (hlam i) _))]
    have hr1 : (∑ i : ι, Real.sqrt (w i * lam i ^ T) ^ 2) = ∑ i : ι, w i * lam i ^ T :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hw i) (pow_nonneg (hlam i) _))
    have hr2 : (∑ i : ι, Real.sqrt (w i * lam i ^ (3 * T)) ^ 2) = ∑ i : ι, w i * lam i ^ (3 * T) :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hw i) (pow_nonneg (hlam i) _))
    rw [hlhs, hr1, hr2] at h
    exact h
  refine ⟨hcs, ?_⟩
  have hlog : Real.log ((∑ i, w i * lam i ^ (2 * T)) ^ 2) ≤
      Real.log ((∑ i, w i * lam i ^ T) * (∑ i, w i * lam i ^ (3 * T))) :=
    Real.log_le_log (sq_pos_of_pos hZ2) hcs
  rw [Real.log_pow, Real.log_mul hZ1.ne' hZ3.ne'] at hlog
  push_cast at hlog
  linarith

/-- **F3c — Periodic-Time Cyclic Trace First Difference Is NON-NEGATIVE (`periodicTrace_first_diff_nonneg`):**
    In contrast to free temporal ends, a periodic-time trace `Z_per(T) = ∑ i, λ_i^T` (`λ_i ≥ 0`)
    satisfies `Z_per(2T) ≤ Z_per(T)^2`, hence `0 ≤ 2 log Z_per(T) - log Z_per(2T)`. -/
theorem periodicTrace_first_diff_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (T : ℕ) (hZ2 : 0 < ∑ i, lam i ^ (2 * T)) :
    (∑ i, lam i ^ (2 * T)) ≤ (∑ i, lam i ^ T) ^ 2 ∧
    0 ≤ 2 * Real.log (∑ i, lam i ^ T) - Real.log (∑ i, lam i ^ (2 * T)) := by
  have hle : (∑ i, lam i ^ (2 * T)) ≤ (∑ i, lam i ^ T) ^ 2 := by
    have hsq : ∀ i : ι, lam i ^ (2 * T) = (lam i ^ T) ^ 2 := fun i ↦ by
      rw [← pow_mul, mul_comm T 2]
    simp_rw [hsq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ pow_nonneg (hlam i) T
  have hZ1_pos : 0 < ∑ i, lam i ^ T := by
    have hnn : 0 ≤ ∑ i, lam i ^ T := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hlam i) T
    by_contra hle0
    have hz : ∑ i, lam i ^ T = 0 := le_antisymm (not_lt.mp hle0) hnn
    rw [hz, zero_pow two_ne_zero] at hle
    linarith
  refine ⟨hle, ?_⟩
  have hlog : Real.log (∑ i, lam i ^ (2 * T)) ≤ Real.log ((∑ i, lam i ^ T) ^ 2) :=
    Real.log_le_log hZ2 hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-! #### Periodic-Time / Open-Space Cylinder `S^1_{N_0} × [0, M_1] × [0, M_2] × [0, M_3]` Has `H^2 = 0` AND `H^1 ≠ 0` -/

/-- 1-cochains on the periodic-time / open-space cylinder `S^1_{N_0} × B^3(Ms)`:
    timelike links `(t, x)` + spatial links `(t, e)` where `B^3(Ms) = BoxSite (spatialBoxDims Ms)`. -/
abbrev Cyl1Cochain (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) : Type _ :=
  (ZMod N₀ → BoxSite (spatialBoxDims Ms) → Z) × (ZMod N₀ → BoxLink (spatialBoxDims Ms) → Z)

/-- 2-cochains on `S^1_{N_0} × B^3(Ms)`: timelike plaquettes `(t, e)` + spatial plaquettes `(t, p)`. -/
abbrev Cyl2Cochain (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) : Type _ :=
  (ZMod N₀ → BoxLink (spatialBoxDims Ms) → Z) × (ZMod N₀ → BoxPlaq (spatialBoxDims Ms) → Z)

/-- 3-cochains on `S^1_{N_0} × B^3(Ms)`: timelike 3-cubes `(t, p)` + spatial 3-cubes `(t, c)`. -/
abbrev Cyl3Cochain (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) : Type _ :=
  (ZMod N₀ → BoxPlaq (spatialBoxDims Ms) → Z) × (ZMod N₀ → BoxCube (spatialBoxDims Ms) → Z)

/-- 0-coboundary `d_0^{cyl} : C^0(S^1 × B^3; Z) →+ C^1(S^1 × B^3; Z)`. -/
def cylD0 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] :
    (ZMod N₀ → BoxSite (spatialBoxDims Ms) → Z) →+ Cyl1Cochain N₀ Ms Z where
  toFun f := (fun t x ↦ f (t + 1) x - f t x, fun t ↦ boxD0 (spatialBoxDims Ms) Z (f t))
  map_zero' := by ext <;> simp
  map_add' f₁ f₂ := by
    refine Prod.ext ?_ ?_
    · funext t x; simp only [Prod.fst_add, Pi.add_apply]; abel
    · funext t e; simp only [Prod.snd_add, Pi.add_apply, map_add]

/-- 1-coboundary `d_1^{cyl} : C^1(S^1 × B^3; Z) →+ C^2(S^1 × B^3; Z)`. -/
def cylD1 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] :
    Cyl1Cochain N₀ Ms Z →+ Cyl2Cochain N₀ Ms Z where
  toFun ω :=
    (fun t e ↦ (ω.2 (t + 1) e - ω.2 t e) - boxD0 (spatialBoxDims Ms) Z (ω.1 t) e,
     fun t ↦ boxD1 (spatialBoxDims Ms) Z (ω.2 t))
  map_zero' := by ext <;> simp
  map_add' ω₁ ω₂ := by
    refine Prod.ext ?_ ?_
    · funext t e; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
    · funext t p; simp only [Prod.snd_add, Pi.add_apply, map_add]

/-- 2-coboundary `d_2^{cyl} : C^2(S^1 × B^3; Z) →+ C^3(S^1 × B^3; Z)`. -/
def cylD2 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] :
    Cyl2Cochain N₀ Ms Z →+ Cyl3Cochain N₀ Ms Z where
  toFun α :=
    (fun t p ↦ (α.2 (t + 1) p - α.2 t p) - boxD1 (spatialBoxDims Ms) Z (α.1 t) p,
     fun t ↦ boxD2 (spatialBoxDims Ms) Z (α.2 t))
  map_zero' := by ext <;> simp
  map_add' α₁ α₂ := by
    refine Prod.ext ?_ ?_
    · funext t p; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
    · funext t c; simp only [Prod.snd_add, Pi.add_apply, map_add]

/-- Complex identity `d_1^{cyl} ∘ d_0^{cyl} = 0` on `S^1_{N_0} × B^3(Ms)`. -/
theorem cylD1_comp_cylD0 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z]
    (f : ZMod N₀ → BoxSite (spatialBoxDims Ms) → Z) :
    cylD1 N₀ Ms Z (cylD0 N₀ Ms Z f) = 0 := by
  refine Prod.ext ?_ ?_
  · funext t e
    change (boxD0 (spatialBoxDims Ms) Z (f (t + 1)) e - boxD0 (spatialBoxDims Ms) Z (f t) e) -
      boxD0 (spatialBoxDims Ms) Z (fun x ↦ f (t + 1) x - f t x) e = 0
    simp only [boxD0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; abel
  · funext t p
    change boxD1 (spatialBoxDims Ms) Z (boxD0 (spatialBoxDims Ms) Z (f t)) p = 0
    rw [boxD1_comp_boxD0]; rfl

/-- Complex identity `d_2^{cyl} ∘ d_1^{cyl} = 0` on `S^1_{N_0} × B^3(Ms)`. -/
theorem cylD2_comp_cylD1 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z]
    (ω : Cyl1Cochain N₀ Ms Z) :
    cylD2 N₀ Ms Z (cylD1 N₀ Ms Z ω) = 0 := by
  refine Prod.ext ?_ ?_
  · funext t p
    change (boxD1 (spatialBoxDims Ms) Z (ω.2 (t + 1)) p -
        boxD1 (spatialBoxDims Ms) Z (ω.2 t) p) -
      boxD1 (spatialBoxDims Ms) Z
        (fun e ↦ (ω.2 (t + 1) e - ω.2 t e) - boxD0 (spatialBoxDims Ms) Z (ω.1 t) e) p = 0
    have hsub : (fun e ↦ (ω.2 (t + 1) e - ω.2 t e) - boxD0 (spatialBoxDims Ms) Z (ω.1 t) e) =
        (ω.2 (t + 1) - ω.2 t) - boxD0 (spatialBoxDims Ms) Z (ω.1 t) := rfl
    rw [hsub, map_sub, map_sub, boxD1_comp_boxD0]
    simp only [Pi.sub_apply, Pi.zero_apply]
    abel
  · funext t c
    change boxD2 (spatialBoxDims Ms) Z (boxD1 (spatialBoxDims Ms) Z (ω.2 t)) c = 0
    rw [boxD2_comp_boxD1]; rfl

/-- First cohomology group `H^1(S^1_{N_0} × B^3(Ms); Z)`. -/
abbrev CylH1 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] : Type _ :=
  (cylD1 N₀ Ms Z).ker ⧸
    AddSubgroup.comap (cylD1 N₀ Ms Z).ker.subtype (cylD0 N₀ Ms Z).range

/-- Second cohomology group `H^2(S^1_{N_0} × B^3(Ms); Z)`. -/
abbrev CylH2 (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] : Type _ :=
  (cylD2 N₀ Ms Z).ker ⧸
    AddSubgroup.comap (cylD2 N₀ Ms Z).ker.subtype (cylD1 N₀ Ms Z).range

/-- **F3d — Periodic-Time / Open-Space Cylinder STILL Has Exact `H^2 = 0` (`cyl_H2_exact`):**
    On `S^1_{N_0} × [0, M_1] × [0, M_2] × [0, M_3]` (where time is PERIODIC so the transfer
    partition function IS a cyclic trace `Z(T) = Tr(T^T)` with `2 log Z(T) - log Z(2T) ≥ 0`,
    while space is an open 3-box), EVERY 2-cocycle `α ∈ ker d_2^{cyl}` is STILL an exact
    coboundary `α = d_1^{cyl} ω` via the spatial box homotopy `boxHomotopy1`, `boxHomotopy2`! -/
theorem cyl_H2_exact (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z]
    (α : Cyl2Cochain N₀ Ms Z) (hα : cylD2 N₀ Ms Z α = 0) :
    ∃ ω : Cyl1Cochain N₀ Ms Z, cylD1 N₀ Ms Z ω = α := by
  let L3 := spatialBoxDims Ms
  have hsp_coc : ∀ t : ZMod N₀, boxD2 L3 Z (α.2 t) = 0 := fun t ↦
    congrFun (congrArg Prod.snd hα) t
  have htl_coc : ∀ t : ZMod N₀, ∀ p : BoxPlaq L3,
      (α.2 (t + 1) p - α.2 t p) - boxD1 L3 Z (α.1 t) p = 0 := fun t p ↦
    congrFun (congrFun (congrArg Prod.fst hα) t) p
  -- Step 1: contract spatial slices using box_H2_exact
  let ω_sp : ZMod N₀ → BoxLink L3 → Z := fun t ↦ boxHomotopy2 (α.2 t)
  have hω_sp : ∀ t : ZMod N₀, boxD1 L3 Z (ω_sp t) = α.2 t := fun t ↦
    box_H2_exact (α.2 t) (hsp_coc t)
  -- Step 2: form residual spatial 1-cochain β t = (ω_sp (t+1) - ω_sp t) - α.1 t ∈ ker d_1^{3D}
  let β : ZMod N₀ → BoxLink L3 → Z := fun t e ↦ (ω_sp (t + 1) e - ω_sp t e) - α.1 t e
  have hβ_coc : ∀ t : ZMod N₀, boxD1 L3 Z (β t) = 0 := by
    intro t
    have hfun : β t = (ω_sp (t + 1) - ω_sp t) - α.1 t := rfl
    rw [hfun, map_sub, map_sub, hω_sp (t + 1), hω_sp t]
    funext p
    exact htl_coc t p
  -- Step 3: contract β t using box_H1_exact
  let ω_tl : ZMod N₀ → BoxSite L3 → Z := fun t ↦ boxHomotopy1 (β t)
  have hω_tl : ∀ t : ZMod N₀, boxD0 L3 Z (ω_tl t) = β t := fun t ↦
    box_H1_exact (β t) (hβ_coc t)
  refine ⟨(ω_tl, ω_sp), Prod.ext ?_ ?_⟩
  · funext t e
    change (ω_sp (t + 1) e - ω_sp t e) - boxD0 L3 Z (ω_tl t) e = α.1 t e
    rw [hω_tl t]
    dsimp only [β]
    abel
  · funext t
    exact hω_sp t

/-- `H^2(S^1_{N_0} × [0, M_1] × [0, M_2] × [0, M_3]; Z) = 0` (`Subsingleton`). -/
theorem cyl_H2_subsingleton (N₀ : ℕ) (Ms : Fin 3 → ℕ) (Z : Type*) [AddCommGroup Z] :
    Subsingleton (CylH2 N₀ Ms Z) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with | H a =>
  induction y using QuotientAddGroup.induction_on with | H b =>
  have hsub : ∀ c : (cylD2 N₀ Ms Z).ker,
      c ∈ AddSubgroup.comap (cylD2 N₀ Ms Z).ker.subtype (cylD1 N₀ Ms Z).range := by
    intro c
    exact cyl_H2_exact N₀ Ms Z c.1 c.2
  rw [QuotientAddGroup.eq]
  exact hsub (-a + b)

/-- **Two-Sided Contrast on `S^1_{N_0} × B^3(Ms)`:** While `H^2 = 0`, `H^1(S^1_{N_0} × B^3(Ms); Z)`
    is NONTRIVIAL whenever `N₀ > 0` and `Nontrivial Z` (witnessed by the Polyakov-loop 1-cocycle)! -/
theorem cyl_H1_nontrivial (N₀ : ℕ) [NeZero N₀] (Ms : Fin 3 → ℕ) (Z : Type*)
    [AddCommGroup Z] [Nontrivial Z] :
    ¬ Subsingleton (CylH1 N₀ Ms Z) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  let L3 := spatialBoxDims Ms
  let ω : Cyl1Cochain N₀ Ms Z := (fun t _ ↦ if t = 0 then z else 0, fun _ _ ↦ 0)
  have hω_coc : cylD1 N₀ Ms Z ω = 0 := by
    refine Prod.ext ?_ ?_
    · funext t e
      change ((0 : Z) - 0) - boxD0 L3 Z (fun _ ↦ if t = 0 then z else 0) e = 0
      simp [boxD0]
    · funext t p
      change boxD1 L3 Z 0 p = 0
      simp
  have hnot_cob : ω ∉ (cylD0 N₀ Ms Z).range := by
    rintro ⟨f, hf⟩
    have hpoly : ∀ t : ZMod N₀, f (t + 1) (boxOrigin L3) - f t (boxOrigin L3) =
        if t = 0 then z else 0 := fun t ↦
      congrFun (congrFun (congrArg Prod.fst hf) t) (boxOrigin L3)
    have hsum_zero : (∑ t : ZMod N₀, (f (t + 1) (boxOrigin L3) - f t (boxOrigin L3))) = 0 := by
      have hshift : (∑ t : ZMod N₀, f (t + 1) (boxOrigin L3)) =
          ∑ t : ZMod N₀, f t (boxOrigin L3) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod N₀)) (fun t ↦ f t (boxOrigin L3))
      rw [Finset.sum_sub_distrib, hshift, sub_self]
    have hsum_z : (∑ t : ZMod N₀, (if t = 0 then z else 0)) = z := by
      simp
    have hEq : (∑ t : ZMod N₀, (f (t + 1) (boxOrigin L3) - f t (boxOrigin L3))) =
        ∑ t : ZMod N₀, (if t = 0 then z else 0) :=
      Finset.sum_congr rfl fun t _ ↦ hpoly t
    rw [hsum_zero, hsum_z] at hEq
    exact hz hEq.symm
  intro hsub
  let q : CylH1 N₀ Ms Z := QuotientAddGroup.mk ⟨ω, hω_coc⟩
  have hq0 : q = 0 := Subsingleton.elim q 0
  have hmem : (⟨ω, hω_coc⟩ : (cylD1 N₀ Ms Z).ker) ∈
      AddSubgroup.comap (cylD1 N₀ Ms Z).ker.subtype (cylD0 N₀ Ms Z).range := by
    rwa [QuotientAddGroup.eq_zero_iff] at hq0
  exact hnot_cob hmem

end FreeEndSignsAndPeriodicTimeCylinder

end MackPetkovaOpenCylinder

/-! ## Section 4. Audit Finding F4: Volume-Uniform Periodic-Torus `SO(3)` Monopole-Cube Peierls Bound

We prove an unconditional, volume-uniform exponential suppression (Peierls) bound for
`Z_2`-monopole 3-cubes on the ACTUAL periodic 4D lattice torus `Site4D N` (with dyadic sides
`N μ = 2 ^ k μ`, `∀ μ, 1 ≤ k μ`) under the `SU(2)/SO(3)` adjoint Wilson measure `ymExpect4D`,
using 4D chessboard site reflection positivity (`ymExpect4D_site_reflection_positive`,
`ymExpect4D_perm_axes`, `ymExpect4D_shift0Conf`) and Section 1's exact monopole minimum
`so3_monopole_cube_lower_bound` and `S^3` geodesic triangle inequality `su2_angle_mul_le`.
-/

section PeriodicTorusMonopolePeierls

open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D

/-- Unit-normalized `SO(3)` adjoint plaquette weight `s(u) = -su2AdjointPlaqAction u = (1/2 Re Tr_2 u)^2 - 1`
    for the periodic-torus Wilson action `wilsonAction4D s β U = β ∑_p s(U_p)`. -/
def su2AdjWeightNorm (u : SU2Group) : ℝ := -su2AdjointPlaqAction u

/-- Standard Wilson `SO(3)` adjoint plaquette weight `s(u) = -su2WilsonAdjPlaqAction u = (4/3) su2AdjWeightNorm u`. -/
def su2AdjWeightWilson (u : SU2Group) : ℝ := -su2WilsonAdjPlaqAction u

lemma continuous_su2HalfTrace : Continuous su2HalfTrace := by
  have hfun : su2HalfTrace = fun g : SU2Group ↦
      (((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re +
        ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re) / 2 := by
    funext g
    unfold su2HalfTrace
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]
  rw [hfun]
  have hmat : Continuous (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have h00 : Continuous (fun g : SU2Group ↦ ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hmat))
  have h11 : Continuous (fun g : SU2Group ↦ ((g.1.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re) :=
    Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 1).comp hmat))
  exact (h00.add h11).div_const 2

lemma continuous_su2Angle : Continuous su2Angle :=
  Real.continuous_arccos.comp continuous_su2HalfTrace

lemma continuous_su2AdjointPlaqAction : Continuous su2AdjointPlaqAction :=
  continuous_const.sub (continuous_su2HalfTrace.pow 2)

lemma continuous_su2AdjWeightNorm : Continuous su2AdjWeightNorm :=
  continuous_su2AdjointPlaqAction.neg

lemma continuous_su2AdjWeightWilson : Continuous su2AdjWeightWilson := by
  have hfun : su2AdjWeightWilson = fun u : SU2Group ↦ (4 / 3 : ℝ) * su2AdjWeightNorm u := by
    funext u; unfold su2AdjWeightWilson su2AdjWeightNorm; rw [su2WilsonAdjPlaqAction_eq]; ring
  rw [hfun]
  exact continuous_const.mul continuous_su2AdjWeightNorm

lemma su2AdjointPlaqAction_nonneg (u : SU2Group) : 0 ≤ su2AdjointPlaqAction u := by
  rw [← su2_sin_sq_angle u]; exact sq_nonneg _

lemma su2AdjointPlaqAction_conj (g u : SU2Group) :
    su2AdjointPlaqAction (g * u * g⁻¹) = su2AdjointPlaqAction u := by
  unfold su2AdjointPlaqAction; rw [su2_halfTrace_conj]

lemma su2AdjointPlaqAction_inv (u : SU2Group) :
    su2AdjointPlaqAction u⁻¹ = su2AdjointPlaqAction u := by
  unfold su2AdjointPlaqAction; rw [su2_halfTrace_inv]

lemma su2AdjWeightNorm_conj (g u : SU2Group) :
    su2AdjWeightNorm (g * u * g⁻¹) = su2AdjWeightNorm u := by
  unfold su2AdjWeightNorm; rw [su2AdjointPlaqAction_conj]

lemma su2AdjWeightNorm_inv (u : SU2Group) :
    su2AdjWeightNorm u⁻¹ = su2AdjWeightNorm u := by
  unfold su2AdjWeightNorm; rw [su2AdjointPlaqAction_inv]

lemma su2HalfTrace_one : su2HalfTrace 1 = 1 := by
  unfold su2HalfTrace
  have h1 : ((1 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := su2_coe_one
  rw [h1]
  simp [Matrix.trace, Matrix.diag]

lemma su2Angle_one : su2Angle 1 = 0 := by
  unfold su2Angle; rw [su2HalfTrace_one, Real.arccos_one]

lemma su2Angle_inv (u : SU2Group) : su2Angle u⁻¹ = su2Angle u := by
  unfold su2Angle; rw [su2_halfTrace_inv]

lemma su2Angle_nonneg (u : SU2Group) : 0 ≤ su2Angle u :=
  Real.arccos_nonneg _

lemma su2AdjointPlaqAction_le_sq_angle (u : SU2Group) :
    su2AdjointPlaqAction u ≤ su2Angle u ^ 2 := by
  rw [← su2_sin_sq_angle u]
  have h1 : |Real.sin (su2Angle u)| ≤ |su2Angle u| := Real.abs_sin_le_abs
  have h2 : |Real.sin (su2Angle u)| ^ 2 ≤ |su2Angle u| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  simpa [sq_abs] using h2

/-- Extract the 12-edge 3D spatial cube in axes `(0, 1, 2)` based at `x₀ : Site4D N` (fixed `x₀ 3`). -/
def torusCube3DConfig {N : Fin 4 → ℕ} {G : Type*} (U : Link4D N → G) (x₀ : Site4D N) :
    Cube3DConfig G where
  x00 := U (x₀, 0)
  x10 := U (shiftSite4D x₀ 1, 0)
  x01 := U (shiftSite4D x₀ 2, 0)
  x11 := U (shiftSite4D (shiftSite4D x₀ 1) 2, 0)
  y00 := U (x₀, 1)
  y10 := U (shiftSite4D x₀ 0, 1)
  y01 := U (shiftSite4D x₀ 2, 1)
  y11 := U (shiftSite4D (shiftSite4D x₀ 0) 2, 1)
  z00 := U (x₀, 2)
  z10 := U (shiftSite4D x₀ 0, 2)
  z01 := U (shiftSite4D x₀ 1, 2)
  z11 := U (shiftSite4D (shiftSite4D x₀ 0) 1, 2)

/-- Unit-normalized 6-plaquette `SO(3)` action of the `(0,1,2)` 3-cube at base site `x₀` on `Site4D N`. -/
def torusCubeNormAction {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (x₀ : Site4D N) : ℝ :=
  cube3DNormAction (torusCube3DConfig U x₀)

/-- Weak `Z_2`-monopole predicate on the `(0,1,2)` 3-cube at base site `x₀` on `Site4D N`. -/
def IsTorusZ2MonopoleCube {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (x₀ : Site4D N) : Prop :=
  IsWeakZ2MonopoleCube (torusCube3DConfig U x₀)

/-- Strict `Z_2`-monopole predicate (all 6 face half-traces nonzero, product of signs `-1`). -/
def IsTorusStrictZ2MonopoleCube {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (x₀ : Site4D N) : Prop :=
  IsStrictZ2MonopoleCube (torusCube3DConfig U x₀)

private lemma shiftSite4D_comm {N : Fin 4 → ℕ} (x : Site4D N) (a b : Fin 4) :
    shiftSite4D (shiftSite4D x a) b = shiftSite4D (shiftSite4D x b) a := by
  funext μ
  by_cases ha : μ = a <;> by_cases hb : μ = b
  · subst ha; subst hb; simp [shiftSite4D]
  · subst ha; simp [shiftSite4D, hb]
  · subst hb; simp [shiftSite4D, ha]
  · simp [shiftSite4D, ha, hb]

lemma torusCube3DConfig_faces {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x₀ : Site4D N) :
    cube3DFace (torusCube3DConfig U x₀) 0 = plaquetteHolonomy4D U (x₀, ⟨(0, 1), by decide⟩) ∧
    cube3DFace (torusCube3DConfig U x₀) 1 =
      plaquetteHolonomy4D U (shiftSite4D x₀ 1, ⟨(0, 2), by decide⟩) ∧
    cube3DFace (torusCube3DConfig U x₀) 2 = plaquetteHolonomy4D U (x₀, ⟨(1, 2), by decide⟩) ∧
    cube3DFace (torusCube3DConfig U x₀) 3 =
      plaquetteHolonomy4D U (shiftSite4D x₀ 2, ⟨(0, 1), by decide⟩) ∧
    cube3DFace (torusCube3DConfig U x₀) 4 = plaquetteHolonomy4D U (x₀, ⟨(0, 2), by decide⟩) ∧
    cube3DFace (torusCube3DConfig U x₀) 5 =
      plaquetteHolonomy4D U (shiftSite4D x₀ 0, ⟨(1, 2), by decide⟩) := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · unfold cube3DFace torusCube3DConfig plaquetteHolonomy4D
    dsimp only
    rw [shiftSite4D_comm x₀ 1 0]
  · unfold cube3DFace torusCube3DConfig plaquetteHolonomy4D
    dsimp only
    rw [shiftSite4D_comm x₀ 2 0, shiftSite4D_comm x₀ 2 1]
  · unfold cube3DFace torusCube3DConfig plaquetteHolonomy4D
    dsimp only

lemma torusCubeNormAction_eq_sum6 {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (x₀ : Site4D N) :
    torusCubeNormAction U x₀ =
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x₀, ⟨(0, 1), by decide⟩)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (shiftSite4D x₀ 1, ⟨(0, 2), by decide⟩)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x₀, ⟨(1, 2), by decide⟩)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (shiftSite4D x₀ 2, ⟨(0, 1), by decide⟩)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x₀, ⟨(0, 2), by decide⟩)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (shiftSite4D x₀ 0, ⟨(1, 2), by decide⟩)) := by
  unfold torusCubeNormAction cube3DNormAction
  rw [Fin.sum_univ_six]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := torusCube3DConfig_faces U x₀
  rw [h0, h1, h2, h3, h4, h5]

lemma continuous_torusCubeNormAction {N : Fin 4 → ℕ} (x₀ : Site4D N) :
    Continuous (fun U : Link4D N → SU2Group ↦ torusCubeNormAction U x₀) := by
  have hfun : (fun U : Link4D N → SU2Group ↦ torusCubeNormAction U x₀) =
      fun U ↦
        su2AdjointPlaqAction (plaquetteHolonomy4D U (x₀, ⟨(0, 1), by decide⟩)) +
        su2AdjointPlaqAction (plaquetteHolonomy4D U (shiftSite4D x₀ 1, ⟨(0, 2), by decide⟩)) +
        su2AdjointPlaqAction (plaquetteHolonomy4D U (x₀, ⟨(1, 2), by decide⟩)) +
        su2AdjointPlaqAction (plaquetteHolonomy4D U (shiftSite4D x₀ 2, ⟨(0, 1), by decide⟩)) +
        su2AdjointPlaqAction (plaquetteHolonomy4D U (x₀, ⟨(0, 2), by decide⟩)) +
        su2AdjointPlaqAction (plaquetteHolonomy4D U (shiftSite4D x₀ 0, ⟨(1, 2), by decide⟩)) :=
    funext fun U ↦ torusCubeNormAction_eq_sum6 U x₀
  rw [hfun]
  have hc := fun p : Plaquette4D N ↦
    continuous_su2AdjointPlaqAction.comp (continuous_plaquetteHolonomy4D SU2Group p)
  exact (((((hc _).add (hc _)).add (hc _)).add (hc _)).add (hc _)).add (hc _)

/-- Every periodic-torus `Z_2`-monopole cube satisfies `so3MonopoleMin ≤ torusCubeNormAction U x₀`. -/
theorem torusCube_monopole_action_ge {N : Fin 4 → ℕ} {U : Link4D N → SU2Group} {x₀ : Site4D N}
    (hmon : IsTorusZ2MonopoleCube U x₀) :
    so3MonopoleMin ≤ torusCubeNormAction U x₀ :=
  so3_monopole_cube_lower_bound (torusCube3DConfig U x₀) hmon

/-- Continuous `[0, 1]`-valued monopole-cube cutoff function `monopoleCubeCutoff η U x₀` that equals
    `1` on EVERY `Z_2`-monopole cube (weak or strict) and `0` whenever
    `torusCubeNormAction U x₀ ≤ so3MonopoleMin - η`. -/
def monopoleCubeCutoff {N : Fin 4 → ℕ} (η : ℝ) (U : Link4D N → SU2Group) (x₀ : Site4D N) : ℝ :=
  max 0 (min 1 ((torusCubeNormAction U x₀ - (so3MonopoleMin - η)) / η))

lemma continuous_monopoleCubeCutoff {N : Fin 4 → ℕ} (η : ℝ) (x₀ : Site4D N) :
    Continuous (fun U : Link4D N → SU2Group ↦ monopoleCubeCutoff η U x₀) := by
  unfold monopoleCubeCutoff
  exact continuous_const.max (continuous_const.min
    (((continuous_torusCubeNormAction x₀).sub continuous_const).div_const η))

lemma monopoleCubeCutoff_nonneg {N : Fin 4 → ℕ} (η : ℝ) (U : Link4D N → SU2Group) (x₀ : Site4D N) :
    0 ≤ monopoleCubeCutoff η U x₀ :=
  le_max_left _ _

lemma monopoleCubeCutoff_le_one {N : Fin 4 → ℕ} (η : ℝ) (U : Link4D N → SU2Group) (x₀ : Site4D N) :
    monopoleCubeCutoff η U x₀ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma monopoleCubeCutoff_eq_one_of_ge {N : Fin 4 → ℕ} {η : ℝ} (hη : 0 < η)
    {U : Link4D N → SU2Group} {x₀ : Site4D N} (hge : so3MonopoleMin ≤ torusCubeNormAction U x₀) :
    monopoleCubeCutoff η U x₀ = 1 := by
  unfold monopoleCubeCutoff
  have h1 : (1 : ℝ) ≤ (torusCubeNormAction U x₀ - (so3MonopoleMin - η)) / η := by
    rw [one_le_div hη]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma monopoleCubeCutoff_eq_one_of_monopole {N : Fin 4 → ℕ} {η : ℝ} (hη : 0 < η)
    {U : Link4D N → SU2Group} {x₀ : Site4D N} (hmon : IsTorusZ2MonopoleCube U x₀) :
    monopoleCubeCutoff η U x₀ = 1 :=
  monopoleCubeCutoff_eq_one_of_ge hη (torusCube_monopole_action_ge hmon)

lemma torusCubeNormAction_ge_of_cutoff_pos {N : Fin 4 → ℕ} {η : ℝ} (hη : 0 < η)
    {U : Link4D N → SU2Group} {x₀ : Site4D N} (hpos : 0 < monopoleCubeCutoff η U x₀) :
    so3MonopoleMin - η ≤ torusCubeNormAction U x₀ := by
  unfold monopoleCubeCutoff at hpos
  have hmin_pos : 0 < min 1 ((torusCubeNormAction U x₀ - (so3MonopoleMin - η)) / η) := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hpos
    exact lt_irrefl 0 hpos
  have hdiv_pos : 0 < (torusCubeNormAction U x₀ - (so3MonopoleMin - η)) / η :=
    lt_of_lt_of_le hmin_pos (min_le_right _ _)
  have hsub_pos : 0 < torusCubeNormAction U x₀ - (so3MonopoleMin - η) :=
    (div_pos_iff_of_pos_right hη).mp hdiv_pos
  linarith

/-- Measurable event probability under the periodic-torus 4D Wilson measure. -/
def wilsonProb4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (E : Set (Link4D N → G)) : ℝ :=
  (∫ U : Link4D N → G, E.indicator (wilsonBoltzmann4D s β) U ∂(linkHaar4D G N)) /
    wilsonPartition4D G s β N

lemma wilsonProb4D_le_ymExpect4D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (hF0 : ∀ U, 0 ≤ F U)
    (hFE : ∀ U ∈ E, 1 ≤ F U) :
    wilsonProb4D G s β N E ≤ ymExpect4D G s β N F := by
  unfold wilsonProb4D ymExpect4D
  refine div_le_div_of_nonneg_right ?_ (wilsonPartition4D_pos G hs β N).le
  refine integral_mono
    ((integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)).indicator hE)
    (integrable_boltzmann_mul G hs β N hF) fun U ↦ ?_
  by_cases hU : U ∈ E
  · rw [Set.indicator_of_mem hU]
    calc wilsonBoltzmann4D s β U = wilsonBoltzmann4D s β U * 1 := (mul_one _).symm
      _ ≤ wilsonBoltzmann4D s β U * F U :=
          mul_le_mul_of_nonneg_left (hFE U hU) (wilsonBoltzmann4D_pos s β U).le
  · rw [Set.indicator_of_notMem hU]
    exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le (hF0 U)

/-! ### 4.1 Periodic-Torus Axis-Permutation Invariance & 1D Chessboard RP Doubling -/

section ChessboardRP

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Axis-Permutation Invariance of `ymExpect4D` (`ymExpect4D_perm_axes`):**
    Lifts `wilsonPartition4D_perm_axes` to arbitrary observables `F` on `Link4D N → G`. -/
theorem ymExpect4D_perm_axes {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4))
    (F : (Link4D N → G) → ℝ) :
    letI : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
    ymExpect4D G s β (N ∘ σ) (fun U ↦ F (permLinkConfig G σ U)) = ymExpect4D G s β N F := by
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  set me := permLinkConfig G (N := N) σ
  have hmp : MeasurePreserving me (linkHaar4D G (N ∘ σ)) (linkHaar4D G N) := by
    unfold linkHaar4D me permLinkConfig
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      ((permSitePull (N := N) σ).symm.prodCongr σ)
  have hact_eq : ∀ U : Link4D (N ∘ σ) → G,
      wilsonBoltzmann4D s β (me U) = wilsonBoltzmann4D s β U := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D
    refine congrArg Real.exp (congrArg (β * ·) ?_)
    set ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
      (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
    rw [← Equiv.sum_comp ePlaq (fun p : Plaquette4D N ↦ s (plaquetteHolonomy4D (me U) p))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    set y : Site4D N := (permSitePull (N := N) σ).symm x
    have hyx : permSitePull σ y = x := (permSitePull (N := N) σ).apply_symm_apply x
    by_cases hlt : σ a < σ b
    · have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ a, σ b), hlt⟩) := by
        simp [ePlaq, permPlane4D, hlt, y]
      rw [he]
      simp only [plaquetteHolonomy4D, me]
      rw [permLinkConfig_apply G σ U y a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
        permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
        permLinkConfig_apply G σ U y b,
        permSitePull_shift σ y a, permSitePull_shift σ y b, hyx]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
      have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ b, σ a), hgt⟩) := by
        simp [ePlaq, permPlane4D, hlt, y]
      rw [he]
      simp only [plaquetteHolonomy4D, me]
      rw [permLinkConfig_apply G σ U y b,
        permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
        permLinkConfig_apply G σ U y a,
        permSitePull_shift σ y b, permSitePull_shift σ y a, hyx]
      have hinv_hol : U (x, b) * U (shiftSite4D x b, a) *
            (U (shiftSite4D x a, b))⁻¹ * (U (x, a))⁻¹ =
          (U (x, a) * U (shiftSite4D x a, b) *
            (U (shiftSite4D x b, a))⁻¹ * (U (x, b))⁻¹)⁻¹ := by
        group
      rw [hinv_hol, hs_inv]
  unfold ymExpect4D
  rw [wilsonPartition4D_perm_axes G hs_inv β N σ]
  apply congrArg (· / wilsonPartition4D G s β N)
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp only; rw [hact_eq U])

/-- **Site-RP Cauchy-Schwarz (`ymExpect4D_rp_sq_le`):**
    For any positive-half supported continuous observable `F`, `(E[F])^2 ≤ E[(Θ F) · F]`. -/
theorem ymExpect4D_rp_sq_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ}
    (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → F U = F V) :
    (ymExpect4D G s β N F) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) := by
  have hF_refl : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U)) = ymExpect4D G s β N F :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F
  have hquad : ∀ r : ℝ,
      0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) +
        2 * r * ymExpect4D G s β N F + r ^ 2 := by
    intro r
    have hFr : Continuous (fun U : Link4D N → G ↦ F U + r) := hF.add continuous_const
    have hFr_supp : ∀ U V : Link4D N → G,
        (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → F U + r = F V + r :=
      fun U V h ↦ congrArg (· + r) (hF_supp U V h)
    have hrp := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hFr hFr_supp
    have hexp : (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) + r) * (F U + r)) =
        fun U ↦ (F (reflLinkConfig0 U) * F U + (r * F (reflLinkConfig0 U) + r * F U)) + r ^ 2 := by
      funext U; ring
    rw [hexp] at hrp
    have hc1 : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U) :=
      (hF.comp (continuous_reflLinkConfig0 G)).mul hF
    have hc2 : Continuous (fun U : Link4D N → G ↦ r * F (reflLinkConfig0 U)) :=
      continuous_const.mul (hF.comp (continuous_reflLinkConfig0 G))
    have hc3 : Continuous (fun U : Link4D N → G ↦ r * F U) := continuous_const.mul hF
    have hc23 : Continuous (fun U : Link4D N → G ↦ r * F (reflLinkConfig0 U) + r * F U) :=
      hc2.add hc3
    have hc123 : Continuous (fun U : Link4D N → G ↦
        F (reflLinkConfig0 U) * F U + (r * F (reflLinkConfig0 U) + r * F U)) := hc1.add hc23
    rw [ymExpect4D_add G hs β N hc123 continuous_const,
      ymExpect4D_add G hs β N hc1 hc23,
      ymExpect4D_add G hs β N hc2 hc3,
      ymExpect4D_const_mul G s β N r (fun U ↦ F (reflLinkConfig0 U)),
      ymExpect4D_const_mul G s β N r F,
      ymExpect4D_const G hs β N (r ^ 2), hF_refl] at hrp
    linarith
  have hq := hquad (-ymExpect4D G s β N F)
  nlinarith

/-- **Width-1 Slab Dyadic RP Doubling along Axis `0` (`ymExpect4D_dyadic_slab_axis0`):**
    For `N 0 = 2 ^ k` (`k ≥ 1`), any nonnegative slab-supported reflection-covariant observable
    `g U t` satisfies `(E[g(·, 0)]) ^ (2 ^ k) ≤ E[∏_{t : ZMod (N 0)} g(·, t)]`. -/
theorem ymExpect4D_dyadic_slab_axis0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {k : ℕ}
    (hN0 : N 0 = 2 ^ k) (hk : 1 ≤ k)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t))
    (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t < 2 ^ (k - 1) → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink (2 ^ (k - 1)) e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t - 1))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0)))) :
    (ymExpect4D G s β N (fun U ↦ g U 0)) ^ (2 ^ k) ≤
      ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g U t) := by
  have hN0_even : N 0 = 2 * 2 ^ (k - 1) := by
    rw [hN0]; cases k with | zero => omega | succ m => simp [pow_succ']
  have hn_pos : 0 < 2 ^ (k - 1) := by positivity
  have hind : ∀ r : ℕ, r ≤ k →
      (ymExpect4D G s β N (fun U ↦ g U 0)) ^ (2 ^ r) ≤
        ymExpect4D G s β N (fun U ↦ ∏ t ∈ Finset.range (2 ^ r), g U (t : ZMod (N 0))) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [pow_zero, pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero, le_refl]
    | succ r ih =>
      intro hrk
      have hr_le : r ≤ k := by omega
      have h2r_le : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      let F : (Link4D N → G) → ℝ := fun U ↦ ∏ t ∈ Finset.range (2 ^ r), g U (t : ZMod (N 0))
      have hF_cont : Continuous F := continuous_finsetProd _ fun t _ ↦ hg_cont _
      have hF_supp : ∀ U V : Link4D N → G,
          (∀ e : Link4D N, ¬ isNegHalfLink (2 ^ (k - 1)) e → U e = V e) → F U = F V :=
        fun U V hUV ↦ Finset.prod_congr rfl fun t ht ↦
          hg_supp t (lt_of_lt_of_le (Finset.mem_range.mp ht) h2r_le) U V hUV
      have hsq : (ymExpect4D G s β N F) ^ 2 ≤
          ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) :=
        ymExpect4D_rp_sq_le G hN0_even hn_pos hs hs_conj hs_inv β hF_cont hF_supp
      have hshift_eq : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) =
          ymExpect4D G s β N (fun U ↦ ∏ t ∈ Finset.range (2 ^ (r + 1)), g U (t : ZMod (N 0))) := by
        rw [← ymExpect4D_shift0Conf G s β N (2 ^ r : ℤ) (fun U ↦ F (reflLinkConfig0 U) * F U)]
        refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
        have h1 : F (reflLinkConfig0 (shift0Conf (2 ^ r : ℤ) U)) =
            ∏ t ∈ Finset.range (2 ^ r), g U (t : ZMod (N 0)) := by
          dsimp only [F]
          have hrew : ∀ t ∈ Finset.range (2 ^ r),
              g (reflLinkConfig0 (shift0Conf (2 ^ r : ℤ) U)) (t : ZMod (N 0)) =
              g U ((2 ^ r - 1 - t : ℕ) : ZMod (N 0)) := by
            intro t ht
            have ht_lt : t < 2 ^ r := Finset.mem_range.mp ht
            rw [hg_refl, hg_shift]
            apply congrArg (g U)
            have hcast : ((2 ^ r - 1 - t : ℕ) : ZMod (N 0)) + (t : ZMod (N 0)) + 1 =
                ((2 ^ r : ℕ) : ZMod (N 0)) := by
              have hnat : (2 ^ r - 1 - t) + t + 1 = 2 ^ r := by omega
              have h1 : (((2 ^ r - 1 - t) + t + 1 : ℕ) : ZMod (N 0)) =
                  ((2 ^ r - 1 - t : ℕ) : ZMod (N 0)) + (t : ZMod (N 0)) + 1 := by
                simp only [Nat.cast_add, Nat.cast_one]
              rw [← h1]
              exact congrArg (Nat.cast (R := ZMod (N 0))) hnat
            have hcastZ : ((2 ^ r : ℤ) : ZMod (N 0)) = ((2 ^ r : ℕ) : ZMod (N 0)) := by push_cast; rfl
            rw [hcastZ]
            linear_combination -hcast
          rw [Finset.prod_congr rfl hrew]
          refine Finset.prod_bij (fun t _ ↦ 2 ^ r - 1 - t) ?_ ?_ ?_ ?_
          · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
          · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
          · intro b hb; rw [Finset.mem_range] at hb
            exact ⟨2 ^ r - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
          · intro t _; rfl
        have h2 : F (shift0Conf (2 ^ r : ℤ) U) =
            ∏ t ∈ Finset.range (2 ^ r), g U ((2 ^ r + t : ℕ) : ZMod (N 0)) := by
          dsimp only [F]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [hg_shift]
          apply congrArg (g U)
          push_cast; ring
        rw [h1, h2, ← Finset.prod_range_add (fun t ↦ g U (t : ZMod (N 0))) (2 ^ r) (2 ^ r)]
        have hpow2 : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
        rw [hpow2]
      have hE_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ g U 0) :=
        ymExpect4D_nonneg G hs β N fun U ↦ hg_nn U 0
      calc (ymExpect4D G s β N (fun U ↦ g U 0)) ^ (2 ^ (r + 1))
          = ((ymExpect4D G s β N (fun U ↦ g U 0)) ^ (2 ^ r)) ^ 2 := by
            rw [← pow_mul, pow_succ]
        _ ≤ (ymExpect4D G s β N F) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hE_nn _) (ih hr_le) 2
        _ ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) := hsq
        _ = ymExpect4D G s β N (fun U ↦ ∏ t ∈ Finset.range (2 ^ (r + 1)), g U (t : ZMod (N 0))) :=
            hshift_eq
  have hfull := hind k le_rfl
  refine hfull.trans_eq (congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_))
  refine Finset.prod_bij (fun t _ ↦ (t : ZMod (N 0))) ?_ ?_ ?_ ?_
  · intro t _; exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hha : a < N 0 := hN0.symm ▸ ha
    have hhb : b < N 0 := hN0.symm ▸ hb
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt hha, ZMod.val_natCast_of_lt hhb] at hv
  · intro z _
    exact ⟨z.val, Finset.mem_range.mpr (hN0 ▸ ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro t _; rfl

/-- **Width-0 Odd-Slice Dyadic RP Doubling along Axis `0` (`ymExpect4D_dyadic_odd_slice_axis0`):**
    For `N 0 = 2 ^ k` (`k ≥ 1`), any nonnegative spatial-slice reflection-covariant observable
    `g U t` (`g (reflLinkConfig0 U) t = g U (-t)`) satisfies
    `(E[g(·, 1)]) ^ (2 ^ (k - 1)) ≤ E[∏_{j < 2 ^ (k - 1)} g(·, 2j + 1)]`. -/
theorem ymExpect4D_dyadic_odd_slice_axis0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {k : ℕ}
    (hN0 : N 0 = 2 ^ k) (hk : 1 ≤ k)
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t))
    (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t ≤ 2 ^ (k - 1) → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink (2 ^ (k - 1)) e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0)))) :
    (ymExpect4D G s β N (fun U ↦ g U 1)) ^ (2 ^ (k - 1)) ≤
      ymExpect4D G s β N (fun U ↦
        ∏ j ∈ Finset.range (2 ^ (k - 1)), g U ((2 * j + 1 : ℕ) : ZMod (N 0))) := by
  have hN0_even : N 0 = 2 * 2 ^ (k - 1) := by
    rw [hN0]; cases k with | zero => omega | succ m => simp [pow_succ']
  have hn_pos : 0 < 2 ^ (k - 1) := by positivity
  have hind : ∀ r : ℕ, r ≤ k - 1 →
      (ymExpect4D G s β N (fun U ↦ g U 1)) ^ (2 ^ r) ≤
        ymExpect4D G s β N (fun U ↦
          ∏ j ∈ Finset.range (2 ^ r), g U ((2 * j + 1 : ℕ) : ZMod (N 0))) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [pow_zero, pow_one, Finset.range_one, Finset.prod_singleton, mul_zero, zero_add,
        Nat.cast_one, le_refl]
    | succ r ih =>
      intro hrk
      have hr_le : r ≤ k - 1 := by omega
      have h2r1_le : 2 ^ (r + 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) hrk
      let F : (Link4D N → G) → ℝ := fun U ↦
        ∏ j ∈ Finset.range (2 ^ r), g U ((2 * j + 1 : ℕ) : ZMod (N 0))
      have hF_cont : Continuous F := continuous_finsetProd _ fun j _ ↦ hg_cont _
      have hF_supp : ∀ U V : Link4D N → G,
          (∀ e : Link4D N, ¬ isNegHalfLink (2 ^ (k - 1)) e → U e = V e) → F U = F V :=
        fun U V hUV ↦ Finset.prod_congr rfl fun j hj ↦ by
          have hj_lt : j < 2 ^ r := Finset.mem_range.mp hj
          have h2j_le : 2 * j + 1 ≤ 2 ^ (k - 1) := by
            have hpow : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
            omega
          exact hg_supp (2 * j + 1) h2j_le U V hUV
      have hsq : (ymExpect4D G s β N F) ^ 2 ≤
          ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) :=
        ymExpect4D_rp_sq_le G hN0_even hn_pos hs hs_conj hs_inv β hF_cont hF_supp
      have hshift_eq : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) =
          ymExpect4D G s β N (fun U ↦
            ∏ j ∈ Finset.range (2 ^ (r + 1)), g U ((2 * j + 1 : ℕ) : ZMod (N 0))) := by
        rw [← ymExpect4D_shift0Conf G s β N (2 ^ (r + 1) : ℤ)
          (fun U ↦ F (reflLinkConfig0 U) * F U)]
        refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
        have h1 : F (reflLinkConfig0 (shift0Conf (2 ^ (r + 1) : ℤ) U)) =
            ∏ j ∈ Finset.range (2 ^ r), g U ((2 * j + 1 : ℕ) : ZMod (N 0)) := by
          dsimp only [F]
          have hrew : ∀ j ∈ Finset.range (2 ^ r),
              g (reflLinkConfig0 (shift0Conf (2 ^ (r + 1) : ℤ) U)) ((2 * j + 1 : ℕ) : ZMod (N 0)) =
              g U ((2 * (2 ^ r - 1 - j) + 1 : ℕ) : ZMod (N 0)) := by
            intro j hj
            have hj_lt : j < 2 ^ r := Finset.mem_range.mp hj
            rw [hg_refl, hg_shift]
            apply congrArg (g U)
            have hnat : (2 * (2 ^ r - 1 - j) + 1) + (2 * j + 1) = 2 ^ (r + 1) := by
              rw [pow_succ']; omega
            have hcast : ((2 * (2 ^ r - 1 - j) + 1 : ℕ) : ZMod (N 0)) +
                ((2 * j + 1 : ℕ) : ZMod (N 0)) = ((2 ^ (r + 1) : ℕ) : ZMod (N 0)) := by
              rw [← Nat.cast_add]
              exact congrArg (Nat.cast (R := ZMod (N 0))) hnat
            have hcastZ : ((2 ^ (r + 1) : ℤ) : ZMod (N 0)) = ((2 ^ (r + 1) : ℕ) : ZMod (N 0)) := by
              push_cast; rfl
            rw [hcastZ]
            linear_combination -hcast
          rw [Finset.prod_congr rfl hrew]
          refine Finset.prod_bij (fun j _ ↦ 2 ^ r - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
          · intro b hb; rw [Finset.mem_range] at hb
            exact ⟨2 ^ r - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _; rfl
        have h2 : F (shift0Conf (2 ^ (r + 1) : ℤ) U) =
            ∏ j ∈ Finset.range (2 ^ r), g U ((2 * (2 ^ r + j) + 1 : ℕ) : ZMod (N 0)) := by
          dsimp only [F]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [hg_shift]
          apply congrArg (g U)
          rw [pow_succ']; push_cast; ring
        rw [h1, h2, ← Finset.prod_range_add (fun j ↦ g U ((2 * j + 1 : ℕ) : ZMod (N 0))) (2 ^ r) (2 ^ r)]
        have hpow2 : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
        rw [hpow2]
      have hE_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ g U 1) :=
        ymExpect4D_nonneg G hs β N fun U ↦ hg_nn U 1
      calc (ymExpect4D G s β N (fun U ↦ g U 1)) ^ (2 ^ (r + 1))
          = ((ymExpect4D G s β N (fun U ↦ g U 1)) ^ (2 ^ r)) ^ 2 := by
            rw [← pow_mul, pow_succ]
        _ ≤ (ymExpect4D G s β N F) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg hE_nn _) (ih hr_le) 2
        _ ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) := hsq
        _ = ymExpect4D G s β N (fun U ↦
              ∏ j ∈ Finset.range (2 ^ (r + 1)), g U ((2 * j + 1 : ℕ) : ZMod (N 0))) :=
            hshift_eq
  exact hind (k - 1) le_rfl

end ChessboardRP

/-! ### 4.2 4D Chessboard Monopole-Cube Inequality, Double-Counting & Haar Small-Ball Denominator -/

private lemma plaquetteHolonomy4D_refl_adjAction {N : Fin 4 → ℕ} (U : Link4D N → SU2Group)
    (y : Site4D N) (a b : Fin 4) (hab : a < b) :
    su2AdjointPlaqAction (plaquetteHolonomy4D (reflLinkConfig0 U) (y, ⟨(a, b), hab⟩)) =
      if a = 0 then
        su2AdjointPlaqAction (plaquetteHolonomy4D U (Function.update y 0 (-y 0 - 1), ⟨(a, b), hab⟩))
      else
        su2AdjointPlaqAction (plaquetteHolonomy4D U (reflSite0 y, ⟨(a, b), hab⟩)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte]
    have hb0 : b ≠ 0 := (ne_of_lt hab).symm
    set x : Site4D N := Function.update y 0 (-y 0 - 1)
    have hyx : Function.update x 0 (-x 0 - 1) = y := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp only [x, Function.update_self]; ring
      · simp [x, hν]
    have hs1 : reflSite0 (shiftSite4D y 0) = x := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp only [reflSite0, shiftSite4D, x, Function.update_self]; ring
      · simp [reflSite0, shiftSite4D, x, hν]
    have hs2 : Function.update (shiftSite4D y b) 0 (-(shiftSite4D y b 0) - 1) = shiftSite4D x b := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp only [shiftSite4D, Function.update_of_ne hb0.symm, Function.update_self, x]
      · by_cases hνb : ν = b
        · subst hνb; simp [shiftSite4D, hb0, x]
        · simp [shiftSite4D, hν, hνb, x]
    have hs3 : reflSite0 y = shiftSite4D x 0 := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp only [reflSite0, shiftSite4D, x, Function.update_self]; ring
      · simp [reflSite0, shiftSite4D, x, hν]
    have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (y, ⟨(0, b), hab⟩) =
        (U (x, 0))⁻¹ * (plaquetteHolonomy4D U (x, ⟨(0, b), hab⟩))⁻¹ * (U (x, 0))⁻¹⁻¹ := by
      unfold plaquetteHolonomy4D reflLinkConfig0
      simp only [reflLinkPerm0_apply, hb0, ↓reduceIte, hs1, hs2, hs3]
      have hx0 : Function.update y 0 (-y 0 - 1) = x := rfl
      rw [hx0]; group
    rw [hhol, su2AdjointPlaqAction_conj, su2AdjointPlaqAction_inv]
  · simp only [ha, ↓reduceIte]
    have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
    have hsa : reflSite0 (shiftSite4D y a) = shiftSite4D (reflSite0 y) a := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp [reflSite0, shiftSite4D, Ne.symm ha]
      · by_cases hνa : ν = a
        · subst hνa; simp [reflSite0, shiftSite4D, hν]
        · simp [reflSite0, shiftSite4D, hν, hνa]
    have hsb : reflSite0 (shiftSite4D y b) = shiftSite4D (reflSite0 y) b := by
      ext ν; by_cases hν : ν = 0
      · subst hν; simp [reflSite0, shiftSite4D, hb0.symm]
      · by_cases hνb : ν = b
        · subst hνb; simp [reflSite0, shiftSite4D, hν]
        · simp [reflSite0, shiftSite4D, hν, hνb]
    have hhol : plaquetteHolonomy4D (reflLinkConfig0 U) (y, ⟨(a, b), hab⟩) =
        plaquetteHolonomy4D U (reflSite0 y, ⟨(a, b), hab⟩) := by
      unfold plaquetteHolonomy4D reflLinkConfig0
      simp only [reflLinkPerm0_apply, ha, hb0, ↓reduceIte, hsa, hsb]
    rw [hhol]

private lemma torusCubeNormAction_refl0 {N : Fin 4 → ℕ} (U : Link4D N → SU2Group) (x : Site4D N) :
    torusCubeNormAction (reflLinkConfig0 U) x =
      torusCubeNormAction U (Function.update x 0 (-x 0 - 1)) := by
  set x' : Site4D N := Function.update x 0 (-x 0 - 1)
  have h12 : reflSite0 x = shiftSite4D x' 0 := by
    ext ν; by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, x', Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, x', hν]
  have h12' : reflSite0 (shiftSite4D x 0) = x' := by
    ext ν; by_cases hν : ν = 0
    · subst hν; simp only [reflSite0, shiftSite4D, x', Function.update_self]; ring
    · simp [reflSite0, shiftSite4D, x', hν]
  have hu1 : Function.update (shiftSite4D x 1) 0 (-(shiftSite4D x 1 0) - 1) = shiftSite4D x' 1 := by
    ext ν; by_cases hν : ν = 0
    · subst hν; simp [shiftSite4D, x']
    · by_cases h1 : ν = 1
      · subst h1; simp [shiftSite4D, x']
      · simp [shiftSite4D, x', hν, h1]
  have hu2 : Function.update (shiftSite4D x 2) 0 (-(shiftSite4D x 2 0) - 1) = shiftSite4D x' 2 := by
    ext ν; by_cases hν : ν = 0
    · subst hν; simp [shiftSite4D, x']
    · by_cases h2 : ν = 2
      · subst h2; simp [shiftSite4D, x']
      · simp [shiftSite4D, x', hν, h2]
  rw [torusCubeNormAction_eq_sum6, torusCubeNormAction_eq_sum6]
  rw [plaquetteHolonomy4D_refl_adjAction U x 0 1 (by decide),
    plaquetteHolonomy4D_refl_adjAction U (shiftSite4D x 1) 0 2 (by decide),
    plaquetteHolonomy4D_refl_adjAction U x 1 2 (by decide),
    plaquetteHolonomy4D_refl_adjAction U (shiftSite4D x 2) 0 1 (by decide),
    plaquetteHolonomy4D_refl_adjAction U x 0 2 (by decide),
    plaquetteHolonomy4D_refl_adjAction U (shiftSite4D x 0) 1 2 (by decide)]
  simp only [↓reduceIte, (by decide : (1 : Fin 4) ≠ 0), h12, h12', hu1, hu2]
  have hx' : Function.update x 0 (-x 0 - 1) = x' := rfl
  rw [hx']
  ring

private lemma torusCubeNormAction_shift0 {N : Fin 4 → ℕ} (j : ℤ) (U : Link4D N → SU2Group)
    (x : Site4D N) :
    torusCubeNormAction (shift0Conf j U) x = torusCubeNormAction U (shift0Site j x) := by
  rw [torusCubeNormAction_eq_sum6, torusCubeNormAction_eq_sum6]
  simp only [plaquetteHolonomy4D_shift0Conf, shift0PlaqEquiv, Equiv.coe_fn_mk,
    shiftSite4D_shift0Site]

private lemma torusCubeNormAction_supp_axis0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ}
    (hN0 : N 0 = 2 * n) {x : Site4D N} (hx0 : (x 0).val < n)
    {U V : Link4D N → SU2Group}
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    torusCubeNormAction U x = torusCubeNormAction V x := by
  have hx0_le : (x 0).val ≤ n := le_of_lt hx0
  have hx1_val : (x 0 + 1).val = (x 0).val + 1 := by
    have hlt : (x 0).val + 1 < N 0 := by omega
    have heq : x 0 + 1 = (((x 0).val + 1 : ℕ) : ZMod (N 0)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast_of_lt hlt]
  have hx1_le : (x 0 + 1).val ≤ n := by omega
  have hlink0 : ∀ y : Site4D N, y 0 = x 0 → U (y, 0) = V (y, 0) := by
    intro y hy
    refine hUV (y, 0) ?_
    unfold isNegHalfLink; simp only [↓reduceIte, hy]; omega
  have hlinkSp : ∀ (y : Site4D N) (μ : Fin 4), μ ≠ 0 →
      (y 0 = x 0 ∨ y 0 = x 0 + 1) → U (y, μ) = V (y, μ) := by
    intro y μ hμ hy
    refine hUV (y, μ) ?_
    unfold isNegHalfLink; simp only [hμ, ↓reduceIte]
    rcases hy with h | h <;> rw [h] <;> omega
  have hcfg : torusCube3DConfig U x = torusCube3DConfig V x := by
    unfold torusCube3DConfig
    have e1 := hlink0 x rfl
    have e2 := hlink0 (shiftSite4D x 1) (by simp [shiftSite4D])
    have e3 := hlink0 (shiftSite4D x 2) (by simp [shiftSite4D])
    have e4 := hlink0 (shiftSite4D (shiftSite4D x 1) 2) (by simp [shiftSite4D])
    have e5 := hlinkSp x 1 (by decide) (Or.inl rfl)
    have e6 := hlinkSp (shiftSite4D x 0) 1 (by decide) (Or.inr (by simp [shiftSite4D]))
    have e7 := hlinkSp (shiftSite4D x 2) 1 (by decide) (Or.inl (by simp [shiftSite4D]))
    have e8 := hlinkSp (shiftSite4D (shiftSite4D x 0) 2) 1 (by decide)
      (Or.inr (by simp [shiftSite4D]))
    have e9 := hlinkSp x 2 (by decide) (Or.inl rfl)
    have e10 := hlinkSp (shiftSite4D x 0) 2 (by decide) (Or.inr (by simp [shiftSite4D]))
    have e11 := hlinkSp (shiftSite4D x 1) 2 (by decide) (Or.inl (by simp [shiftSite4D]))
    have e12 := hlinkSp (shiftSite4D (shiftSite4D x 0) 1) 2 (by decide)
      (Or.inr (by simp [shiftSite4D]))
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  unfold torusCubeNormAction
  rw [hcfg]

private lemma plaquetteHolonomy4D_permLinkConfig_adjAction {N : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (U : Link4D (N ∘ σ) → SU2Group)
    (y : Site4D N) (a b : Fin 4) (hab : a < b) :
    su2AdjointPlaqAction (plaquetteHolonomy4D (permLinkConfig SU2Group σ U) (y, ⟨(a, b), hab⟩)) =
      let a' := σ.symm a
      let b' := σ.symm b
      if h : a' < b' then
        su2AdjointPlaqAction (plaquetteHolonomy4D U (permSitePull σ y, ⟨(a', b'), h⟩))
      else
        su2AdjointPlaqAction (plaquetteHolonomy4D U (permSitePull σ y,
          ⟨(b', a'), lt_of_le_of_ne (not_lt.mp h) (fun heq ↦ (ne_of_lt hab) (by
            have := congrArg σ heq; simpa [a', b'] using this.symm))⟩)) := by
  set a' := σ.symm a
  set b' := σ.symm b
  have ha : σ a' = a := σ.apply_symm_apply a
  have hb : σ b' = b := σ.apply_symm_apply b
  have hhol_eq : plaquetteHolonomy4D (permLinkConfig SU2Group σ U) (y, ⟨(a, b), hab⟩) =
      U (permSitePull σ y, a') * U (shiftSite4D (permSitePull σ y) a', b') *
      (U (shiftSite4D (permSitePull σ y) b', a'))⁻¹ * (U (permSitePull σ y, b'))⁻¹ := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [← ha, ← hb,
      permLinkConfig_apply SU2Group σ U y a',
      permLinkConfig_apply SU2Group σ U (shiftSite4D y (σ a')) b',
      permLinkConfig_apply SU2Group σ U (shiftSite4D y (σ b')) a',
      permLinkConfig_apply SU2Group σ U y b',
      permSitePull_shift σ y a', permSitePull_shift σ y b']
  dsimp only
  split_ifs with h
  · rw [hhol_eq]; rfl
  · rw [hhol_eq]
    have hinv : U (permSitePull σ y, a') * U (shiftSite4D (permSitePull σ y) a', b') *
          (U (shiftSite4D (permSitePull σ y) b', a'))⁻¹ * (U (permSitePull σ y, b'))⁻¹ =
        (U (permSitePull σ y, b') * U (shiftSite4D (permSitePull σ y) b', a') *
          (U (shiftSite4D (permSitePull σ y) a', b'))⁻¹ * (U (permSitePull σ y, a'))⁻¹)⁻¹ := by
      group
    rw [hinv, su2AdjointPlaqAction_inv]; rfl

private lemma torusCubeNormAction_perm_spatial {N : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (hσ3 : σ 3 = 3)
    (U : Link4D (N ∘ σ) → SU2Group) (x : Site4D N) :
    torusCubeNormAction (permLinkConfig SU2Group σ U) x =
      torusCubeNormAction U (permSitePull σ x) := by
  have h1 : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    have hfin : ∀ τ : Equiv.Perm (Fin 4), τ 3 = 3 →
        τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 ∨
        τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      decide
    exact hfin σ hσ3
  rw [torusCubeNormAction_eq_sum6, torusCubeNormAction_eq_sum6]
  rw [plaquetteHolonomy4D_permLinkConfig_adjAction σ U x 0 1 (by decide),
    plaquetteHolonomy4D_permLinkConfig_adjAction σ U (shiftSite4D x 1) 0 2 (by decide),
    plaquetteHolonomy4D_permLinkConfig_adjAction σ U x 1 2 (by decide),
    plaquetteHolonomy4D_permLinkConfig_adjAction σ U (shiftSite4D x 2) 0 1 (by decide),
    plaquetteHolonomy4D_permLinkConfig_adjAction σ U x 0 2 (by decide),
    plaquetteHolonomy4D_permLinkConfig_adjAction σ U (shiftSite4D x 0) 1 2 (by decide)]
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have h1s : ∀ a : Fin 4, (1 : Equiv.Perm (Fin 4)).symm a = a := fun _ ↦ rfl
    have hs : ∀ μ : Fin 4, permSitePull (1 : Equiv.Perm (Fin 4)) (shiftSite4D x μ) =
        shiftSite4D (permSitePull (1 : Equiv.Perm (Fin 4)) x) μ :=
      fun μ ↦ permSitePull_shift (1 : Equiv.Perm (Fin 4)) x μ
    simp only [h1s, (by decide : (0 : Fin 4) < 1),
      (by decide : (0 : Fin 4) < 2), (by decide : (1 : Fin 4) < 2), ↓reduceDIte, hs]
  · have hsh0 : permSitePull (Equiv.swap (0 : Fin 4) 1) (shiftSite4D x 0) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 1) x) 1 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 1) x 1
    have hsh1 : permSitePull (Equiv.swap (0 : Fin 4) 1) (shiftSite4D x 1) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 1) x) 0 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 1) x 0
    have hsh2 : permSitePull (Equiv.swap (0 : Fin 4) 1) (shiftSite4D x 2) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 1) x) 2 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 1) x 2
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      (by decide : ¬ ((1 : Fin 4) < 0)), (by decide : (1 : Fin 4) < 2),
      (by decide : (0 : Fin 4) < 2), ↓reduceDIte, hsh0, hsh1, hsh2]
    ring
  · have hsh0 : permSitePull (Equiv.swap (0 : Fin 4) 2) (shiftSite4D x 0) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 2) x) 2 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 2) x 2
    have hsh1 : permSitePull (Equiv.swap (0 : Fin 4) 2) (shiftSite4D x 1) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 2) x) 1 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 2) x 1
    have hsh2 : permSitePull (Equiv.swap (0 : Fin 4) 2) (shiftSite4D x 2) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 2) x) 0 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 2) x 0
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
      (by decide : ¬ ((2 : Fin 4) < 1)), (by decide : ¬ ((2 : Fin 4) < 0)),
      (by decide : ¬ ((1 : Fin 4) < 0)), ↓reduceDIte, hsh0, hsh1, hsh2]
    ring
  · have hsh0 : permSitePull (Equiv.swap (1 : Fin 4) 2) (shiftSite4D x 0) =
        shiftSite4D (permSitePull (Equiv.swap (1 : Fin 4) 2) x) 0 :=
      permSitePull_shift (Equiv.swap (1 : Fin 4) 2) x 0
    have hsh1 : permSitePull (Equiv.swap (1 : Fin 4) 2) (shiftSite4D x 1) =
        shiftSite4D (permSitePull (Equiv.swap (1 : Fin 4) 2) x) 2 :=
      permSitePull_shift (Equiv.swap (1 : Fin 4) 2) x 2
    have hsh2 : permSitePull (Equiv.swap (1 : Fin 4) 2) (shiftSite4D x 2) =
        shiftSite4D (permSitePull (Equiv.swap (1 : Fin 4) 2) x) 1 :=
      permSitePull_shift (Equiv.swap (1 : Fin 4) 2) x 1
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
      (by decide : (0 : Fin 4) < 2), (by decide : (0 : Fin 4) < 1),
      (by decide : ¬ ((2 : Fin 4) < 1)), ↓reduceDIte, hsh0, hsh1, hsh2]
    ring
  · have hs0 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2).symm 0 = 2 := by decide
    have hs1 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2).symm 1 = 0 := by decide
    have hs2 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
    have hsh0 : permSitePull (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) (shiftSite4D x 0) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) x) 2 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) x 2
    have hsh1 : permSitePull (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) (shiftSite4D x 1) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) x) 0 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) x 0
    have hsh2 : permSitePull (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) (shiftSite4D x 2) =
        shiftSite4D (permSitePull (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) x) 1 :=
      permSitePull_shift (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) x 1
    simp only [hs0, hs1, hs2, (by decide : ¬ ((2 : Fin 4) < 0)), (by decide : ¬ ((2 : Fin 4) < 1)),
      (by decide : (0 : Fin 4) < 1), ↓reduceDIte, hsh0, hsh1, hsh2]
    ring
  · have hs0 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1).symm 0 = 1 := by decide
    have hs1 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1).symm 1 = 2 := by decide
    have hs2 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1).symm 2 = 0 := by decide
    have hsh0 : permSitePull (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) (shiftSite4D x 0) =
        shiftSite4D (permSitePull (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) x) 1 :=
      permSitePull_shift (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) x 1
    have hsh1 : permSitePull (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) (shiftSite4D x 1) =
        shiftSite4D (permSitePull (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) x) 2 :=
      permSitePull_shift (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) x 2
    have hsh2 : permSitePull (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) (shiftSite4D x 2) =
        shiftSite4D (permSitePull (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) x) 0 :=
      permSitePull_shift (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1) x 0
    simp only [hs0, hs1, hs2, (by decide : (1 : Fin 4) < 2), (by decide : ¬ ((1 : Fin 4) < 0)),
      (by decide : ¬ ((2 : Fin 4) < 0)), ↓reduceDIte, hsh0, hsh1, hsh2]
    ring

private lemma torusCubeNormAction_swap03_properties {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (n : ℕ) :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    letI : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
    (∀ (U V : Link4D (N ∘ σ) → SU2Group) (x : Site4D N),
      (x 3).val ≤ n →
      (∀ e : Link4D (N ∘ σ), ¬ isNegHalfLink n e → U e = V e) →
      torusCubeNormAction (permLinkConfig SU2Group σ U) x =
        torusCubeNormAction (permLinkConfig SU2Group σ V) x) ∧
    (∀ (U : Link4D (N ∘ σ) → SU2Group) (x : Site4D N),
      torusCubeNormAction (permLinkConfig SU2Group σ (reflLinkConfig0 U)) x =
        torusCubeNormAction (permLinkConfig SU2Group σ U) (Function.update x 3 (-x 3))) ∧
    (∀ (U : Link4D (N ∘ σ) → SU2Group) (j : ℤ) (x : Site4D N),
      torusCubeNormAction (permLinkConfig SU2Group σ (shift0Conf j U)) x =
        torusCubeNormAction (permLinkConfig SU2Group σ U)
          (Function.update x 3 (x 3 + (j : ZMod (N 3))))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have hσ0 : σ 0 = 3 := by decide
  have hσ1 : σ 1 = 1 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hσ3 : σ 3 = 0 := by decide
  have hlink_eval : ∀ (W : Link4D (N ∘ σ) → SU2Group) (y : Site4D N) (μ : Fin 4),
      μ ≠ 3 →
      permLinkConfig SU2Group σ W (y, μ) = W (permSitePull σ y, σ μ) := by
    intro W y μ _
    have hμ : σ (σ μ) = μ := Equiv.swap_apply_self 0 3 μ
    have := permLinkConfig_apply SU2Group σ W y (σ μ)
    rwa [hμ] at this
  have hσ_ne0 : ∀ μ : Fin 4, μ ≠ 3 → σ μ ≠ 0 := fun μ hμ h0 ↦
    hμ (by have := congrArg σ h0; rw [Equiv.swap_apply_self, hσ0] at this; exact this)
  have hcoord0 : ∀ y : Site4D N, permSitePull σ y 0 = y 3 := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · intro U V x hx3 hUV
    have hlink_eq : ∀ (y : Site4D N) (μ : Fin 4), y 3 = x 3 → μ ≠ 3 →
        permLinkConfig SU2Group σ U (y, μ) = permLinkConfig SU2Group σ V (y, μ) := by
      intro y μ hy3 hμ3
      rw [hlink_eval U y μ hμ3, hlink_eval V y μ hμ3]
      refine hUV (permSitePull σ y, σ μ) ?_
      unfold isNegHalfLink
      simp only [hσ_ne0 μ hμ3, ↓reduceIte, hcoord0, hy3]
      change ¬ (n < (x 3).val)
      omega
    have hcfg : torusCube3DConfig (permLinkConfig SU2Group σ U) x =
        torusCube3DConfig (permLinkConfig SU2Group σ V) x := by
      unfold torusCube3DConfig
      have e1 := hlink_eq x 0 rfl (by decide)
      have e2 := hlink_eq (shiftSite4D x 1) 0 (by simp [shiftSite4D]) (by decide)
      have e3 := hlink_eq (shiftSite4D x 2) 0 (by simp [shiftSite4D]) (by decide)
      have e4 := hlink_eq (shiftSite4D (shiftSite4D x 1) 2) 0 (by simp [shiftSite4D]) (by decide)
      have e5 := hlink_eq x 1 rfl (by decide)
      have e6 := hlink_eq (shiftSite4D x 0) 1 (by simp [shiftSite4D]) (by decide)
      have e7 := hlink_eq (shiftSite4D x 2) 1 (by simp [shiftSite4D]) (by decide)
      have e8 := hlink_eq (shiftSite4D (shiftSite4D x 0) 2) 1 (by simp [shiftSite4D]) (by decide)
      have e9 := hlink_eq x 2 rfl (by decide)
      have e10 := hlink_eq (shiftSite4D x 0) 2 (by simp [shiftSite4D]) (by decide)
      have e11 := hlink_eq (shiftSite4D x 1) 2 (by simp [shiftSite4D]) (by decide)
      have e12 := hlink_eq (shiftSite4D (shiftSite4D x 0) 1) 2 (by simp [shiftSite4D]) (by decide)
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    unfold torusCubeNormAction; rw [hcfg]
  · intro U x
    have hlink_refl : ∀ (y : Site4D N) (μ : Fin 4), μ ≠ 3 →
        permLinkConfig SU2Group σ (reflLinkConfig0 U) (y, μ) =
          permLinkConfig SU2Group σ U (Function.update y 3 (-y 3), μ) := by
      intro y μ hμ3
      rw [hlink_eval _ y μ hμ3, hlink_eval _ _ μ hμ3]
      unfold reflLinkConfig0
      simp only [reflLinkPerm0_apply, hσ_ne0 μ hμ3, ↓reduceIte]
      apply congrArg U
      refine Prod.ext ?_ rfl
      ext ν; fin_cases ν
      · change reflSite0 (permSitePull σ y) 0 = permSitePull σ (Function.update y 3 (-y 3)) 0
        simp only [reflSite0, hcoord0, Function.update_self]
        rfl
      · simp [reflSite0, permSitePull_apply, hσ1]
      · simp [reflSite0, permSitePull_apply, hσ2]
      · simp [reflSite0, permSitePull_apply, hσ3]
    have hupd_sh : ∀ (y : Site4D N) (a : Fin 4), a ≠ 3 →
        Function.update (shiftSite4D y a) 3 (-(shiftSite4D y a 3)) =
          shiftSite4D (Function.update y 3 (-y 3)) a := by
      intro y a ha3
      ext ν
      by_cases hν3 : ν = 3
      · subst hν3; simp [shiftSite4D, ha3.symm]
      · by_cases hνa : ν = a
        · subst hνa; simp [shiftSite4D, hν3]
        · simp [shiftSite4D, hν3, hνa]
    have hcfg : torusCube3DConfig (permLinkConfig SU2Group σ (reflLinkConfig0 U)) x =
        torusCube3DConfig (permLinkConfig SU2Group σ U) (Function.update x 3 (-x 3)) := by
      unfold torusCube3DConfig
      simp only [hlink_refl _ 0 (by decide), hlink_refl _ 1 (by decide), hlink_refl _ 2 (by decide),
        hupd_sh _ 0 (by decide), hupd_sh _ 1 (by decide), hupd_sh _ 2 (by decide)]
    unfold torusCubeNormAction; rw [hcfg]
  · intro U j x
    have hlink_sh : ∀ (y : Site4D N) (μ : Fin 4), μ ≠ 3 →
        permLinkConfig SU2Group σ (shift0Conf j U) (y, μ) =
          permLinkConfig SU2Group σ U (Function.update y 3 (y 3 + (j : ZMod (N 3))), μ) := by
      intro y μ hμ3
      rw [hlink_eval _ y μ hμ3, hlink_eval _ _ μ hμ3]
      unfold shift0Conf
      apply congrArg U
      refine Prod.ext ?_ rfl
      ext ν; fin_cases ν
      · change shift0Site j (permSitePull σ y) 0 =
          permSitePull σ (Function.update y 3 (y 3 + (j : ZMod (N 3)))) 0
        simp only [shift0Site, hcoord0, Function.update_self]
        rfl
      · simp [shift0Site, permSitePull_apply, hσ1]
      · simp [shift0Site, permSitePull_apply, hσ2]
      · simp [shift0Site, permSitePull_apply, hσ3]
    have hupd_sh : ∀ (y : Site4D N) (a : Fin 4), a ≠ 3 →
        Function.update (shiftSite4D y a) 3 (shiftSite4D y a 3 + (j : ZMod (N 3))) =
          shiftSite4D (Function.update y 3 (y 3 + (j : ZMod (N 3)))) a := by
      intro y a ha3
      ext ν
      by_cases hν3 : ν = 3
      · subst hν3; simp [shiftSite4D, ha3.symm]
      · by_cases hνa : ν = a
        · subst hνa; simp [shiftSite4D, hν3]
        · simp [shiftSite4D, hν3, hνa]
    have hcfg : torusCube3DConfig (permLinkConfig SU2Group σ (shift0Conf j U)) x =
        torusCube3DConfig (permLinkConfig SU2Group σ U)
          (Function.update x 3 (x 3 + (j : ZMod (N 3)))) := by
      unfold torusCube3DConfig
      simp only [hlink_sh _ 0 (by decide), hlink_sh _ 1 (by decide), hlink_sh _ 2 (by decide),
        hupd_sh _ 0 (by decide), hupd_sh _ 1 (by decide), hupd_sh _ 2 (by decide)]
    unfold torusCubeNormAction; rw [hcfg]

/-- Translation invariance of `ymExpect4D` along ALL four axes on `Site4D N` for any
    inversion-invariant plaquette weight `s`. -/
lemma ymExpect4D_monopoleCutoff_site_indep {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β η : ℝ) (x₀ y₀ : Site4D N) :
    ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x₀) =
      ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U y₀) := by
  -- Shift each axis μ ∈ {0, 1, 2, 3} one by one via ymExpect4D_perm_axes + ymExpect4D_shift0Conf
  have hshift_axis : ∀ (μ : Fin 4) (x : Site4D N) (t : ZMod (N μ)),
      ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x) =
      ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ monopoleCubeCutoff η U (Function.update x μ t)) := by
    intro μ x t
    let j : ℤ := (t.val : ℤ) - ((x μ).val : ℤ)
    have hjt : x μ + (j : ZMod (N μ)) = t := by
      dsimp only [j]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    fin_cases μ
    · change ZMod (N 0) at t
      change x 0 + (j : ZMod (N 0)) = t at hjt
      change ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x) =
        ymExpect4D SU2Group su2AdjWeightNorm β N
          (fun U ↦ monopoleCubeCutoff η U (Function.update x 0 t))
      rw [← ymExpect4D_shift0Conf SU2Group su2AdjWeightNorm β N j
        (fun U ↦ monopoleCubeCutoff η U x)]
      refine congrArg (ymExpect4D SU2Group su2AdjWeightNorm β N) (funext fun U ↦ ?_)
      unfold monopoleCubeCutoff
      rw [torusCubeNormAction_shift0]
      have hx : shift0Site j x = Function.update x 0 t := by
        ext ν; by_cases hν : ν = 0
        · subst hν; simp [shift0Site, hjt]
        · simp [shift0Site, hν]
      rw [hx]
    · change ZMod (N 1) at t
      change x 1 + (j : ZMod (N 1)) = t at hjt
      change ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x) =
        ymExpect4D SU2Group su2AdjWeightNorm β N
          (fun U ↦ monopoleCubeCutoff η U (Function.update x 1 t))
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
      have hcoord0 : ∀ z : Site4D N, permSitePull σ z 0 = z 1 := fun _ ↦ rfl
      have hσ1 : σ 1 = 0 := by decide
      have hσ2 : σ 2 = 2 := by decide
      have hσ3 : σ 3 = 3 := by decide
      rw [← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ
        (fun U ↦ monopoleCubeCutoff η U x),
        ← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ
        (fun U ↦ monopoleCubeCutoff η U (Function.update x 1 t))]
      have h1 : ∀ U : Link4D (N ∘ σ) → SU2Group,
          monopoleCubeCutoff η (permLinkConfig SU2Group σ U) x =
            monopoleCubeCutoff η U (permSitePull σ x) := fun U ↦ by
        unfold monopoleCubeCutoff; rw [torusCubeNormAction_perm_spatial σ (by decide)]
      have h2 : ∀ U : Link4D (N ∘ σ) → SU2Group,
          monopoleCubeCutoff η (permLinkConfig SU2Group σ U) (Function.update x 1 t) =
            monopoleCubeCutoff η U (permSitePull σ (Function.update x 1 t)) := fun U ↦ by
        unfold monopoleCubeCutoff; rw [torusCubeNormAction_perm_spatial σ (by decide)]
      simp_rw [h1, h2]
      rw [← ymExpect4D_shift0Conf SU2Group su2AdjWeightNorm β (N ∘ σ) j
        (fun U ↦ monopoleCubeCutoff η U (permSitePull σ x))]
      refine congrArg (ymExpect4D SU2Group su2AdjWeightNorm β (N ∘ σ)) (funext fun U ↦ ?_)
      unfold monopoleCubeCutoff; rw [torusCubeNormAction_shift0]
      have hx : shift0Site j (permSitePull σ x) = permSitePull σ (Function.update x 1 t) := by
        ext ν; fin_cases ν
        · change shift0Site j (permSitePull σ x) 0 = permSitePull σ (Function.update x 1 t) 0
          simp only [shift0Site, hcoord0, Function.update_self]
          exact hjt
        · simp [shift0Site, permSitePull_apply, hσ1]
        · simp [shift0Site, permSitePull_apply, hσ2]
        · simp [shift0Site, permSitePull_apply, hσ3]
      rw [hx]
    · change ZMod (N 2) at t
      change x 2 + (j : ZMod (N 2)) = t at hjt
      change ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x) =
        ymExpect4D SU2Group su2AdjWeightNorm β N
          (fun U ↦ monopoleCubeCutoff η U (Function.update x 2 t))
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
      let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
      have hcoord0 : ∀ z : Site4D N, permSitePull σ z 0 = z 2 := fun _ ↦ rfl
      have hσ1 : σ 1 = 1 := by decide
      have hσ2 : σ 2 = 0 := by decide
      have hσ3 : σ 3 = 3 := by decide
      rw [← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ
        (fun U ↦ monopoleCubeCutoff η U x),
        ← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ
        (fun U ↦ monopoleCubeCutoff η U (Function.update x 2 t))]
      have h1 : ∀ U : Link4D (N ∘ σ) → SU2Group,
          monopoleCubeCutoff η (permLinkConfig SU2Group σ U) x =
            monopoleCubeCutoff η U (permSitePull σ x) := fun U ↦ by
        unfold monopoleCubeCutoff; rw [torusCubeNormAction_perm_spatial σ (by decide)]
      have h2 : ∀ U : Link4D (N ∘ σ) → SU2Group,
          monopoleCubeCutoff η (permLinkConfig SU2Group σ U) (Function.update x 2 t) =
            monopoleCubeCutoff η U (permSitePull σ (Function.update x 2 t)) := fun U ↦ by
        unfold monopoleCubeCutoff; rw [torusCubeNormAction_perm_spatial σ (by decide)]
      simp_rw [h1, h2]
      rw [← ymExpect4D_shift0Conf SU2Group su2AdjWeightNorm β (N ∘ σ) j
        (fun U ↦ monopoleCubeCutoff η U (permSitePull σ x))]
      refine congrArg (ymExpect4D SU2Group su2AdjWeightNorm β (N ∘ σ)) (funext fun U ↦ ?_)
      unfold monopoleCubeCutoff; rw [torusCubeNormAction_shift0]
      have hx : shift0Site j (permSitePull σ x) = permSitePull σ (Function.update x 2 t) := by
        ext ν; fin_cases ν
        · change shift0Site j (permSitePull σ x) 0 = permSitePull σ (Function.update x 2 t) 0
          simp only [shift0Site, hcoord0, Function.update_self]
          exact hjt
        · simp [shift0Site, permSitePull_apply, hσ1]
        · simp [shift0Site, permSitePull_apply, hσ2]
        · simp [shift0Site, permSitePull_apply, hσ3]
      rw [hx]
    · change ZMod (N 3) at t
      change x 3 + (j : ZMod (N 3)) = t at hjt
      change ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x) =
        ymExpect4D SU2Group su2AdjWeightNorm β N
          (fun U ↦ monopoleCubeCutoff η U (Function.update x 3 t))
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
      let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
      have hcoord0 : ∀ z : Site4D N, permSitePull σ z 0 = z 3 := fun _ ↦ rfl
      have hσ1 : σ 1 = 1 := by decide
      have hσ2 : σ 2 = 2 := by decide
      have hσ3 : σ 3 = 0 := by decide
      rw [← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ
        (fun U ↦ monopoleCubeCutoff η U x),
        ← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ
        (fun U ↦ monopoleCubeCutoff η U (Function.update x 3 t))]
      rw [← ymExpect4D_shift0Conf SU2Group su2AdjWeightNorm β (N ∘ σ) j
        (fun U ↦ monopoleCubeCutoff η (permLinkConfig SU2Group σ U) x)]
      refine congrArg (ymExpect4D SU2Group su2AdjWeightNorm β (N ∘ σ)) (funext fun U ↦ ?_)
      have hsh3 : torusCubeNormAction (permLinkConfig SU2Group σ (shift0Conf j U)) x =
          torusCubeNormAction (permLinkConfig SU2Group σ U)
            (Function.update x 3 (x 3 + (j : ZMod (N 3)))) := by
        have hlink_sh : ∀ (y : Site4D N) (a : Fin 4), a ≠ 3 →
            permLinkConfig SU2Group σ (shift0Conf j U) (y, a) =
              permLinkConfig SU2Group σ U (Function.update y 3 (y 3 + (j : ZMod (N 3))), a) := by
          intro y a _
          have ha : σ (σ a) = a := Equiv.swap_apply_self 0 3 a
          have h1 := permLinkConfig_apply SU2Group σ (shift0Conf j U) y (σ a)
          have h2 := permLinkConfig_apply SU2Group σ U
            (Function.update y 3 (y 3 + (j : ZMod (N 3)))) (σ a)
          rw [ha] at h1 h2
          rw [h1, h2]
          unfold shift0Conf
          apply congrArg U
          refine Prod.ext ?_ rfl
          ext ν; fin_cases ν
          · change shift0Site j (permSitePull σ y) 0 =
              permSitePull σ (Function.update y 3 (y 3 + (j : ZMod (N 3)))) 0
            simp only [shift0Site, hcoord0, Function.update_self]
            rfl
          · simp [shift0Site, permSitePull_apply, hσ1]
          · simp [shift0Site, permSitePull_apply, hσ2]
          · simp [shift0Site, permSitePull_apply, hσ3]
        have hupd_sh : ∀ (y : Site4D N) (a : Fin 4), a ≠ 3 →
            Function.update (shiftSite4D y a) 3 (shiftSite4D y a 3 + (j : ZMod (N 3))) =
              shiftSite4D (Function.update y 3 (y 3 + (j : ZMod (N 3)))) a := by
          intro y a ha3
          ext ν
          by_cases hν3 : ν = 3
          · subst hν3; simp [shiftSite4D, ha3.symm]
          · by_cases hνa : ν = a
            · subst hνa; simp [shiftSite4D, hν3]
            · simp [shiftSite4D, hν3, hνa]
        unfold torusCubeNormAction
        apply congrArg cube3DNormAction
        unfold torusCube3DConfig
        simp only [hlink_sh _ 0 (by decide), hlink_sh _ 1 (by decide), hlink_sh _ 2 (by decide),
          hupd_sh _ 0 (by decide), hupd_sh _ 1 (by decide), hupd_sh _ 2 (by decide)]
      unfold monopoleCubeCutoff
      rw [hsh3, hjt]
  let x1 := Function.update x₀ 0 (y₀ 0)
  let x2 := Function.update x1 1 (y₀ 1)
  let x3 := Function.update x2 2 (y₀ 2)
  let x4 := Function.update x3 3 (y₀ 3)
  have hx4 : x4 = y₀ := by
    ext ν; fin_cases ν <;> simp [x4, x3, x2, x1]
  calc ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x₀)
      = ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x1) :=
        hshift_axis 0 x₀ (y₀ 0)
    _ = ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x2) :=
        hshift_axis 1 x1 (y₀ 1)
    _ = ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x3) :=
        hshift_axis 2 x2 (y₀ 2)
    _ = ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x4) :=
        hshift_axis 3 x3 (y₀ 3)
    _ = ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U y₀) := by
        rw [hx4]

/-- Dependent 4D torus site constructor `(t₀, t₁, t₂, t₃) ↦ Site4D N`. -/
def mkSite4D {N : Fin 4 → ℕ} (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
    (t₂ : ZMod (N 2)) (t₃ : ZMod (N 3)) : Site4D N
  | ⟨0, _⟩ => t₀
  | ⟨1, _⟩ => t₁
  | ⟨2, _⟩ => t₂
  | ⟨3, _⟩ => t₃

private lemma real_finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

/-- Every dyadic side `2 ^ k μ` is automatically `NeZero`. -/
instance instNeZeroPowTwo (k : Fin 4 → ℕ) (μ : Fin 4) : NeZero (2 ^ k μ) :=
  ⟨pow_ne_zero (k μ) two_ne_zero⟩

/-- **4D Chessboard Monopole-Cube Inequality (`ymExpect4D_chessboard_monopole_cube`):**
    On any dyadic 4-torus `N μ = 2 ^ k μ` (`∀ μ, 1 ≤ k μ`), letting
    `M := 2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1)` (half the lattice volume),
    `(E[cutoff(x₀)])^M ≤ E[∏_{t₀, t₁, t₂, j < 2^(k 3 - 1)} cutoff(t₀, t₁, t₂, 2j + 1)]`. -/
theorem ymExpect4D_chessboard_monopole_cube (k : Fin 4 → ℕ) (hk : ∀ μ, 1 ≤ k μ)
    (β η : ℝ) (x₀ : Site4D (fun μ ↦ 2 ^ k μ)) :
    (ymExpect4D SU2Group su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ)
        (fun U ↦ monopoleCubeCutoff η U x₀)) ^
        (2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1)) ≤
      ymExpect4D SU2Group su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ) (fun U ↦
        ∏ j ∈ Finset.range (2 ^ (k 3 - 1)),
          ∏ t₂ : ZMod (2 ^ k 2), ∏ t₁ : ZMod (2 ^ k 1), ∏ t₀ : ZMod (2 ^ k 0),
            monopoleCubeCutoff η U
              (mkSite4D (N := fun μ ↦ 2 ^ k μ) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (2 ^ k 3)))) := by
  let N : Fin 4 → ℕ := fun μ ↦ 2 ^ k μ
  let xBase : Site4D N := mkSite4D (N := N) 0 0 0 1
  change (ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U x₀)) ^
      (2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1)) ≤ _
  rw [ymExpect4D_monopoleCutoff_site_indep β η x₀ xBase]
  -- Step 0: Double along axis 0
  have hStep0 :
      (ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U xBase)) ^ (2 ^ k 0) ≤
      ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ t₀ : ZMod (N 0), monopoleCubeCutoff η U (mkSite4D (N := N) t₀ 0 0 1)) := by
    let g0 : (Link4D N → SU2Group) → ZMod (N 0) → ℝ :=
      fun U t₀ ↦ monopoleCubeCutoff η U (mkSite4D (N := N) t₀ 0 0 1)
    have hN0_even : N 0 = 2 * 2 ^ (k 0 - 1) := by
      change 2 ^ k 0 = _; cases h : k 0 with
      | zero => exact absurd h (by have := hk 0; omega)
      | succ m => simp [pow_succ']
    exact ymExpect4D_dyadic_slab_axis0 SU2Group (N := N) (k := k 0) rfl (hk 0)
      continuous_su2AdjWeightNorm su2AdjWeightNorm_conj su2AdjWeightNorm_inv β g0
      (fun t₀ ↦ continuous_monopoleCubeCutoff η _)
      (fun U t₀ ↦ monopoleCubeCutoff_nonneg η U _)
      (fun t ht U V hUV ↦ by
        unfold g0 monopoleCubeCutoff
        have hv : ((mkSite4D (N := N) (t : ZMod (N 0)) 0 0 1) 0).val < 2 ^ (k 0 - 1) := by
          change ((t : ZMod (N 0))).val < 2 ^ (k 0 - 1)
          rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
        rw [torusCubeNormAction_supp_axis0 hN0_even hv hUV])
      (fun U t₀ ↦ by
        unfold g0 monopoleCubeCutoff
        rw [torusCubeNormAction_refl0]
        have h0 : mkSite4D (N := N) t₀ 0 0 1 0 = t₀ := rfl
        have hu : Function.update (mkSite4D (N := N) t₀ 0 0 1) 0 (-t₀ - 1) =
            mkSite4D (N := N) (-t₀ - 1) 0 0 1 := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
      (fun U j t₀ ↦ by
        unfold g0 monopoleCubeCutoff
        rw [torusCubeNormAction_shift0]
        have hu : shift0Site j (mkSite4D (N := N) t₀ 0 0 1) =
            mkSite4D (N := N) (t₀ + (j : ZMod (N 0))) 0 0 1 := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
  -- Step 1: Double along axis 1 (via swap 0 1)
  have hStep1 :
      (ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ t₀ : ZMod (N 0), monopoleCubeCutoff η U (mkSite4D (N := N) t₀ 0 0 1))) ^
          (2 ^ k 1) ≤
      ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ 0 1)) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
    rw [← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ,
      ← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ]
    have hpull : ∀ (U : Link4D (N ∘ σ) → SU2Group) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)),
        monopoleCubeCutoff η (permLinkConfig SU2Group σ U) (mkSite4D (N := N) t₀ t₁ 0 1) =
          monopoleCubeCutoff η U (mkSite4D (N := N ∘ σ) t₁ t₀ 0 1) := by
      intro U t₀ t₁
      unfold monopoleCubeCutoff
      rw [torusCubeNormAction_perm_spatial σ (by decide)]
      have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ 0 1) =
          mkSite4D (N := N ∘ σ) t₁ t₀ 0 1 := by
        ext ν; fin_cases ν <;> rfl
      rw [hx]
    simp_rw [hpull]
    let g1 : (Link4D (N ∘ σ) → SU2Group) → ZMod ((N ∘ σ) 0) → ℝ :=
      fun U t₁ ↦ ∏ t₀ : ZMod ((N ∘ σ) 1), monopoleCubeCutoff η U (mkSite4D (N := N ∘ σ) t₁ t₀ 0 1)
    have hN1_even : (N ∘ σ) 0 = 2 * 2 ^ (k 1 - 1) := by
      change 2 ^ k 1 = _; cases h : k 1 with
      | zero => exact absurd h (by have := hk 1; omega)
      | succ m => simp [pow_succ']
    exact ymExpect4D_dyadic_slab_axis0 SU2Group (N := N ∘ σ) (k := k 1) rfl (hk 1)
      continuous_su2AdjWeightNorm su2AdjWeightNorm_conj su2AdjWeightNorm_inv β g1
      (fun t₁ ↦ continuous_finsetProd _ fun t₀ _ ↦ continuous_monopoleCubeCutoff η _)
      (fun U t₁ ↦ Finset.prod_nonneg fun t₀ _ ↦ monopoleCubeCutoff_nonneg η U _)
      (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
        unfold monopoleCubeCutoff
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₀ 0 1) 0).val < 2 ^ (k 1 - 1) := by
          change ((t : ZMod ((N ∘ σ) 0))).val < 2 ^ (k 1 - 1)
          rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
        rw [torusCubeNormAction_supp_axis0 hN1_even hv hUV])
      (fun U t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
        unfold monopoleCubeCutoff
        rw [torusCubeNormAction_refl0]
        have h0 : mkSite4D (N := N ∘ σ) t₁ t₀ 0 1 0 = t₁ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₁ t₀ 0 1) 0 (-t₁ - 1) =
            mkSite4D (N := N ∘ σ) (-t₁ - 1) t₀ 0 1 := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
      (fun U j t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
        unfold monopoleCubeCutoff
        rw [torusCubeNormAction_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₁ t₀ 0 1) =
            mkSite4D (N := N ∘ σ) (t₁ + (j : ZMod ((N ∘ σ) 0))) t₀ 0 1 := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
  -- Step 2: Double along axis 2 (via swap 0 2)
  have hStep2 :
      (ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ 0 1))) ^ (2 ^ k 2) ≤
      ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ t₂ 1)) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
    rw [← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ,
      ← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ]
    have hpull : ∀ (U : Link4D (N ∘ σ) → SU2Group) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)) (t₂ : ZMod (N 2)),
        monopoleCubeCutoff η (permLinkConfig SU2Group σ U) (mkSite4D (N := N) t₀ t₁ t₂ 1) =
          monopoleCubeCutoff η U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) := by
      intro U t₀ t₁ t₂
      unfold monopoleCubeCutoff
      rw [torusCubeNormAction_perm_spatial σ (by decide)]
      have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ 1) =
          mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1 := by
        ext ν; fin_cases ν <;> rfl
      rw [hx]
    simp_rw [hpull]
    let g2 : (Link4D (N ∘ σ) → SU2Group) → ZMod ((N ∘ σ) 0) → ℝ :=
      fun U t₂ ↦ ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 2),
        monopoleCubeCutoff η U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1)
    have hN2_even : (N ∘ σ) 0 = 2 * 2 ^ (k 2 - 1) := by
      change 2 ^ k 2 = _; cases h : k 2 with
      | zero => exact absurd h (by have := hk 2; omega)
      | succ m => simp [pow_succ']
    exact ymExpect4D_dyadic_slab_axis0 SU2Group (N := N ∘ σ) (k := k 2) rfl (hk 2)
      continuous_su2AdjWeightNorm su2AdjWeightNorm_conj su2AdjWeightNorm_inv β g2
      (fun t₂ ↦ continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun t₀ _ ↦
        continuous_monopoleCubeCutoff η _)
      (fun U t₂ ↦ Finset.prod_nonneg fun t₁ _ ↦ Finset.prod_nonneg fun t₀ _ ↦
        monopoleCubeCutoff_nonneg η U _)
      (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
        unfold monopoleCubeCutoff
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁ t₀ 1) 0).val < 2 ^ (k 2 - 1) := by
          change ((t : ZMod ((N ∘ σ) 0))).val < 2 ^ (k 2 - 1)
          rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
        rw [torusCubeNormAction_supp_axis0 hN2_even hv hUV])
      (fun U t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
        unfold monopoleCubeCutoff
        rw [torusCubeNormAction_refl0]
        have h0 : mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1 0 = t₂ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) 0 (-t₂ - 1) =
            mkSite4D (N := N ∘ σ) (-t₂ - 1) t₁ t₀ 1 := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
      (fun U j t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
        unfold monopoleCubeCutoff
        rw [torusCubeNormAction_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) =
            mkSite4D (N := N ∘ σ) (t₂ + (j : ZMod ((N ∘ σ) 0))) t₁ t₀ 1 := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
  -- Step 3: Double odd slices along axis 3 (via swap 0 3)
  have hStep3 :
      (ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ t₂ 1))) ^ (2 ^ (k 3 - 1)) ≤
      ymExpect4D SU2Group su2AdjWeightNorm β N
        (fun U ↦ ∏ j ∈ Finset.range (2 ^ (k 3 - 1)),
          ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
            monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)))) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
    have hN3_even : N 3 = 2 * 2 ^ (k 3 - 1) := by
      change 2 ^ k 3 = _; cases h : k 3 with
      | zero => exact absurd h (by have := hk 3; omega)
      | succ m => simp [pow_succ']
    obtain ⟨hsupp3, hrefl3, hshift3⟩ :=
      torusCubeNormAction_swap03_properties (N := N) (2 ^ (k 3 - 1))
    rw [← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ,
      ← ymExpect4D_perm_axes SU2Group su2AdjWeightNorm_inv β N σ]
    let g3 : (Link4D (N ∘ σ) → SU2Group) → ZMod ((N ∘ σ) 0) → ℝ :=
      fun U t₃ ↦ ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        monopoleCubeCutoff η (permLinkConfig SU2Group σ U) (mkSite4D (N := N) t₀ t₁ t₂ t₃)
    have hcont_perm : Continuous (permLinkConfig SU2Group (N := N) σ) := by
      refine continuous_pi fun ⟨y, μ⟩ ↦ ?_
      have heval : (fun U : Link4D (N ∘ σ) → SU2Group ↦ permLinkConfig SU2Group σ U (y, μ)) =
          fun U ↦ U (permSitePull σ y, σ μ) := funext fun U ↦ by
        have hμ : σ (σ μ) = μ := Equiv.swap_apply_self 0 3 μ
        simpa [hμ] using permLinkConfig_apply SU2Group σ U y (σ μ)
      rw [heval]
      exact continuous_apply (A := fun _ : Link4D (N ∘ σ) ↦ SU2Group) _
    exact ymExpect4D_dyadic_odd_slice_axis0 SU2Group (N := N ∘ σ) (k := k 3) rfl (hk 3)
      continuous_su2AdjWeightNorm su2AdjWeightNorm_conj su2AdjWeightNorm_inv β g3
      (fun t₃ ↦ continuous_finsetProd _ fun t₂ _ ↦ continuous_finsetProd _ fun t₁ _ ↦
        continuous_finsetProd _ fun t₀ _ ↦ (continuous_monopoleCubeCutoff η _).comp hcont_perm)
      (fun U t₃ ↦ Finset.prod_nonneg fun t₂ _ ↦ Finset.prod_nonneg fun t₁ _ ↦
        Finset.prod_nonneg fun t₀ _ ↦ monopoleCubeCutoff_nonneg η _ _)
      (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ by
          change monopoleCubeCutoff η (permLinkConfig SU2Group (Equiv.swap 0 3) U)
              (mkSite4D (N := N) t₀ t₁ t₂ (t : ZMod (N 3))) =
            monopoleCubeCutoff η (permLinkConfig SU2Group (Equiv.swap 0 3) V)
              (mkSite4D (N := N) t₀ t₁ t₂ (t : ZMod (N 3)))
          unfold monopoleCubeCutoff
          have hv : ((mkSite4D (N := N) t₀ t₁ t₂ (t : ZMod (N 3))) 3).val ≤ 2 ^ (k 3 - 1) := by
            change ((t : ZMod (N 3))).val ≤ 2 ^ (k 3 - 1)
            have hlt : t < N 3 := by
              have hp : 0 < 2 ^ (k 3 - 1) := by positivity
              omega
            rw [ZMod.val_natCast_of_lt hlt]; exact ht
          rw [hsupp3 U V (mkSite4D (N := N) t₀ t₁ t₂ (t : ZMod (N 3))) hv hUV])
      (fun U t₃ ↦ Finset.prod_congr rfl fun t₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ by
          let t₃' : ZMod (N 3) := t₃
          change monopoleCubeCutoff η (permLinkConfig SU2Group (Equiv.swap 0 3) (reflLinkConfig0 U))
              (mkSite4D (N := N) t₀ t₁ t₂ t₃') =
            monopoleCubeCutoff η (permLinkConfig SU2Group (Equiv.swap 0 3) U)
              (mkSite4D (N := N) t₀ t₁ t₂ (-t₃'))
          unfold monopoleCubeCutoff
          rw [hrefl3 U (mkSite4D (N := N) t₀ t₁ t₂ t₃')]
          have h3 : mkSite4D (N := N) t₀ t₁ t₂ t₃' 3 = t₃' := rfl
          have hu : Function.update (mkSite4D (N := N) t₀ t₁ t₂ t₃') 3 (-t₃') =
              mkSite4D (N := N) t₀ t₁ t₂ (-t₃') := by
            ext ν; fin_cases ν <;> simp [mkSite4D]
          rw [h3, hu])
      (fun U j t₃ ↦ Finset.prod_congr rfl fun t₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
        Finset.prod_congr rfl fun t₀ _ ↦ by
          let t₃' : ZMod (N 3) := t₃
          change monopoleCubeCutoff η (permLinkConfig SU2Group (Equiv.swap 0 3) (shift0Conf j U))
              (mkSite4D (N := N) t₀ t₁ t₂ t₃') =
            monopoleCubeCutoff η (permLinkConfig SU2Group (Equiv.swap 0 3) U)
              (mkSite4D (N := N) t₀ t₁ t₂ (t₃' + (j : ZMod (N 3))))
          unfold monopoleCubeCutoff
          rw [hshift3 U j (mkSite4D (N := N) t₀ t₁ t₂ t₃')]
          have h3 : mkSite4D (N := N) t₀ t₁ t₂ t₃' 3 = t₃' := rfl
          have hu : Function.update (mkSite4D (N := N) t₀ t₁ t₂ t₃') 3 (t₃' + (j : ZMod (N 3))) =
              mkSite4D (N := N) t₀ t₁ t₂ (t₃' + (j : ZMod (N 3))) := by
            ext ν; fin_cases ν <;> simp [mkSite4D]
          rw [h3, hu])
  -- Chain Steps 0, 1, 2, 3 together!
  have hE0_nn : 0 ≤ ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U xBase) :=
    ymExpect4D_nonneg SU2Group continuous_su2AdjWeightNorm β N fun U ↦ monopoleCubeCutoff_nonneg η U _
  have hE1_nn : 0 ≤ ymExpect4D SU2Group su2AdjWeightNorm β N
      (fun U ↦ ∏ t₀ : ZMod (N 0), monopoleCubeCutoff η U (mkSite4D (N := N) t₀ 0 0 1)) :=
    ymExpect4D_nonneg SU2Group continuous_su2AdjWeightNorm β N fun U ↦
      Finset.prod_nonneg fun _ _ ↦ monopoleCubeCutoff_nonneg η U _
  have hE2_nn : 0 ≤ ymExpect4D SU2Group su2AdjWeightNorm β N
      (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ 0 1)) :=
    ymExpect4D_nonneg SU2Group continuous_su2AdjWeightNorm β N fun U ↦
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ monopoleCubeCutoff_nonneg η U _
  calc (ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U xBase)) ^
          (2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1))
      = ((((ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff η U xBase)) ^
            (2 ^ k 0)) ^ (2 ^ k 1)) ^ (2 ^ k 2)) ^ (2 ^ (k 3 - 1)) := by
          simp only [← pow_mul]
    _ ≤ (((ymExpect4D SU2Group su2AdjWeightNorm β N
            (fun U ↦ ∏ t₀ : ZMod (N 0), monopoleCubeCutoff η U (mkSite4D (N := N) t₀ 0 0 1))) ^
            (2 ^ k 1)) ^ (2 ^ k 2)) ^ (2 ^ (k 3 - 1)) :=
          pow_le_pow_left₀ (pow_nonneg (pow_nonneg (pow_nonneg hE0_nn _) _) _)
            (pow_le_pow_left₀ (pow_nonneg (pow_nonneg hE0_nn _) _)
              (pow_le_pow_left₀ (pow_nonneg hE0_nn _) hStep0 _) _) _
    _ ≤ ((ymExpect4D SU2Group su2AdjWeightNorm β N
            (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
              monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ 0 1))) ^ (2 ^ k 2)) ^ (2 ^ (k 3 - 1)) :=
          pow_le_pow_left₀ (pow_nonneg (pow_nonneg hE1_nn _) _)
            (pow_le_pow_left₀ (pow_nonneg hE1_nn _) hStep1 _) _
    _ ≤ (ymExpect4D SU2Group su2AdjWeightNorm β N
            (fun U ↦ ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
              monopoleCubeCutoff η U (mkSite4D (N := N) t₀ t₁ t₂ 1))) ^ (2 ^ (k 3 - 1)) :=
          pow_le_pow_left₀ (pow_nonneg hE2_nn _) hStep2 _
    _ ≤ ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦
          ∏ j ∈ Finset.range (2 ^ (k 3 - 1)),
            ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
              monopoleCubeCutoff η U
                (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)))) := hStep3

/-- Exact double-counting of `(0,1), (0,2), (1,2)` plaquettes over odd axis-3 slices:
    `∑_{j < 2^(k 3 - 1)} ∑_{t₀, t₁, t₂} torusCubeNormAction U (mkSite4D t₀ t₁ t₂ (2j+1)) ≤ 2 * ∑_p s_adj(U_p)`. -/
private lemma odd_slice_cube_action_sum_le_two_mul_total (k : Fin 4 → ℕ) (hk : ∀ μ, 1 ≤ k μ)
    (U : Link4D (fun μ ↦ 2 ^ k μ) → SU2Group) :
    (∑ j ∈ Finset.range (2 ^ (k 3 - 1)),
      ∑ t₂ : ZMod (2 ^ k 2), ∑ t₁ : ZMod (2 ^ k 1), ∑ t₀ : ZMod (2 ^ k 0),
        torusCubeNormAction U
          (mkSite4D (N := fun μ ↦ 2 ^ k μ) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (2 ^ k 3)))) ≤
    2 * ∑ p : Plaquette4D (fun μ ↦ 2 ^ k μ), su2AdjointPlaqAction (plaquetteHolonomy4D U p) := by
  let N : Fin 4 → ℕ := fun μ ↦ 2 ^ k μ
  have hN3_even : N 3 = 2 * 2 ^ (k 3 - 1) := by
    change 2 ^ k 3 = _; cases h : k 3 with
    | zero => exact absurd h (by have := hk 3; omega)
    | succ m => simp [pow_succ']
  let pl01 : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} := ⟨(0, 1), by decide⟩
  let pl02 : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} := ⟨(0, 2), by decide⟩
  let pl12 : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} := ⟨(1, 2), by decide⟩
  have hslice_eq : ∀ t₃ : ZMod (N 3),
      (∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        torusCubeNormAction U (mkSite4D (N := N) t₀ t₁ t₂ t₃)) =
      2 * ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12))) := by
    intro t₃
    have hsh0 : ∀ (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)) (t₂ : ZMod (N 2)),
        shiftSite4D (mkSite4D (N := N) t₀ t₁ t₂ t₃) 0 = mkSite4D (N := N) (t₀ + 1) t₁ t₂ t₃ := by
      intro t₀ t₁ t₂; ext ν; fin_cases ν <;> simp [shiftSite4D, mkSite4D]
    have hsh1 : ∀ (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)) (t₂ : ZMod (N 2)),
        shiftSite4D (mkSite4D (N := N) t₀ t₁ t₂ t₃) 1 = mkSite4D (N := N) t₀ (t₁ + 1) t₂ t₃ := by
      intro t₀ t₁ t₂; ext ν; fin_cases ν <;> simp [shiftSite4D, mkSite4D]
    have hsh2 : ∀ (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)) (t₂ : ZMod (N 2)),
        shiftSite4D (mkSite4D (N := N) t₀ t₁ t₂ t₃) 2 = mkSite4D (N := N) t₀ t₁ (t₂ + 1) t₃ := by
      intro t₀ t₁ t₂; ext ν; fin_cases ν <;> simp [shiftSite4D, mkSite4D]
    simp_rw [torusCubeNormAction_eq_sum6, hsh0, hsh1, hsh2]
    have hs01 : (∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ (t₂ + 1) t₃, pl01))) =
        ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
          su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 2)))
        (fun t₂ ↦ ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
          su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)))
    have hs02 : (∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ (t₁ + 1) t₂ t₃, pl02))) =
        ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
          su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) :=
      Finset.sum_congr rfl fun t₂ _ ↦ Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 1)))
        (fun t₁ ↦ ∑ t₀ : ZMod (N 0),
          su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)))
    have hs12 : (∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) (t₀ + 1) t₁ t₂ t₃, pl12))) =
        ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
          su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12)) :=
      Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦
        Equiv.sum_comp (Equiv.addRight (1 : ZMod (N 0)))
          (fun t₀ ↦ su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12)))
    simp only [Finset.sum_add_distrib]
    linarith [hs01, hs02, hs12]
  change (∑ j ∈ Finset.range (2 ^ (k 3 - 1)),
      ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        torusCubeNormAction U (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)))) ≤ _
  simp_rw [hslice_eq]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let S3 : Finset (ZMod (N 3)) :=
    (Finset.range (2 ^ (k 3 - 1))).image (fun j ↦ ((2 * j + 1 : ℕ) : ZMod (N 3)))
  have hinj : Set.InjOn (fun j : ℕ ↦ ((2 * j + 1 : ℕ) : ZMod (N 3)))
      (Finset.range (2 ^ (k 3 - 1)) : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hva : 2 * a + 1 < N 3 := by omega
    have hvb : 2 * b + 1 < N 3 := by omega
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt hva, ZMod.val_natCast_of_lt hvb] at hv
    omega
  have himg : (∑ j ∈ Finset.range (2 ^ (k 3 - 1)),
      ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)), pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)), pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)), pl12)))) =
      ∑ t₃ ∈ S3, ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12))) :=
    (Finset.sum_image (f := fun t₃ : ZMod (N 3) ↦
      ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12))))
      (fun a ha b hb hab ↦ hinj ha hb hab)).symm
  rw [himg]
  have hle_all3 : (∑ t₃ ∈ S3, ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12)))) ≤
      ∑ t₃ : ZMod (N 3), ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S3) fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        add_nonneg (add_nonneg (su2AdjointPlaqAction_nonneg _) (su2AdjointPlaqAction_nonneg _))
          (su2AdjointPlaqAction_nonneg _)
  refine hle_all3.trans ?_
  let eSite : (ZMod (N 3) × ZMod (N 2) × ZMod (N 1) × ZMod (N 0)) ≃ Site4D N := {
    toFun := fun ⟨t₃, t₂, t₁, t₀⟩ ↦ mkSite4D (N := N) t₀ t₁ t₂ t₃
    invFun := fun x ↦ (x 3, x 2, x 1, x 0)
    left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
    right_inv := fun x ↦ by ext ν; fin_cases ν <;> rfl
  }
  have hsite_sum :
      (∑ t₃ : ZMod (N 3), ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (mkSite4D (N := N) t₀ t₁ t₂ t₃, pl12)))) =
      ∑ x : Site4D N,
        (su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl01)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl02)) +
         su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl12))) := by
    rw [← Equiv.sum_comp eSite]
    simp_rw [Fintype.sum_prod_type]
    rfl
  rw [hsite_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsub : ({pl01, pl02, pl12} : Finset {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hle_pl := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun pl : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} ↦
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl)))
    (fun _ _ _ ↦ su2AdjointPlaqAction_nonneg _)
  have htri : (∑ pl ∈ ({pl01, pl02, pl12} : Finset {pq : Fin 4 × Fin 4 // pq.1 < pq.2}),
        su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl))) =
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl01)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl02)) +
      su2AdjointPlaqAction (plaquetteHolonomy4D U (x, pl12)) := by
    have h12 : pl01 ≠ pl02 := by decide
    have h13 : pl01 ≠ pl12 := by decide
    have h23 : pl02 ≠ pl12 := by decide
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    ring
  linarith

/-- Positive Haar small-ball probability `p_δ = μ_Haar({u ∈ SU(2) | su2Angle u < δ}) > 0` for `0 < δ`. -/
def su2HaarBallProb (δ : ℝ) : ℝ :=
  (probHaar SU2Group).real {u : SU2Group | su2Angle u < δ}

lemma su2HaarBallProb_pos {δ : ℝ} (hδ : 0 < δ) : 0 < su2HaarBallProb δ := by
  unfold su2HaarBallProb
  have hopen : IsOpen {u : SU2Group | su2Angle u < δ} :=
    isOpen_lt continuous_su2Angle continuous_const
  have h1 : (1 : SU2Group) ∈ {u : SU2Group | su2Angle u < δ} := by
    change su2Angle 1 < δ; rw [su2Angle_one]; exact hδ
  exact ENNReal.toReal_pos (hopen.measure_pos (probHaar SU2Group) ⟨1, h1⟩).ne' (measure_ne_top _ _)

/-- Haar small-ball lower bound on the periodic-torus `SO(3)` partition function:
    `wilsonPartition4D SU2Group su2AdjWeightNorm β N ≥ (p_δ ^ 8 * exp(-β * 192 * δ^2)) ^ M`. -/
private lemma wilsonPartition4D_so3_haar_ball_lower_bound (k : Fin 4 → ℕ) (hk : ∀ μ, 1 ≤ k μ)
    {β δ : ℝ} (hβ : 0 ≤ β) :
    (su2HaarBallProb δ ^ 8 * Real.exp (-β * (192 * δ ^ 2))) ^
        (2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1)) ≤
      wilsonPartition4D SU2Group su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ) := by
  let N : Fin 4 → ℕ := fun μ ↦ 2 ^ k μ
  let M : ℕ := 2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1)
  have hN3_even : N 3 = 2 * 2 ^ (k 3 - 1) := by
    change 2 ^ k 3 = _; cases h : k 3 with
    | zero => exact absurd h (by have := hk 3; omega)
    | succ m => simp [pow_succ']
  have hcardSite : Fintype.card (Site4D N) = 2 * M := by
    change Fintype.card ((μ : Fin 4) → ZMod (N μ)) = 2 * M
    rw [Fintype.card_pi]
    simp only [ZMod.card, Fin.prod_univ_four]
    dsimp only [M]; rw [hN3_even]; ring
  have hcardLink : Fintype.card (Link4D N) = 8 * M := by
    change Fintype.card (Site4D N × Fin 4) = 8 * M
    rw [Fintype.card_prod, hcardSite, Fintype.card_fin]; ring
  have hcardPlaq : Fintype.card (Plaquette4D N) = 12 * M := by
    change Fintype.card (Site4D N × {pq : Fin 4 × Fin 4 // pq.1 < pq.2}) = 12 * M
    rw [Fintype.card_prod, hcardSite]
    have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    rw [h6]; ring
  let Bδ : Set SU2Group := {u : SU2Group | su2Angle u < δ}
  have hBδ_open : IsOpen Bδ := isOpen_lt continuous_su2Angle continuous_const
  let Ωδ : Set (Link4D N → SU2Group) := Set.univ.pi (fun _ : Link4D N ↦ Bδ)
  have hΩδ_meas : MeasurableSet Ωδ := MeasurableSet.univ_pi fun _ ↦ hBδ_open.measurableSet
  have hΩδ_vol : (linkHaar4D SU2Group N).real Ωδ = (su2HaarBallProb δ ^ 8) ^ M := by
    unfold linkHaar4D Ωδ su2HaarBallProb
    rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
      hcardLink, pow_mul]
    rfl
  have hbolt_ge : ∀ U ∈ Ωδ, Real.exp (-β * (192 * δ ^ 2)) ^ M ≤
      wilsonBoltzmann4D su2AdjWeightNorm β U := by
    intro U hU
    rw [← Real.exp_nat_mul]
    unfold wilsonBoltzmann4D wilsonAction4D
    apply Real.exp_le_exp.mpr
    have hplaq_le : ∀ p : Plaquette4D N,
        su2AdjointPlaqAction (plaquetteHolonomy4D U p) ≤ 16 * δ ^ 2 := by
      intro p
      have h1 : su2Angle (U (p.1, p.2.1.1)) < δ := hU _ (Set.mem_univ _)
      have h2 : su2Angle (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)) < δ := hU _ (Set.mem_univ _)
      have h3 : su2Angle (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹ < δ := by
        rw [su2Angle_inv]; exact hU _ (Set.mem_univ _)
      have h4 : su2Angle (U (p.1, p.2.1.2))⁻¹ < δ := by
        rw [su2Angle_inv]; exact hU _ (Set.mem_univ _)
      have hang : su2Angle (plaquetteHolonomy4D U p) ≤ 4 * δ := by
        unfold plaquetteHolonomy4D
        have t1 := su2_angle_mul_le
          (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2) *
            (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹)
          (U (p.1, p.2.1.2))⁻¹
        have t2 := su2_angle_mul_le
          (U (p.1, p.2.1.1) * U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
          (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))⁻¹
        have t3 := su2_angle_mul_le (U (p.1, p.2.1.1)) (U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        linarith
      calc su2AdjointPlaqAction (plaquetteHolonomy4D U p)
          ≤ su2Angle (plaquetteHolonomy4D U p) ^ 2 := su2AdjointPlaqAction_le_sq_angle _
        _ ≤ (4 * δ) ^ 2 := pow_le_pow_left₀ (su2Angle_nonneg _) hang 2
        _ = 16 * δ ^ 2 := by ring
    have hsum_le : ∑ p : Plaquette4D N, su2AdjointPlaqAction (plaquetteHolonomy4D U p) ≤
        (M : ℝ) * (192 * δ ^ 2) := by
      calc ∑ p : Plaquette4D N, su2AdjointPlaqAction (plaquetteHolonomy4D U p)
          ≤ ∑ _p : Plaquette4D N, (16 * δ ^ 2) := Finset.sum_le_sum fun p _ ↦ hplaq_le p
        _ = (Fintype.card (Plaquette4D N) : ℝ) * (16 * δ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (M : ℝ) * (192 * δ ^ 2) := by rw [hcardPlaq]; push_cast; ring
    have hneg_sum : ∑ p : Plaquette4D N, su2AdjWeightNorm (plaquetteHolonomy4D U p) =
        -∑ p : Plaquette4D N, su2AdjointPlaqAction (plaquetteHolonomy4D U p) := by
      unfold su2AdjWeightNorm; simp only [Finset.sum_neg_distrib]
    rw [hneg_sum]
    nlinarith
  unfold wilsonPartition4D
  have hint_bolt : Integrable (wilsonBoltzmann4D su2AdjWeightNorm β) (linkHaar4D SU2Group N) :=
    integrable_continuous_linkHaar4D SU2Group
      (continuous_wilsonBoltzmann4D SU2Group continuous_su2AdjWeightNorm β)
  calc (su2HaarBallProb δ ^ 8 * Real.exp (-β * (192 * δ ^ 2))) ^ M
      = (su2HaarBallProb δ ^ 8) ^ M * Real.exp (-β * (192 * δ ^ 2)) ^ M := mul_pow _ _ M
    _ = ∫ _U in Ωδ, Real.exp (-β * (192 * δ ^ 2)) ^ M ∂(linkHaar4D SU2Group N) := by
        rw [setIntegral_const, hΩδ_vol, smul_eq_mul]
    _ ≤ ∫ U in Ωδ, wilsonBoltzmann4D su2AdjWeightNorm β U ∂(linkHaar4D SU2Group N) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hint_bolt.integrableOn hΩδ_meas hbolt_ge
    _ ≤ ∫ U : Link4D N → SU2Group, wilsonBoltzmann4D su2AdjWeightNorm β U ∂(linkHaar4D SU2Group N) :=
        setIntegral_le_integral hint_bolt (Filter.Eventually.of_forall fun U ↦
          (wilsonBoltzmann4D_pos _ _ U).le)

/-- **Audit Finding F4 — Volume-Uniform Periodic-Torus `SO(3)` Monopole-Cube Peierls Bound
    (`wilson4D_so3_monopole_cube_peierls_bound`):**
    For EVERY `ε > 0`, there exists an explicit Haar small-ball constant `C > 0` INDEPENDENT of
    all dyadic torus sizes `k : Fin 4 → ℕ` (`∀ μ, 1 ≤ k μ`) and all couplings `β ≥ 0` such that
    for EVERY base site `x₀`, the continuous monopole-cube cutoff (which equals `1` on EVERY
    weak or strict `Z_2`-monopole cube!) satisfies:
      `ymExpect4D SU2Group su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ) (monopoleCubeCutoff ε · x₀) ≤ C * exp(-β * ((23 - 5√5)/16 - ε))`. -/
theorem wilson4D_so3_monopole_cube_peierls_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 4 → ℕ), (∀ μ, 1 ≤ k μ) → ∀ {β : ℝ}, 0 ≤ β →
      ∀ x₀ : Site4D (fun μ ↦ 2 ^ k μ),
        ymExpect4D SU2Group su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ)
            (fun U ↦ monopoleCubeCutoff ε U x₀) ≤
          C * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 16 - ε)) := by
  let δ : ℝ := Real.sqrt (ε / 384)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : 192 * δ ^ 2 = ε / 2 := by
    dsimp only [δ]; rw [Real.sq_sqrt (by positivity)]; ring
  have hp_pos : 0 < su2HaarBallProb δ := su2HaarBallProb_pos hδ_pos
  refine ⟨(su2HaarBallProb δ ^ 8)⁻¹, inv_pos.mpr (pow_pos hp_pos 8), ?_⟩
  intro k hk β hβ x₀
  let N : Fin 4 → ℕ := fun μ ↦ 2 ^ k μ
  let M : ℕ := 2 ^ k 0 * 2 ^ k 1 * 2 ^ k 2 * 2 ^ (k 3 - 1)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_ne : M ≠ 0 := hM_pos.ne'
  -- Step 1: 4D chessboard bound
  have hchess := ymExpect4D_chessboard_monopole_cube k hk β ε x₀
  -- Step 2: Numerator upper bound on the chessboard product support
  let P_odd : (Link4D N → SU2Group) → ℝ := fun U ↦
    ∏ j ∈ Finset.range (2 ^ (k 3 - 1)),
      ∏ t₂ : ZMod (N 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
        monopoleCubeCutoff ε U (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3)))
  have hP_le1 : ∀ U, P_odd U ≤ 1 := fun U ↦
    real_finset_prod_le_one _ _
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ monopoleCubeCutoff_nonneg ε U _)
      (fun _ _ ↦ real_finset_prod_le_one _ _
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          monopoleCubeCutoff_nonneg ε U _)
        (fun _ _ ↦ real_finset_prod_le_one _ _
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ monopoleCubeCutoff_nonneg ε U _)
          (fun _ _ ↦ real_finset_prod_le_one _ _
            (fun _ _ ↦ monopoleCubeCutoff_nonneg ε U _)
            (fun _ _ ↦ monopoleCubeCutoff_le_one ε U _))))
  have hnum_pt : ∀ U : Link4D N → SU2Group,
      wilsonBoltzmann4D su2AdjWeightNorm β U * P_odd U ≤
        Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M := by
    intro U
    by_cases hP0 : P_odd U = 0
    · rw [hP0, mul_zero]; exact pow_nonneg (Real.exp_pos _).le M
    · have hfac_pos : ∀ j ∈ Finset.range (2 ^ (k 3 - 1)),
          ∀ (t₂ : ZMod (N 2)) (t₁ : ZMod (N 1)) (t₀ : ZMod (N 0)),
            0 < monopoleCubeCutoff ε U
              (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3))) := by
        intro j hj t₂ t₁ t₀
        by_contra hle
        push Not at hle
        have hzero : monopoleCubeCutoff ε U
            (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3))) = 0 :=
          le_antisymm hle (monopoleCubeCutoff_nonneg ε U _)
        have hpz : P_odd U = 0 := by
          dsimp only [P_odd]
          refine Finset.prod_eq_zero hj ?_
          refine Finset.prod_eq_zero (Finset.mem_univ t₂) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ t₁) ?_
          exact Finset.prod_eq_zero (Finset.mem_univ t₀) hzero
        exact hP0 hpz
      have hsum_ge : (M : ℝ) * (so3MonopoleMin - ε) ≤
          ∑ j ∈ Finset.range (2 ^ (k 3 - 1)),
            ∑ t₂ : ZMod (N 2), ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
              torusCubeNormAction U
                (mkSite4D (N := N) t₀ t₁ t₂ ((2 * j + 1 : ℕ) : ZMod (N 3))) := by
        have hconst : (M : ℝ) * (so3MonopoleMin - ε) =
            ∑ _j ∈ Finset.range (2 ^ (k 3 - 1)),
              ∑ _t₂ : ZMod (N 2), ∑ _t₁ : ZMod (N 1), ∑ _t₀ : ZMod (N 0),
                (so3MonopoleMin - ε) := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          dsimp only [M, N]; push_cast; ring
        rw [hconst]
        exact Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun t₂ _ ↦
          Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₀ _ ↦
            torusCubeNormAction_ge_of_cutoff_pos hε (hfac_pos j hj t₂ t₁ t₀)
      have hdc := odd_slice_cube_action_sum_le_two_mul_total k hk U
      have htot_ge : (M : ℝ) * ((so3MonopoleMin - ε) / 2) ≤
          ∑ p : Plaquette4D N, su2AdjointPlaqAction (plaquetteHolonomy4D U p) := by linarith
      have hbolt_le : wilsonBoltzmann4D su2AdjWeightNorm β U ≤
          Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M := by
        rw [← Real.exp_nat_mul]
        unfold wilsonBoltzmann4D wilsonAction4D
        apply Real.exp_le_exp.mpr
        have hneg : ∑ p : Plaquette4D N, su2AdjWeightNorm (plaquetteHolonomy4D U p) =
            -∑ p : Plaquette4D N, su2AdjointPlaqAction (plaquetteHolonomy4D U p) := by
          unfold su2AdjWeightNorm; simp only [Finset.sum_neg_distrib]
        rw [hneg]; nlinarith
      calc wilsonBoltzmann4D su2AdjWeightNorm β U * P_odd U
          ≤ wilsonBoltzmann4D su2AdjWeightNorm β U * 1 :=
            mul_le_mul_of_nonneg_left (hP_le1 U) (wilsonBoltzmann4D_pos _ _ U).le
        _ = wilsonBoltzmann4D su2AdjWeightNorm β U := mul_one _
        _ ≤ Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M := hbolt_le
  have hP_cont : Continuous P_odd :=
    continuous_finsetProd _ fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦
      continuous_finsetProd _ fun _ _ ↦ continuous_finsetProd _ fun _ _ ↦
        continuous_monopoleCubeCutoff ε _
  have hnum_le : (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D su2AdjWeightNorm β U * P_odd U ∂(linkHaar4D SU2Group N)) ≤
      Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M := by
    calc (∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D su2AdjWeightNorm β U * P_odd U ∂(linkHaar4D SU2Group N))
        ≤ ∫ _U : Link4D N → SU2Group,
            Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M ∂(linkHaar4D SU2Group N) :=
          integral_mono (integrable_boltzmann_mul SU2Group continuous_su2AdjWeightNorm β N hP_cont)
            (integrable_const _) hnum_pt
      _ = Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M := by
          rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  -- Step 3: Divide by Haar small-ball lower bound on Z and cancel M-th power!
  have hden_ge := wilsonPartition4D_so3_haar_ball_lower_bound k hk hβ (δ := δ)
  have hden_pos : 0 < (su2HaarBallProb δ ^ 8 * Real.exp (-β * (192 * δ ^ 2))) ^ M :=
    pow_pos (mul_pos (pow_pos hp_pos 8) (Real.exp_pos _)) M
  have hpow_le :
      (ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff ε U x₀)) ^ M ≤
      ((su2HaarBallProb δ ^ 8)⁻¹ * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 16 - ε))) ^ M := by
    have hdiv : ymExpect4D SU2Group su2AdjWeightNorm β N P_odd ≤
        Real.exp (-β * ((so3MonopoleMin - ε) / 2)) ^ M /
          (su2HaarBallProb δ ^ 8 * Real.exp (-β * (192 * δ ^ 2))) ^ M := by
      unfold ymExpect4D
      exact div_le_div₀ (pow_nonneg (Real.exp_pos _).le M) hnum_le hden_pos hden_ge
    refine hchess.trans (hdiv.trans_eq ?_)
    rw [← div_pow]
    refine congrArg (· ^ M) ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, ← mul_assoc,
      mul_comm (Real.exp _) ((su2HaarBallProb δ ^ 8)⁻¹), mul_assoc, ← Real.exp_add]
    refine congrArg ((su2HaarBallProb δ ^ 8)⁻¹ * Real.exp ·) ?_
    unfold so3MonopoleMin
    rw [hδ_sq]
    ring
  have hE_nn : 0 ≤ ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff ε U x₀) :=
    ymExpect4D_nonneg SU2Group continuous_su2AdjWeightNorm β N fun U ↦ monopoleCubeCutoff_nonneg ε U _
  exact le_of_pow_le_pow_left₀ hM_ne (by positivity) hpow_le

/-- **Event-Probability Form of F4 (`wilson4D_so3_strict_monopole_prob_peierls_bound`):**
    The exact Wilson-measure probability of a strict `Z_2`-monopole cube at ANY base site `x₀`
    obeys the same volume-uniform Peierls exponential bound `C * exp(-β * ((23 - 5√5)/16 - ε))`. -/
theorem wilson4D_so3_strict_monopole_prob_peierls_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 4 → ℕ), (∀ μ, 1 ≤ k μ) → ∀ {β : ℝ}, 0 ≤ β →
      ∀ x₀ : Site4D (fun μ ↦ 2 ^ k μ),
        wilsonProb4D SU2Group su2AdjWeightNorm β (fun μ ↦ 2 ^ k μ)
            {U | IsTorusStrictZ2MonopoleCube U x₀} ≤
          C * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 16 - ε)) := by
  obtain ⟨C, hC_pos, hbound⟩ := wilson4D_so3_monopole_cube_peierls_bound hε
  refine ⟨C, hC_pos, fun k hk β hβ x₀ ↦ ?_⟩
  let N : Fin 4 → ℕ := fun μ ↦ 2 ^ k μ
  have hface_cont : ∀ i : Fin 6,
      Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) i)) := by
    intro i
    have hfaces := fun U : Link4D N → SU2Group ↦ torusCube3DConfig_faces U x₀
    fin_cases i
    · change Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) 0))
      simp_rw [fun U ↦ (hfaces U).1]
      exact continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy4D SU2Group _)
    · change Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) 1))
      simp_rw [fun U ↦ (hfaces U).2.1]
      exact continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy4D SU2Group _)
    · change Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) 2))
      simp_rw [fun U ↦ (hfaces U).2.2.1]
      exact continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy4D SU2Group _)
    · change Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) 3))
      simp_rw [fun U ↦ (hfaces U).2.2.2.1]
      exact continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy4D SU2Group _)
    · change Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) 4))
      simp_rw [fun U ↦ (hfaces U).2.2.2.2.1]
      exact continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy4D SU2Group _)
    · change Continuous (fun U : Link4D N → SU2Group ↦ su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) 5))
      simp_rw [fun U ↦ (hfaces U).2.2.2.2.2]
      exact continuous_su2HalfTrace.comp (continuous_plaquetteHolonomy4D SU2Group _)
  have hmeas_E : MeasurableSet {U : Link4D N → SU2Group | IsTorusStrictZ2MonopoleCube U x₀} := by
    have heq : {U : Link4D N → SU2Group | IsTorusStrictZ2MonopoleCube U x₀} =
        (⋂ i : Fin 6, {U | su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) i) ≠ 0}) ∩
        {U | (∏ i : Fin 6,
          if su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) i) < 0 then (-1 : ℤ) else 1) = -1} := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun i ↦
        (isOpen_ne_fun (hface_cont i) continuous_const).measurableSet
    · have hprod_meas : Measurable (fun U : Link4D N → SU2Group ↦
          ∏ i : Fin 6,
            if su2HalfTrace (cube3DFace (torusCube3DConfig U x₀) i) < 0 then (-1 : ℤ) else 1) :=
        Finset.measurable_prod _ fun i _ ↦
          Measurable.ite (measurableSet_lt (hface_cont i).measurable measurable_const)
            measurable_const measurable_const
      exact hprod_meas (measurableSet_singleton (-1 : ℤ))
  have hle_cut : wilsonProb4D SU2Group su2AdjWeightNorm β N {U | IsTorusStrictZ2MonopoleCube U x₀} ≤
      ymExpect4D SU2Group su2AdjWeightNorm β N (fun U ↦ monopoleCubeCutoff ε U x₀) := by
    refine wilsonProb4D_le_ymExpect4D SU2Group continuous_su2AdjWeightNorm β N hmeas_E
      (continuous_monopoleCubeCutoff ε x₀) (fun U ↦ monopoleCubeCutoff_nonneg ε U x₀) fun U hU ↦ ?_
    rw [monopoleCubeCutoff_eq_one_of_monopole hε hU.toWeak]
  exact hle_cut.trans (hbound k hk hβ x₀)

/-- **Standard Wilson `4/3`-Rescaled Adjoint Action Peierls Bound
    (`wilson4D_so3_wilsonAdj_monopole_cube_peierls_bound`):**
    Under `su2AdjWeightWilson u = -(1 - (1/3) Tr_3(Ad(u))) = (4/3) su2AdjWeightNorm u`, the
    exponential suppression rate is `(23 - 5√5)/12 - ε` (`≈ 0.98497168 - ε`). -/
theorem wilson4D_so3_wilsonAdj_monopole_cube_peierls_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin 4 → ℕ), (∀ μ, 1 ≤ k μ) → ∀ {β : ℝ}, 0 ≤ β →
      ∀ x₀ : Site4D (fun μ ↦ 2 ^ k μ),
        ymExpect4D SU2Group su2AdjWeightWilson β (fun μ ↦ 2 ^ k μ)
            (fun U ↦ monopoleCubeCutoff ((3 / 4 : ℝ) * ε) U x₀) ≤
          C * Real.exp (-β * ((23 - 5 * Real.sqrt 5) / 12 - ε)) := by
  have hε' : 0 < (3 / 4 : ℝ) * ε := by positivity
  obtain ⟨C, hC_pos, hbound⟩ := wilson4D_so3_monopole_cube_peierls_bound hε'
  refine ⟨C, hC_pos, fun k hk β hβ x₀ ↦ ?_⟩
  let N : Fin 4 → ℕ := fun μ ↦ 2 ^ k μ
  have hact : ∀ U : Link4D N → SU2Group,
      wilsonBoltzmann4D su2AdjWeightWilson β U =
        wilsonBoltzmann4D su2AdjWeightNorm ((4 / 3 : ℝ) * β) U := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D su2AdjWeightWilson su2AdjWeightNorm
    apply congrArg Real.exp
    have hterm : ∀ p : Plaquette4D N,
        -su2WilsonAdjPlaqAction (plaquetteHolonomy4D U p) =
          (4 / 3 : ℝ) * -su2AdjointPlaqAction (plaquetteHolonomy4D U p) := fun p ↦ by
      rw [su2WilsonAdjPlaqAction_eq]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have hmeas_eq :
      ymExpect4D SU2Group su2AdjWeightWilson β N
        (fun U ↦ monopoleCubeCutoff ((3 / 4 : ℝ) * ε) U x₀) =
      ymExpect4D SU2Group su2AdjWeightNorm ((4 / 3 : ℝ) * β) N
        (fun U ↦ monopoleCubeCutoff ((3 / 4 : ℝ) * ε) U x₀) := by
    unfold ymExpect4D wilsonPartition4D
    simp_rw [hact]
  rw [hmeas_eq]
  have hres := hbound k hk (show 0 ≤ (4 / 3 : ℝ) * β by positivity) x₀
  have hexp : -((4 / 3 : ℝ) * β) * ((23 - 5 * Real.sqrt 5) / 16 - (3 / 4 : ℝ) * ε) =
      -β * ((23 - 5 * Real.sqrt 5) / 12 - ε) := by ring
  rwa [hexp] at hres

end PeriodicTorusMonopolePeierls

/-! ## Section 5. Kanazawa-Tomboulis-Yaffe Blueprint Theorem L (Law of Total Covariance) & Four-Module Weld

Note on naming (Law 51): "Blueprint Theorem L" refers to the Kanazawa-Tomboulis-Yaffe Law of Total
Covariance / Variance decomposition (`Cov(f, g) = E[Cov(f, g | F)] + Cov(E[f | F], E[g | F])`),
distinct from `ColdBoxSectorMeans4D`'s ClaySpec rows L1/L4.

We prove:
- **5.1** General `σ`-algebra Law of Total Covariance & Variance via `MeasureTheory.condExp`
  (`law_of_total_covariance_condExp`, `law_of_total_variance_condExp`, `condVar_eq_condExp_sq_sub`,
  `condVar_nonneg_ae`, `var_condExp_le_var`);
- **5.2** Exact periodic-torus Haar/Boltzmann sector Law of Total Covariance & Variance upgrading
  `ColdBoxSectorMeans4D.abs_cov_le_sector_split` from inequality to exact equality
  (`ymExpect4D_cov_eq_within_add_between`, `ymExpect4D_var_eq_within_add_between`,
  `between_sector_cov_eq_zero_of_concentrated`, `between_sector_var_pos_of_two_distinct_sectors`);
- **5.3** Conditional weld to `ColdBoxCompanionSpecs4D` & `ColdCubeVarianceRate4D`
  (`coldCube_cluster_of_fluxEntropy_zero_and_gapTerm`);
- **5.4** Concrete weld to `SliceSlowFunction4D.RPShift` on the Mack-Petkova open-cylinder transfer
  operator (`mpTransfer_to_RPShift`, `mpNormTransfer_twoPt_one_nonneg`) and open-cylinder purely
  dynamical variance (`openCylinder_variance_purely_dynamical`).
-/

section BlueprintTheoremLAndWelds

/-! ### 5.1 General `σ`-Algebra Law of Total Covariance & Variance (`MeasureTheory.condExp`) -/

section CondExpTheoremL

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- Covariance of two real random variables on a probability space `(Ω, m₀, μ)`. -/
def probCov (μ : Measure[m₀] Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)

/-- Variance of a real random variable on a probability space `(Ω, m₀, μ)`. -/
def probVar (μ : Measure[m₀] Ω) (f : Ω → ℝ) : ℝ :=
  probCov μ f f

/-- Conditional covariance `Cov(f, g | m) = E[f · g | m] - E[f | m] · E[g | m]`. -/
def condCov (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (f g : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ μ[f * g | m] ω - μ[f | m] ω * μ[g | m] ω

/-- Conditional variance `Var(f | m) = E[f^2 | m] - (E[f | m])^2`. -/
def condVar (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (f : Ω → ℝ) : Ω → ℝ :=
  condCov μ m f f

/-- **Blueprint Theorem L (General `σ`-Algebra Law of Total Covariance, `law_of_total_covariance_condExp`):**
    For ANY probability space `(Ω, m₀, μ)`, ANY sub-`σ`-algebra `m ≤ m₀`, and any `f, g : Ω → ℝ`
    with `μ[f | m] · μ[g | m]` integrable:
      `Cov(f, g) = E[Cov(f, g | m)] + Cov(E[f | m], E[g | m])`. -/
theorem law_of_total_covariance_condExp [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f g : Ω → ℝ} (hprod_int : Integrable (fun ω ↦ μ[f | m] ω * μ[g | m] ω) μ) :
    probCov μ f g =
      (∫ ω, condCov μ m f g ω ∂μ) + probCov μ (μ[f | m]) (μ[g | m]) := by
  have : SigmaFinite (μ.trim hm) := inferInstance
  unfold probCov condCov
  rw [integral_sub integrable_condExp hprod_int,
    integral_condExp hm, integral_condExp hm, integral_condExp hm]
  change (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) =
    ((∫ ω, f ω * g ω ∂μ) - (∫ ω, μ[f | m] ω * μ[g | m] ω ∂μ)) +
    ((∫ ω, μ[f | m] ω * μ[g | m] ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ))
  ring

/-- **Blueprint Theorem L (General `σ`-Algebra Law of Total Variance, `law_of_total_variance_condExp`):**
    `Var(f) = E[Var(f | m)] + Var(E[f | m])`. -/
theorem law_of_total_variance_condExp [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hsq_int : Integrable (fun ω ↦ μ[f | m] ω * μ[f | m] ω) μ) :
    probVar μ f = (∫ ω, condVar μ m f ω ∂μ) + probVar μ (μ[f | m]) :=
  law_of_total_covariance_condExp hm hsq_int

/-- Centered conditional variance identity:
    `μ[(f - μ[f | m])^2 | m] =ᵐ[μ] condVar μ m f`. -/
theorem condVar_eq_condExp_sq_sub [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (f * f) μ)
    (hfm_f : Integrable (μ[f | m] * f) μ) (hfm2 : Integrable (μ[f | m] * μ[f | m]) μ) :
    μ[(fun ω ↦ (f ω - μ[f | m] ω) ^ 2) | m] =ᵐ[μ] condVar μ m f := by
  have : SigmaFinite (μ.trim hm) := inferInstance
  have hfm : StronglyMeasurable[m] (μ[f | m]) := stronglyMeasurable_condExp
  have hf_fm : Integrable (f * μ[f | m]) μ := by
    have heq : f * μ[f | m] = μ[f | m] * f := by funext ω; simp [mul_comm]
    rwa [heq]
  have h1 : μ[μ[f | m] * f | m] =ᵐ[μ] μ[f | m] * μ[f | m] :=
    condExp_mul_of_stronglyMeasurable_left hfm hfm_f hf
  have h2 : μ[f * μ[f | m] | m] =ᵐ[μ] μ[f | m] * μ[f | m] :=
    condExp_mul_of_stronglyMeasurable_right hfm hf_fm hf
  have h3 : μ[μ[f | m] * μ[f | m] | m] =ᵐ[μ] μ[f | m] * μ[f | m] := by
    have hmul1 : (μ[f | m] * μ[f | m]) * (fun _ : Ω ↦ (1 : ℝ)) = μ[f | m] * μ[f | m] := by
      funext ω; simp
    have hpull := condExp_mul_of_stronglyMeasurable_left (hfm.mul hfm)
      (by rwa [hmul1]) (integrable_const (1 : ℝ))
    rw [hmul1] at hpull
    filter_upwards [hpull] with ω hω
    rw [hω]
    have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
    simp [hc1]
  have hexp : (fun ω ↦ (f ω - μ[f | m] ω) ^ 2) =
      ((f * f - μ[f | m] * f) - f * μ[f | m]) + μ[f | m] * μ[f | m] := by
    funext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  rw [hexp]
  have hadd := condExp_add ((hf2.sub hfm_f).sub hf_fm) hfm2 m
  have hsub2 := condExp_sub (hf2.sub hfm_f) hf_fm m
  have hsub1 := condExp_sub hf2 hfm_f m
  filter_upwards [hadd, hsub2, hsub1, h1, h2, h3] with ω ha hs2 hs1 h1ω h2ω h3ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, condVar, condCov] at ha hs2 hs1 h1ω h2ω h3ω ⊢
  linarith

/-- Almost-everywhere nonnegativity of the conditional variance `0 ≤ᵐ[μ] condVar μ m f`. -/
theorem condVar_nonneg_ae [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (f * f) μ)
    (hfm_f : Integrable (μ[f | m] * f) μ) (hfm2 : Integrable (μ[f | m] * μ[f | m]) μ) :
    0 ≤ᵐ[μ] condVar μ m f := by
  have hnn : 0 ≤ᵐ[μ] μ[(fun ω ↦ (f ω - μ[f | m] ω) ^ 2) | m] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
  filter_upwards [hnn, condVar_eq_condExp_sq_sub hm hf hf2 hfm_f hfm2] with ω hω heq
  rwa [← heq]

/-- Conditioning reduces variance: `Var(E[f | m]) ≤ Var(f)`. -/
theorem var_condExp_le_var [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) (hf2 : Integrable (f * f) μ)
    (hfm_f : Integrable (μ[f | m] * f) μ) (hfm2 : Integrable (μ[f | m] * μ[f | m]) μ) :
    probVar μ (μ[f | m]) ≤ probVar μ f := by
  rw [law_of_total_variance_condExp hm hfm2]
  have hint_nn : 0 ≤ ∫ ω, condVar μ m f ω ∂μ :=
    integral_nonneg_of_ae (condVar_nonneg_ae hm hf hf2 hfm_f hfm2)
  linarith

end CondExpTheoremL

/-! ### 5.2 Exact Periodic-Torus Haar/Boltzmann Sector Theorem L (`ColdBoxSectorMeans4D` Upgrade) -/

section TorusSectorTheoremL

open Aperanton.ColdBoxSectorMeans4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.CentreFluxBounds4D Aperanton.CentreFluxSU2Sectors4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Covariance of two continuous observables under the periodic-torus Wilson measure `ymExpect4D`. -/
def ymCov4D (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F H : (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ F U * H U) - ymExpect4D G s β N F * ymExpect4D G s β N H

/-- Variance of an observable under `ymExpect4D`. -/
def ymVar4D (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) : ℝ :=
  ymCov4D G s β N F F

/-- Within-sector covariance of two observables in sector `ψ`. -/
def sectorCov (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (ψ : AddChar A ℂ) (F H : (Link4D N → G) → ℝ) : ℝ :=
  sectorMean G s β N τ ψ (fun U ↦ F U * H U) -
    sectorMean G s β N τ ψ F * sectorMean G s β N τ ψ H

/-- Within-sector variance of an observable in sector `ψ`. -/
def sectorVar (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (τ : A → Fin 4 → G) (ψ : AddChar A ℂ) (F : (Link4D N → G) → ℝ) : ℝ :=
  sectorCov G s β N τ ψ F F

/-- **Exact Periodic-Torus Sector Law of Total Covariance (`ymExpect4D_cov_eq_within_add_between`):**
    Upgrades `ColdBoxSectorMeans4D.abs_cov_le_sector_split` from an absolute-value inequality to
    the EXACT Blueprint Theorem L algebraic identity on `ymExpect4D`:
      `Cov(F, H) = ∑_ψ p_ψ Cov_ψ(F, H) + ∑_ψ p_ψ (E_ψ[F] - E[F]) (E_ψ[H] - E[H])`. -/
theorem ymExpect4D_cov_eq_within_add_between {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hpos : ∀ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) ≠ 0)
    {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H) :
    ymCov4D G s β N F H =
      (∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
        sectorCov G s β N τ ψ F H) +
      (∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
        ((sectorMean G s β N τ ψ F - ymExpect4D G s β N F) *
         (sectorMean G s β N τ ψ H - ymExpect4D G s β N H))) := by
  let p : AddChar A ℂ → ℝ := fun ψ ↦ ymExpect4D G s β N (sectorRatio G s β τ ψ)
  have hmix : ∀ {K : (Link4D N → G) → ℝ}, Continuous K →
      ∑ ψ : AddChar A ℂ, p ψ * sectorMean G s β N τ ψ K = ymExpect4D G s β N K := by
    intro K hK
    rw [ymExpect4D_eq_sum_sectorRatio_mul G hs β hτ0 hK]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    unfold p sectorMean
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hpos ψ)]
  have hsum1 : ∑ ψ : AddChar A ℂ, p ψ = 1 := by
    have h1 := ymExpect4D_eq_sum_sectorRatio_mul G (N := N) (A := A) hs β hτ0
      (F := fun _ ↦ (1 : ℝ)) continuous_const
    rw [ymExpect4D_one G hs β N] at h1
    simpa only [mul_one] using h1.symm
  let mF := ymExpect4D G s β N F
  let mH := ymExpect4D G s β N H
  have h1 : (∑ ψ : AddChar A ℂ, p ψ * sectorCov G s β N τ ψ F H) =
      ymExpect4D G s β N (fun U ↦ F U * H U) -
        ∑ ψ : AddChar A ℂ, p ψ * (sectorMean G s β N τ ψ F * sectorMean G s β N τ ψ H) := by
    have hexp : ∀ ψ, p ψ * sectorCov G s β N τ ψ F H =
        p ψ * sectorMean G s β N τ ψ (fun U ↦ F U * H U) -
          p ψ * (sectorMean G s β N τ ψ F * sectorMean G s β N τ ψ H) := fun ψ ↦ by
      unfold sectorCov; ring
    have hFH : Continuous (fun U ↦ F U * H U) := hF.mul hH
    rw [Finset.sum_congr rfl fun ψ _ ↦ hexp ψ, Finset.sum_sub_distrib, hmix hFH]
  have h2 : (∑ ψ : AddChar A ℂ, p ψ * ((sectorMean G s β N τ ψ F - mF) *
        (sectorMean G s β N τ ψ H - mH))) =
      (∑ ψ : AddChar A ℂ, p ψ * (sectorMean G s β N τ ψ F * sectorMean G s β N τ ψ H)) -
        mF * mH := by
    have hexp : ∀ ψ, p ψ * ((sectorMean G s β N τ ψ F - mF) * (sectorMean G s β N τ ψ H - mH)) =
        p ψ * (sectorMean G s β N τ ψ F * sectorMean G s β N τ ψ H) -
        mH * (p ψ * sectorMean G s β N τ ψ F) -
        mF * (p ψ * sectorMean G s β N τ ψ H) +
        (mF * mH) * p ψ := fun ψ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hmix hF, hmix hH, hsum1]
    change _ - mH * mF - mF * mH + mF * mH * 1 = _
    ring
  unfold ymCov4D
  change ymExpect4D G s β N (fun U ↦ F U * H U) - mF * mH = _
  rw [h1, h2]; ring

/-- **Exact Periodic-Torus Sector Law of Total Variance (`ymExpect4D_var_eq_within_add_between`):**
    `Var(F) = ∑_ψ p_ψ Var_ψ(F) + ∑_ψ p_ψ (E_ψ[F] - E[F])^2`. -/
theorem ymExpect4D_var_eq_within_add_between {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hpos : ∀ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) ≠ 0)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    ymVar4D G s β N F =
      (∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
        sectorVar G s β N τ ψ F) +
      (∑ ψ : AddChar A ℂ, ymExpect4D G s β N (sectorRatio G s β τ ψ) *
        (sectorMean G s β N τ ψ F - ymExpect4D G s β N F) ^ 2) := by
  unfold ymVar4D sectorVar
  rw [ymExpect4D_cov_eq_within_add_between G hs β hτ0 hpos hF hF]
  simp_rw [sq]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **Single-Sector Concentration Kills Between-Sector Covariance (`between_sector_cov_eq_zero_of_concentrated`):**
    Whenever the sector weights `p` concentrate on a single sector `ψ₀` (`∀ ψ ≠ ψ₀, p ψ = 0`,
    `p ψ₀ = 1`, equivalently `fluxEntropy = 0`), the between-sector covariance vanishes identically
    and the mixture mean equals the `ψ₀`-sector mean. -/
theorem between_sector_cov_eq_zero_of_concentrated {ι : Type*} [Fintype ι]
    (p mF mH : ι → ℝ) (ψ₀ : ι) (hconc : ∀ ψ, ψ ≠ ψ₀ → p ψ = 0) (hp0 : p ψ₀ = 1) :
    let barF := ∑ ψ, p ψ * mF ψ
    let barH := ∑ ψ, p ψ * mH ψ
    barF = mF ψ₀ ∧ barH = mH ψ₀ ∧
    (∑ ψ : ι, p ψ * ((mF ψ - barF) * (mH ψ - barH))) = 0 := by
  classical
  have hbarF : (∑ ψ : ι, p ψ * mF ψ) = mF ψ₀ := by
    rw [Finset.sum_eq_single ψ₀ (fun ψ _ hne ↦ by rw [hconc ψ hne, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), hp0, one_mul]
  have hbarH : (∑ ψ : ι, p ψ * mH ψ) = mH ψ₀ := by
    rw [Finset.sum_eq_single ψ₀ (fun ψ _ hne ↦ by rw [hconc ψ hne, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), hp0, one_mul]
  refine ⟨hbarF, hbarH, ?_⟩
  rw [hbarF, hbarH]
  refine Finset.sum_eq_zero fun ψ _ ↦ ?_
  by_cases h : ψ = ψ₀
  · subst h; simp
  · rw [hconc ψ h, zero_mul]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **Two-Sided Periodic-Torus Obstruction (`between_sector_var_pos_of_two_distinct_sectors`):**
    If two sectors `ψ₁, ψ₂` both carry positive weight `p ψ₁ > 0, p ψ₂ > 0` and have distinct
    sector means `mF ψ₁ ≠ mF ψ₂`, then the between-sector variance is STRICTLY POSITIVE (`> 0`),
    obstructing total variance decay even if every sector were individually pure! -/
theorem between_sector_var_pos_of_two_distinct_sectors {ι : Type*} [Fintype ι]
    (p mF : ι → ℝ) (hp_nn : ∀ ψ, 0 ≤ p ψ)
    {ψ₁ ψ₂ : ι} (hp1 : 0 < p ψ₁) (hp2 : 0 < p ψ₂) (hne : mF ψ₁ ≠ mF ψ₂) :
    let barF := ∑ ψ, p ψ * mF ψ
    0 < ∑ ψ : ι, p ψ * (mF ψ - barF) ^ 2 := by
  intro barF
  by_cases h1 : mF ψ₁ = barF
  · have h2 : mF ψ₂ ≠ barF := fun heq ↦ hne (h1.trans heq.symm)
    have hterm_pos : 0 < p ψ₂ * (mF ψ₂ - barF) ^ 2 :=
      mul_pos hp2 (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun ψ ↦ p ψ * (mF ψ - barF) ^ 2)
      (fun ψ _ ↦ mul_nonneg (hp_nn ψ) (sq_nonneg _)) (Finset.mem_univ ψ₂))
  · have hterm_pos : 0 < p ψ₁ * (mF ψ₁ - barF) ^ 2 :=
      mul_pos hp1 (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun ψ ↦ p ψ * (mF ψ - barF) ^ 2)
      (fun ψ _ ↦ mul_nonneg (hp_nn ψ) (sq_nonneg _)) (Finset.mem_univ ψ₁))

end TorusSectorTheoremL

/-! ### 5.3 Conditional Weld to `ColdBoxCompanionSpecs4D` & `ColdCubeVarianceRate4D` -/

section ColdCubeWeld

open Aperanton.ColdBoxCompanionSpecs4D Aperanton.ColdCubeVarianceRate4D
open Aperanton.WordVarianceCluster4D Aperanton.PlaquetteWordTrace4D

/-- **Conditional Weld (`coldCube_cluster_of_fluxEntropy_zero_and_gapTerm`):**
    Consumes `ColdBoxCompanionSpecs4D.swapDefect4D_eq_fluxEntropy_add_gapTerm`,
    `ColdCubeVarianceRate4D.coldCube_defect_le`, and `ColdCubeVarianceRate4D.coldCube_slab_variance_cluster`:
    whenever the flux Rényi entropy vanishes (`fluxEntropy = 0`) AND the dynamical gap term
    satisfies `gapTerm ≤ 1/80` at scale `N₀`, the full box is cold (`swapDefect4D ≤ 1/80`), every
    dyadic doubling `2^k N₀` obeys exponential defect decay `(17/20)^(2^k)`, AND every dyadic torus
    `2^(k+1) N₀` obeys the volume-independent slab variance cluster bound at rate `(17/20)^(h/N₀)`.

    Honest Law-51 note: on the periodic torus `fluxEntropy = 0` is an explicit hypothesis here;
    on the open 4D cylinder, Section 3.5 (`boxCocycleClassPartition_fluxEntropy_zero`) proves
    `fluxEntropy = 0` unconditionally from `H^2(B^4; Z) = 0`. -/
theorem coldCube_cluster_of_fluxEntropy_zero_and_gapTerm
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} [NeZero N₀] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hflux0 : fluxEntropy (secH G R β N₀ τ) = 0)
    (hgap : gapTerm (secH G R β N₀ τ) (secF G R β N₀ τ) ≤ 1 / 80) :
    swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80 ∧
    (∀ k : ℕ,
      0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) ∧
      swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) ≤ 1 / 80 ∧
      Real.exp (swapDefect4D G (charPlaq G R) β (2 ^ k * N₀)) - 1 ≤ (17 / 20 : ℝ) ^ (2 ^ k)) ∧
    (∀ (k M : ℕ) [NeZero M], M = 2 ^ k * N₀ →
      ∀ {ι : Type*} [Fintype ι]
        (sl : ι → SlabTail (fun _ : Fin 3 ↦ 2 * M) × (Plaquette3D (fun _ : Fin 3 ↦ 2 * M) → ℕ))
        (a : ι → ℝ) (w : ℕ), (∀ i, (sl i).1.length = w) →
        ∀ (g h g' : ℕ), 2 * (w + 1) + g + h + g' = 2 * M → M ≤ g' + 1 →
        |pairE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (g + h) g' -
            meanE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (w + 1 + g + h + g') ^ 2| ≤
          (17 / 20 : ℝ) ^ ((h : ℝ) / (N₀ : ℝ)) *
              max (pairE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a g (g' + h) -
                meanE G R β (2 * M) (fun _ : Fin 3 ↦ 2 * M) sl a (w + 1 + g + h + g') ^ 2) 0 +
            12 * (∑ i, |a i| * slabC β d (sl i).1 (sl i).2) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k)) := by
  have hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80 := by
    rw [swapDefect4D_eq_fluxEntropy_add_gapTerm G R hβ N₀ hτ0, hflux0, zero_add]
    exact hgap
  refine ⟨hcold, fun k ↦ coldCube_defect_le G R hcold k, ?_⟩
  intro k M _ hM ι _ sl a w hw g h g' hL hg'
  exact coldCube_slab_variance_cluster G R hβ (NeZero.pos N₀) hcold k M hM sl a w hw g h g' hL hg'

end ColdCubeWeld

/-! ### 5.4 Concrete Weld to `SliceSlowFunction4D.RPShift` & Open-Cylinder Purely Dynamical Variance -/

section RPShiftAndOpenCylinderWeld

open Aperanton.SliceSlowFunction4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {Z : Type*} [AddCommGroup Z] [Fintype Z]

/-- Concrete real vector space of continuous slice observables on the 3D spatial box
    `spatialBoxDims Ms`, indexed by the finite center 2-cochain `α : BoxPlaq (spatialBoxDims Ms) → Z`. -/
abbrev SliceObsSpace (Ms : Fin 3 → ℕ) (G : Type*) [TopologicalSpace G] (Z : Type*) : Type _ :=
  (BoxPlaq (spatialBoxDims Ms) → Z) → C(BoxLink (spatialBoxDims Ms) → G, ℝ)

/-- Abstract symmetric positive semidefinite `L^2` bilinear form on `A → C(X, ℝ)`. -/
def sliceL2Form {A X : Type*} [Fintype A]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    (A → C(X, ℝ)) →ₗ[ℝ] (A → C(X, ℝ)) →ₗ[ℝ] ℝ where
  toFun Φ := {
    toFun := fun Ψ ↦ ∑ a : A, ∫ x : X, Φ a x * Ψ a x ∂μ
    map_add' := fun Ψ₁ Ψ₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h1 : Integrable (fun x ↦ Φ a x * Ψ₁ a x) μ :=
        ((Φ a).continuous.mul (Ψ₁ a).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun x ↦ Φ a x * Ψ₂ a x) μ :=
        ((Φ a).continuous.mul (Ψ₂ a).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_add h1 h2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply, ContinuousMap.add_apply]; ring
    map_smul' := fun r Ψ ↦ by
      simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
  }
  map_add' Φ₁ Φ₂ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : Integrable (fun x ↦ Φ₁ a x * Ψ a x) μ :=
      ((Φ₁ a).continuous.mul (Ψ a).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x ↦ Φ₂ a x * Ψ a x) μ :=
      ((Φ₂ a).continuous.mul (Ψ a).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, ContinuousMap.add_apply]; ring
  map_smul' r Φ := by
    ext Ψ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring

omit [T2Space G] in
/-- Symmetric positive semidefinite `L^2` slice bilinear form on `SliceObsSpace Ms G Z`:
    `S(Φ, Ψ) = ∑_α ∫_U Φ(α, U) · Ψ(α, U) dμ_Haar(U)`. -/
def mpSliceForm (Ms : Fin 3 → ℕ) (Z : Type*) [Fintype Z] :
    SliceObsSpace Ms G Z →ₗ[ℝ] SliceObsSpace Ms G Z →ₗ[ℝ] ℝ :=
  sliceL2Form (boxHaar4D G (spatialBoxDims Ms))

private lemma continuous_integral_compact {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    {f : X × Y → ℝ} (hf : Continuous f) :
    Continuous (fun x : X ↦ ∫ y : Y, f (x, y) ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ hC (x, y) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun y ↦ hf.comp (continuous_id.prodMk continuous_const))

omit [T2Space G] in
/-- Joint continuity of `mpTransferKernel` in `(U₀, U₁)` for fixed `(α₀, α₁)`. -/
lemma continuous_mpTransferKernel {Ms : Fin 3 → ℕ} (ι : Z → G) {s_G s_f : G → ℝ}
    (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ) (W_c : Z → ℝ)
    (α₀ α₁ : BoxPlaq (spatialBoxDims Ms) → Z) :
    Continuous (fun q : (BoxLink (spatialBoxDims Ms) → G) × (BoxLink (spatialBoxDims Ms) → G) ↦
      mpTransferKernel G ι s_G s_f β_G β_f W_c (q.1, α₀) (q.2, α₁)) := by
  let L3 := spatialBoxDims Ms
  let E3 := BoxLink L3
  let S3 := BoxSite L3
  have hslab_cont : ∀ e : E3, Continuous (fun r : ((E3 → G) × (E3 → G)) × (S3 → G) ↦
      mpSlabPlaqHol r.2 r.1.1 r.1.2 e) := by
    intro e
    unfold mpSlabPlaqHol
    exact ((((continuous_apply (A := fun _ : S3 ↦ G) e.1.1).comp continuous_snd).mul
      ((continuous_apply (A := fun _ : E3 ↦ G) e).comp (continuous_snd.comp continuous_fst))).mul
      ((continuous_apply (A := fun _ : S3 ↦ G) _).comp continuous_snd).inv).mul
      ((continuous_apply (A := fun _ : E3 ↦ G) e).comp (continuous_fst.comp continuous_fst)).inv
  have hint_cont : ∀ γ : E3 → Z, Continuous (fun q : (E3 → G) × (E3 → G) ↦
      ∫ V : S3 → G,
        Real.exp (β_G * ∑ e : E3, s_G (mpSlabPlaqHol V q.1 q.2 e) +
          β_f * ∑ e : E3, s_f ((ι (γ e))⁻¹ * mpSlabPlaqHol V q.1 q.2 e))
        ∂(sliceSiteHaar G Ms)) := by
    intro γ
    have hjoint : Continuous (fun r : ((E3 → G) × (E3 → G)) × (S3 → G) ↦
        Real.exp (β_G * ∑ e : E3, s_G (mpSlabPlaqHol r.2 r.1.1 r.1.2 e) +
          β_f * ∑ e : E3, s_f ((ι (γ e))⁻¹ * mpSlabPlaqHol r.2 r.1.1 r.1.2 e))) := by
      refine Real.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun e _ ↦
        hsG.comp (hslab_cont e))).add (continuous_const.mul (continuous_finsetSum _ fun e _ ↦
        hsf.comp (continuous_const.mul (hslab_cont e)))))
    exact continuous_integral_compact (sliceSiteHaar G Ms) hjoint
  unfold mpTransferKernel mpSpatialSliceWeight
  dsimp only
  exact ((Real.continuous_sqrt.comp ((continuous_mpBoltzmann G hsG hsf β_G β_f W_c α₀).comp
    continuous_fst)).mul (Real.continuous_sqrt.comp
    ((continuous_mpBoltzmann G hsG hsf β_G β_f W_c α₁).comp continuous_snd))).mul
    (continuous_finsetSum _ fun γ _ ↦ (hint_cont γ).mul continuous_const)

omit [T2Space G] in
/-- Existence of a uniform compact bound `K ≥ 0` on `|mpTransferKernel|`. -/
lemma mpTransferKernel_exists_bound {Ms : Fin 3 → ℕ} (ι : Z → G) {s_G s_f : G → ℝ}
    (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ) (W_c : Z → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s₀ s₁ : SliceState Ms G Z),
      |mpTransferKernel G ι s_G s_f β_G β_f W_c s₀ s₁| ≤ K := by
  have hbd : ∀ α₀ α₁ : BoxPlaq (spatialBoxDims Ms) → Z,
      ∃ C : ℝ, ∀ U₀ U₁ : BoxLink (spatialBoxDims Ms) → G,
        |mpTransferKernel G ι s_G s_f β_G β_f W_c (U₀, α₀) (U₁, α₁)| ≤ C := by
    intro α₀ α₁
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_mpTransferKernel G ι hsG hsf β_G β_f W_c α₀ α₁).continuousOn
    exact ⟨C, fun U₀ U₁ ↦ by simpa [Real.norm_eq_abs] using hC (U₀, U₁) (Set.mem_univ _)⟩
  choose C hC using hbd
  refine ⟨∑ α₀, ∑ α₁, |C α₀ α₁|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun ⟨U₀, α₀⟩ ⟨U₁, α₁⟩ ↦ ?_⟩
  have h1 : |mpTransferKernel G ι s_G s_f β_G β_f W_c (U₀, α₀) (U₁, α₁)| ≤ |C α₀ α₁| :=
    (hC α₀ α₁ U₀ U₁).trans (le_abs_self _)
  have h2 : |C α₀ α₁| ≤ ∑ α₁', |C α₀ α₁'| :=
    Finset.single_le_sum (f := fun α₁' ↦ |C α₀ α₁'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α₁)
  have h3 : (∑ α₁', |C α₀ α₁'|) ≤ ∑ α₀', ∑ α₁', |C α₀' α₁'| :=
    Finset.single_le_sum (f := fun α₀' ↦ ∑ α₁', |C α₀' α₁'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ α₀)
  exact h1.trans (h2.trans h3)

private lemma transfer_symm_abstract {A X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset A) (c : ℝ)
    (K : A → A → X × X → ℝ)
    (hK_symm : ∀ a b x y, K a b (x, y) = K b a (y, x))
    (Φ Ψ : A → X → ℝ)
    (hint_l : ∀ a b, Integrable (fun q : X × X ↦ K a b q * Φ b q.2 * Ψ a q.1) (μ.prod μ))
    (hint_r : ∀ a b, Integrable (fun q : X × X ↦ K b a (q.2, q.1) * Φ a q.1 * Ψ b q.2) (μ.prod μ)) :
    (∑ a ∈ S, ∫ x : X, (c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ) * Ψ a x ∂μ) =
    (∑ a ∈ S, ∫ x : X, Φ a x * (c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Ψ b y ∂μ) ∂μ) := by
  have hlhs : ∀ a,
      (∫ x : X, (c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ) * Ψ a x ∂μ) =
      c * ∑ b ∈ S, ∫ q : X × X, K a b q * Φ b q.2 * Ψ a q.1 ∂(μ.prod μ) := by
    intro a
    have hdist : ∀ x : X,
        (c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ) * Ψ a x =
        c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y * Ψ a x ∂μ := fun x ↦ by
      rw [mul_assoc, Finset.sum_mul]
      apply congrArg (c * ·)
      refine Finset.sum_congr rfl fun b _ ↦ (integral_mul_const _ _).symm
    simp_rw [hdist, integral_const_mul]
    apply congrArg (c * ·)
    rw [integral_finsetSum S fun b _ ↦ (hint_l a b).integral_prod_left]
    refine Finset.sum_congr rfl fun b _ ↦ (integral_prod _ (hint_l a b)).symm
  have hrhs : ∀ a,
      (∫ x : X, Φ a x * (c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Ψ b y ∂μ) ∂μ) =
      c * ∑ b ∈ S, ∫ q : X × X, K b a (q.2, q.1) * Φ a q.1 * Ψ b q.2 ∂(μ.prod μ) := by
    intro a
    have hdist : ∀ x : X,
        Φ a x * (c * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Ψ b y ∂μ) =
        c * ∑ b ∈ S, ∫ y : X, K b a (y, x) * Φ a x * Ψ b y ∂μ := fun x ↦ by
      rw [mul_left_comm]
      apply congrArg (c * ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hK_symm a b x y]; ring
    simp_rw [hdist, integral_const_mul]
    apply congrArg (c * ·)
    rw [integral_finsetSum S fun b _ ↦ (hint_r a b).integral_prod_left]
    refine Finset.sum_congr rfl fun b _ ↦ (integral_prod _ (hint_r a b)).symm
  simp_rw [hlhs, hrhs, ← Finset.mul_sum]
  apply congrArg (c * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : X × X ≃ᵐ X × X)
      (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  exact (hswap.integral_comp' (g := fun q : X × X ↦ K a b q * Φ b q.2 * Ψ a q.1)).symm

private lemma transfer_sup_step_abstract {A X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Finset A) {Kbd B : ℝ}
    (hK0 : 0 ≤ Kbd) (hB : 0 ≤ B)
    (K : A → A → X × X → ℝ)
    (hK_bd : ∀ a b x y, |K a b (x, y)| ≤ Kbd)
    (Φ : A → X → ℝ) (hΦ : ∀ a x, |Φ a x| ≤ B) (a : A) (x : X)
    (hint : ∀ b, Integrable (fun y : X ↦ K a b (x, y) * Φ b y) μ) :
    |(1 + (S.card : ℝ) * Kbd)⁻¹ * ∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ| ≤ B := by
  let M : ℝ := 1 + (S.card : ℝ) * Kbd
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
  have hsum_le : |∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ| ≤ (S.card : ℝ) * (Kbd * B) := by
    calc |∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ|
        ≤ ∑ b ∈ S, |∫ y : X, K a b (x, y) * Φ b y ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ S, (Kbd * B) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          calc |∫ y : X, K a b (x, y) * Φ b y ∂μ|
              ≤ ∫ y : X, |K a b (x, y) * Φ b y| ∂μ := abs_integral_le_integral_abs
            _ ≤ ∫ _y : X, (Kbd * B) ∂μ :=
                integral_mono (hint b).abs (integrable_const _) fun y ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hK_bd a b x y) (hΦ b y) (abs_nonneg _) hK0
            _ = Kbd * B := by
                rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      _ = (S.card : ℝ) * (Kbd * B) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hratio : M⁻¹ * ((S.card : ℝ) * Kbd) ≤ 1 := by
    rw [inv_mul_le_iff₀ hM_pos, mul_one]; dsimp only [M]; linarith
  calc M⁻¹ * |∑ b ∈ S, ∫ y : X, K a b (x, y) * Φ b y ∂μ|
      ≤ M⁻¹ * ((S.card : ℝ) * (Kbd * B)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)
    _ = (M⁻¹ * ((S.card : ℝ) * Kbd)) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hratio hB
    _ = B := one_mul B

private lemma integral_sq_le_sq_of_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hint : Integrable (fun x : X ↦ f x * f x) μ)
    {B : ℝ} (hbd : ∀ x, |f x| ≤ B) :
    (∫ x : X, f x * f x ∂μ) ≤ B ^ 2 := by
  calc (∫ x : X, f x * f x ∂μ)
      ≤ ∫ _x : X, B ^ 2 ∂μ :=
        integral_mono hint (integrable_const _) fun x ↦ by
          have hsq : |f x| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
          simpa [sq, sq_abs] using hsq
    _ = B ^ 2 := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Normalized compact-space integral-kernel transfer linear operator on `A → C(X, ℝ)`. -/
def kernelTransferLin {A X : Type*} [Fintype A]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (Ker : A → A → X × X → ℝ) (hKer_cont : ∀ a b, Continuous (Ker a b))
    (K : ℝ) : (A → C(X, ℝ)) →ₗ[ℝ] (A → C(X, ℝ)) where
  toFun Φ a := {
    toFun := fun x ↦ (1 + (Fintype.card A : ℝ) * K)⁻¹ *
      ∑ b : A, ∫ y : X, Ker a b (x, y) * Φ b y ∂μ
    continuous_toFun :=
      continuous_const.mul (continuous_finsetSum _ fun b _ ↦
        continuous_integral_compact μ (f := fun q : X × X ↦ Ker a b q * Φ b q.2)
          ((hKer_cont a b).mul ((Φ b).continuous.comp continuous_snd)))
  }
  map_add' Φ₁ Φ₂ := by
    funext a; ext x
    simp only [ContinuousMap.coe_mk, Pi.add_apply, ContinuousMap.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hK : Continuous (fun y : X ↦ Ker a b (x, y)) :=
      (hKer_cont a b).comp (continuous_const.prodMk continuous_id)
    have h1 : Integrable (fun y : X ↦ Ker a b (x, y) * Φ₁ b y) μ :=
      (hK.mul (Φ₁ b).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun y : X ↦ Ker a b (x, y) * Φ₂ b y) μ :=
      (hK.mul (Φ₂ b).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  map_smul' r Φ := by
    funext a; ext x
    simp only [ContinuousMap.coe_mk, Pi.smul_apply, ContinuousMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    rw [mul_left_comm]
    apply congrArg (HMul.hMul _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)

private theorem kernelTransferLin_to_RPShift {A X : Type*} [Fintype A]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (Ker : A → A → X × X → ℝ) (hKer_cont : ∀ a b, Continuous (Ker a b))
    (hKer_symm : ∀ a b x y, Ker a b (x, y) = Ker b a (y, x))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ a b x y, |Ker a b (x, y)| ≤ K) :
    let T1 := kernelTransferLin μ Ker hKer_cont K
    RPShift (sliceL2Form μ) (fun n : ℕ ↦ T1 ^ n) := by
  let T1 := kernelTransferLin μ Ker hKer_cont K
  have hsymm1 : ∀ Φ Ψ : A → C(X, ℝ),
      sliceL2Form μ (T1 Φ) Ψ = sliceL2Form μ Φ (T1 Ψ) := fun Φ Ψ ↦
    transfer_symm_abstract μ Finset.univ ((1 + (Fintype.card A : ℝ) * K)⁻¹) Ker hKer_symm
      (fun a x ↦ Φ a x) (fun a x ↦ Ψ a x)
      (fun a b ↦ (((hKer_cont a b).mul ((Φ b).continuous.comp continuous_snd)).mul
        ((Ψ a).continuous.comp continuous_fst)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      (fun a b ↦ ((((hKer_cont b a).comp (continuous_snd.prodMk continuous_fst)).mul
        ((Φ a).continuous.comp continuous_fst)).mul
        ((Ψ b).continuous.comp continuous_snd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  have hsup_step : ∀ (Φ : A → C(X, ℝ)) (B : ℝ), 0 ≤ B →
      (∀ a x, |Φ a x| ≤ B) → ∀ a x, |(T1 Φ) a x| ≤ B := fun Φ B hB hΦ a x ↦ by
    change |(1 + (Fintype.card A : ℝ) * K)⁻¹ * ∑ b : A, ∫ y : X, Ker a b (x, y) * Φ b y ∂μ| ≤ B
    simpa only [Finset.card_univ] using
      transfer_sup_step_abstract μ Finset.univ hK0 hB Ker hK (fun a x ↦ Φ a x) hΦ a x
        (fun b ↦ (((hKer_cont a b).comp (continuous_const.prodMk continuous_id)).mul
          (Φ b).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
  dsimp only
  refine {
    symm := fun Φ Ψ ↦ Finset.sum_congr rfl fun a _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    nonneg := fun Φ ↦ Finset.sum_nonneg fun a _ ↦
      integral_nonneg fun x ↦ mul_self_nonneg (Φ a x)
    zero := fun Φ ↦ by simp
    add := fun n k Φ ↦ by rw [pow_add]; rfl
    shift_symm := fun n Φ Ψ ↦ by
      induction n generalizing Φ Ψ with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, hsymm1, ih, ← Module.End.mul_apply, ← pow_succ,
          pow_succ']
    bdd := fun Φ ↦ by
      have hbd : ∀ a : A, ∃ C : ℝ, ∀ x : X, |Φ a x| ≤ C := by
        intro a
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (Φ a).continuous.continuousOn
        exact ⟨C, fun x ↦ by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x)⟩
      choose C hC using hbd
      let B : ℝ := ∑ a : A, |C a|
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hΦB : ∀ a x, |Φ a x| ≤ B := fun a x ↦
        (hC a x).trans ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun a' ↦ |C a'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)))
      have hpowB : ∀ n : ℕ, ∀ a x, |((T1 ^ n) Φ) a x| ≤ B := by
        intro n; induction n with
        | zero => simpa using hΦB
        | succ n ih =>
          intro a x
          rw [pow_succ', Module.End.mul_apply]
          exact hsup_step ((T1 ^ n) Φ) B hB0 ih a x
      refine ⟨(Fintype.card A : ℝ) * B ^ 2, by positivity, fun n ↦ ?_⟩
      change (∑ a : A, ∫ x : X, ((T1 ^ n) Φ) a x * ((T1 ^ n) Φ) a x ∂μ) ≤
        (Fintype.card A : ℝ) * B ^ 2
      calc (∑ a : A, ∫ x : X, ((T1 ^ n) Φ) a x * ((T1 ^ n) Φ) a x ∂μ)
          ≤ ∑ _a : A, B ^ 2 :=
            Finset.sum_le_sum fun a _ ↦
              integral_sq_le_sq_of_bound μ
                ((((T1 ^ n) Φ a).continuous.mul ((T1 ^ n) Φ a).continuous).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (hpowB n a)
        _ = (Fintype.card A : ℝ) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  }

omit [T2Space G] in
/-- Normalized 1-step Mack-Petkova transfer linear operator on `SliceObsSpace Ms G Z`, scaled by
    `(1 + |P3 → Z| * K)⁻¹` so it is a sup-norm contraction (`‖T Φ‖_∞ ≤ ‖Φ‖_∞`). -/
def mpNormTransferLin {Ms : Fin 3 → ℕ} (ι : Z → G) {s_G s_f : G → ℝ}
    (hsG : Continuous s_G) (hsf : Continuous s_f) (β_G β_f : ℝ) (W_c : Z → ℝ)
    (K : ℝ) :
    SliceObsSpace Ms G Z →ₗ[ℝ] SliceObsSpace Ms G Z :=
  kernelTransferLin (boxHaar4D G (spatialBoxDims Ms))
    (fun α₀ α₁ q ↦ mpTransferKernel G ι s_G s_f β_G β_f W_c (q.1, α₀) (q.2, α₁))
    (fun α₀ α₁ ↦ continuous_mpTransferKernel G ι hsG hsf β_G β_f W_c α₀ α₁)
    K

omit [T2Space G] in
/-- **Concrete Weld to `SliceSlowFunction4D.RPShift` (`mpTransfer_to_RPShift`):**
    The normalized Mack-Petkova open-cylinder transfer semigroup `(mpNormTransferLin)^n` and the
    `L^2` slice inner form `mpSliceForm` unconditionally satisfy ALL 6 axioms of
    `SliceSlowFunction4D.RPShift`, directly unlocking `RPShift.contraction`, `RPShift.diff_le`,
    `RPShift.twoPt_ge`, and `RPShift.window_bound` on the Mack-Petkova transfer operator! -/
theorem mpTransfer_to_RPShift {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (hsG_conj : ∀ g u, s_G (g * u * g⁻¹) = s_G u)
    (hsG_inv : ∀ u, s_G u⁻¹ = s_G u)
    (hsf_conj : ∀ g u, s_f (g * u * g⁻¹) = s_f u)
    (hsf_inv : ∀ u, s_f u⁻¹ = s_f u)
    (β_G β_f : ℝ) {W_c : Z → ℝ} (hW_even : ∀ z, W_c (-z) = W_c z)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s₀ s₁ : SliceState Ms G Z, |mpTransferKernel G ι s_G s_f β_G β_f W_c s₀ s₁| ≤ K) :
    let T1 := mpNormTransferLin G ι hsG hsf β_G β_f W_c K
    RPShift (mpSliceForm G Ms Z) (fun n : ℕ ↦ T1 ^ n) :=
  kernelTransferLin_to_RPShift (boxHaar4D G (spatialBoxDims Ms))
    (fun α₀ α₁ q ↦ mpTransferKernel G ι s_G s_f β_G β_f W_c (q.1, α₀) (q.2, α₁))
    (fun α₀ α₁ ↦ continuous_mpTransferKernel G ι hsG hsf β_G β_f W_c α₀ α₁)
    (fun α₀ α₁ U₀ U₁ ↦ mpTransferKernel_symm G hι0 hι_add hι_center hsG_conj hsG_inv
      hsf_conj hsf_inv β_G β_f hW_even (U₀, α₀) (U₁, α₁))
    hK0 (fun α₀ α₁ U₀ U₁ ↦ hK (U₀, α₀) (U₁, α₁))

omit [T2Space G] in
/-- Positive 1-step transfer two-point function `0 ≤ twoPt S (T1^·) Φ 1` on `SliceObsSpace`
    under character plaquettes and Fourier-nonnegative monopole cube weights. -/
theorem mpNormTransfer_twoPt_one_nonneg {Ms : Fin 3 → ℕ} {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {dG df : ℕ} (R_G : ContUnitaryRep G dG) (R_f : ContUnitaryRep G df)
    {β_G β_f : ℝ} (hβG : 0 ≤ β_G) (hβf : 0 ≤ β_f)
    {W_c : Z → ℝ} (hW_even : ∀ z, W_c (-z) = W_c z)
    (hW_hat : ∀ χ : AddChar Z ℂ, 0 ≤ zHatWeight W_c χ)
    {K : ℝ} (hK0 : 0 ≤ K) (Φ : SliceObsSpace Ms G Z) :
    let T1 := mpNormTransferLin G ι (continuous_charPlaq G R_G) (continuous_charPlaq G R_f)
      β_G β_f W_c K
    0 ≤ twoPt (mpSliceForm G Ms Z) (fun n : ℕ ↦ T1 ^ n) Φ 1 := by
  let P3 := BoxPlaq (spatialBoxDims Ms)
  let M : ℝ := 1 + (Fintype.card (P3 → Z) : ℝ) * K
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have heq : twoPt (mpSliceForm G Ms Z)
        (fun n : ℕ ↦ (mpNormTransferLin G ι (continuous_charPlaq G R_G) (continuous_charPlaq G R_f)
          β_G β_f W_c K) ^ n) Φ 1 =
      M⁻¹ * mpTransferForm G ι (charPlaq G R_G) (charPlaq G R_f) β_G β_f W_c
        (fun s ↦ Φ s.2 s.1) (fun s ↦ Φ s.2 s.1) := by
    unfold twoPt mpSliceForm sliceL2Form mpTransferForm mpTransferOp
    simp only [pow_one, LinearMap.coe_mk, AddHom.coe_mk, mpNormTransferLin, kernelTransferLin,
      ContinuousMap.coe_mk]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_left_comm _ _ _)
  dsimp only
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr hM_pos.le)
    (mpTransferOp_posSemidef G hι0 hι_add hι_center R_G R_f hβG hβf hW_even hW_hat
      (Φ := fun s ↦ Φ s.2 s.1) fun α ↦ (Φ α).continuous)

/-- **Open-Cylinder Purely Dynamical Variance (`openCylinder_variance_purely_dynamical`):**
    On ANY finite open 4D box `L` (in particular `[0, T] × [0, 2N]^3`), for EVERY continuous
    local `Z`-center-invariant observable `F`, the hard monopole-free `G = G_tilde / Z` variance
    equals the single simply-connected `G_tilde` dynamical variance, while the cocycle-class
    `fluxEntropy` vanishes identically (`= 0`) and the between-sector variance is `0`! -/
theorem openCylinder_variance_purely_dynamical [DecidableEq Z] {L : Fin 4 → ℕ}
    [Fintype (BoxH2 L Z)] [DecidableEq (BoxH2 L Z)] {ι : Z → G}
    (hι0 : ι 0 = 1) (hι_add : ∀ a b, ι (a + b) = ι a * ι b)
    (hι_center : ∀ z g, ι z * g = g * ι z)
    {s_G s_f : G → ℝ} (hsG : Continuous s_G) (hsf : Continuous s_f)
    (hsG_center : ∀ z u, s_G (ι z * u) = s_G u)
    (β_G β_f : ℝ)
    {F : (BoxLink L → G) → ℝ} (hF_cont : Continuous F)
    (hF_center : ∀ (z : BoxLink L → Z) (U : BoxLink L → G),
      F (boxCenterFlip ι z U) = F U) :
    let E_mp := mpQuotExpect G L ι s_G s_f β_G β_f (mpHardCubeWeight (Z := Z))
    let E_sc := boxExpect4D G (fun u ↦ β_G * s_G u + β_f * s_f u) 1 L
    (E_mp (fun U ↦ F U * F U) - E_mp F ^ 2 = E_sc (fun U ↦ F U * F U) - E_sc F ^ 2) ∧
    fluxEntropy (boxCocycleClassPartition G L ι s_G s_f β_G β_f) = 0 := by
  have hF2_cont : Continuous (fun U : BoxLink L → G ↦ F U * F U) := hF_cont.mul hF_cont
  have hF2_center : ∀ (z : BoxLink L → Z) (U : BoxLink L → G),
      (F (boxCenterFlip ι z U) * F (boxCenterFlip ι z U)) = F U * F U := fun z U ↦ by
    rw [hF_center z U]
  have h1 := monopoleFree_expect_eq_simplyConnected_on_openCylinder G L hι0 hι_add hι_center
    hsG hsf hsG_center β_G β_f hF_cont hF_center
  have h2 := monopoleFree_expect_eq_simplyConnected_on_openCylinder G L hι0 hι_add hι_center
    hsG hsf hsG_center β_G β_f hF2_cont hF2_center
  refine ⟨?_, (boxCocycleClassPartition_fluxEntropy_zero G L ι hsG hsf β_G β_f).2.2.1⟩
  rw [h1, h2]

end RPShiftAndOpenCylinderWeld

end BlueprintTheoremLAndWelds

end

end Aperanton.MonopoleFreeOpenCylinder4D

#print axioms Aperanton.MonopoleFreeOpenCylinder4D.sin_pi_div_ten_eq
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.sin_sq_pi_div_ten
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.one_add_five_sin_sq_pi_div_ten
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.so3MonopoleMin_bounds
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.sum_six_sin_sq_ge_monopole_min
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cube3D_bianchi_identity
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2WilsonAdjPlaqAction_eq
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2_halfTrace_mem_Icc
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2_halfTrace_conj
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2_halfTrace_inv
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2_halfTrace_neg_mul
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2_angle_mul_le
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cube3DWilsonAdjAction_eq
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.so3_monopole_cube_lower_bound
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.so3_strict_monopole_cube_strict_lower_bound
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.monopoleMinCubeConfig_zero_attains_min
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.monopoleMinCubeConfig_strict_infimum
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.trivialCubeConfig_not_monopole
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.boxD1_comp_boxD0
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.boxD2_comp_boxD1
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_homotopy_deg0
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_homotopy_deg1
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_homotopy_deg2
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_H0_equiv
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_H1_exact
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_H1_subsingleton
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_H2_exact
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.box_H2_subsingleton
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.openCylinder_cohomology_cardinalities
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.openCylinder_zmod_and_klein4_trivial
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torusD2_comp_torusD1
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torusFluxPeriod_torusD1
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torusD2_torusFluxSheet
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torusFluxPeriod_torusFluxSheet
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torus4D_flux_sheet_not_coboundary
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torus4D_H2_surjects_six
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torus4D_H2_nontrivial
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torus4D_H2_card_ge
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torus4D_z2_vs_openCylinder_contrast
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.boxPlaquetteHolonomy_gaugeTransform
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.boxPlaquetteHolonomy_centerFlip
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.measurePreserving_boxGaugeTransform
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.measurePreserving_boxCenterFlip
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpBoltzmann_site_gauge_invariant
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpBoltzmann_center_flip_invariant
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpQuotBoltzmann_full_quotient_gauge_invariant
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpQuotExpect_gauge_and_center_invariant
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpExpect_site_reflection_positive
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpQuotExpect_site_reflection_positive
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpTransferKernel_symm
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.zWeight_fourier_expansion
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpHardCubeWeight_fourier_nonneg
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpSoftZ2CubeWeight_fourier_nonneg
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpTransferOp_posSemidef
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.wrongSign_monopole_transfer_not_posSemidef
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.unconstrained_monopole_density_pos
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.asymmetric_weight_violates_siteRP
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.monopoleFree_expect_eq_simplyConnected_on_openCylinder
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.su2_openCylinder_monopoleFree_iff_positivePlaq_lift
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.boxCocycleClassPartition_sum
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.boxCocycleClassPartition_fluxEntropy_zero
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.freeEnd_first_diff_nonpos
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.freeEnd_second_diff_nonneg
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.periodicTrace_first_diff_nonneg
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cylD1_comp_cylD0
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cylD2_comp_cylD1
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cyl_H2_exact
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cyl_H2_subsingleton
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.cyl_H1_nontrivial
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.torusCube_monopole_action_ge
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_perm_axes
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_rp_sq_le
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_dyadic_slab_axis0
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_dyadic_odd_slice_axis0
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_chessboard_monopole_cube
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.wilson4D_so3_monopole_cube_peierls_bound
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.wilson4D_so3_strict_monopole_prob_peierls_bound
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.wilson4D_so3_wilsonAdj_monopole_cube_peierls_bound
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.law_of_total_covariance_condExp
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.law_of_total_variance_condExp
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.condVar_eq_condExp_sq_sub
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.condVar_nonneg_ae
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.var_condExp_le_var
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_cov_eq_within_add_between
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.ymExpect4D_var_eq_within_add_between
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.between_sector_cov_eq_zero_of_concentrated
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.between_sector_var_pos_of_two_distinct_sectors
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.coldCube_cluster_of_fluxEntropy_zero_and_gapTerm
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpTransfer_to_RPShift
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.mpNormTransfer_twoPt_one_nonneg
#print axioms Aperanton.MonopoleFreeOpenCylinder4D.openCylinder_variance_purely_dynamical
