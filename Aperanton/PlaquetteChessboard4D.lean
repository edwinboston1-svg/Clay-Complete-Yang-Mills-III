/-
  PlaquetteChessboard4D: the chessboard estimate for one plaquette and the exponential
  large-field bound, on dyadic boxes (the slope page's section 105; seat iii-5e, 2026-11-19).

  For every compact group `G`, every continuous plaquette function `s` that is invariant under
  conjugation and under inverse, and every box `N` with `N μ = 2 ^ k μ`, `1 ≤ k μ`:

  * PC1 `ymExpect4D_chessboard_plaquette`: for a continuous `h ≥ 0`, the expectation of `h` of
    the plaquette of the plane `(0, 1)` at the site `(0, 0, 1, 1)`, to the power of a quarter of
    the number of sites, is at most the expectation of the product of `h` over the plaquette's
    orbit under the site reflections (`orbitProd`).
  * PC2 `ymExpect4D_exp_plaquette_deficit_le` (and `ymExpect4D_exp_half_plaquette_deficit_le`,
    the row as staked): with `s ≤ s 1` and a floor `m` of the plaquette on an open `W ∋ 1`, for
    `0 ≤ θ ≤ β` the expectation of `exp (θ (s 1 - s (U_p)))` is at most
    `(probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))`.
  * `wilsonProb4D_deficit_le_of_expMoment`: Chernoff's inequality for the deficit of a plaquette,
    from a bound of its exponential moment under `ymExpect4D`.
  * PC3 `plaquette_largeField_bound` (through `plaquette_largeField_of_floor`): for every `δ > 0`
    a constant `C`, free of the box and of the coupling, with the probability of a deficit of at
    least `δ` at most `C * exp (-(β δ / 4))`.

  WHAT IT IS NOT.  The boxes are dyadic: the boxes of the 13-fold descent are not reached.  The
  constant is the inverse Haar mass of a neighbourhood and carries no rate in the coupling.
  Every row holds for every compact group, the circle included, so the rows cannot give `(UNB)`;
  they are the large-field half of a weak-coupling engine on `ymExpect4D`.  `(UNB)` is not
  proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.WeakCouplingFloor4D
import Aperanton.CentreFluxSwapSplit4D

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D

namespace Aperanton.PlaquetteChessboard4D

noncomputable section

/-! ## 0. Small facts -/

/-- `0 < 1` in `Fin 4`. -/
theorem lt01 : (0 : Fin 4) < 1 := by decide

/-- `1 < 2` in `Fin 4`. -/
theorem lt12 : (1 : Fin 4) < 2 := by decide

/-- `1 < 3` in `Fin 4`. -/
theorem lt13 : (1 : Fin 4) < 3 := by decide

/-- A power of two with a positive exponent is twice the power below it. -/
theorem two_pow_eq_two_mul {k : ℕ} (hk : 1 ≤ k) : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

/-- A nested sum over two ranges and two finite types is the sum over the product. -/
theorem sum_nested_eq_sum_product {α γ : Type*} [Fintype α] [Fintype γ] (n₃ n₂ : ℕ)
    (F : ℕ → ℕ → α → γ → ℝ) :
    ∑ j₃ ∈ Finset.range n₃, ∑ j₂ ∈ Finset.range n₂, ∑ a : α, ∑ c : γ, F j₃ j₂ a c =
      ∑ x ∈ Finset.range n₃ ×ˢ (Finset.range n₂ ×ˢ
        ((Finset.univ : Finset α) ×ˢ (Finset.univ : Finset γ))),
        F x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [Finset.sum_product]

/-- The arithmetic of the chessboard bound: from `X ^ V ≤ Y`, `Y Z ≤ exp (β s₁ 24 V)` and
`v ^ (16 V) exp (β m 24 V) ≤ Z` it follows that `X ≤ v⁻¹ ^ 16 exp (24 β (s₁ - m))`. -/
theorem chess_arith {X Y Z v β s₁ m : ℝ} {V : ℕ} (hV : V ≠ 0) (hX0 : 0 ≤ X) (hv : 0 < v)
    (hch : X ^ V ≤ Y) (hA : Y * Z ≤ Real.exp (β * (s₁ * (24 * (V : ℝ)))))
    (hlow : v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ)))) ≤ Z) :
    X ≤ v⁻¹ ^ 16 * Real.exp (24 * β * (s₁ - m)) := by
  have hY0 : 0 ≤ Y := (pow_nonneg hX0 V).trans hch
  have hc : 0 < v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ)))) :=
    mul_pos (pow_pos hv _) (Real.exp_pos _)
  have h1 : X ^ V * (v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ))))) ≤
      Real.exp (β * (s₁ * (24 * (V : ℝ)))) :=
    (mul_le_mul hch hlow hc.le hY0).trans hA
  have hvv : (v⁻¹ ^ 16) ^ V * v ^ (16 * V) = 1 := by
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hv.ne', one_pow]
  have hee : Real.exp (24 * β * (s₁ - m)) ^ V * Real.exp (β * (m * (24 * (V : ℝ)))) =
      Real.exp (β * (s₁ * (24 * (V : ℝ)))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hid : (v⁻¹ ^ 16 * Real.exp (24 * β * (s₁ - m))) ^ V *
      (v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ))))) =
        Real.exp (β * (s₁ * (24 * (V : ℝ)))) := by
    calc (v⁻¹ ^ 16 * Real.exp (24 * β * (s₁ - m))) ^ V *
          (v ^ (16 * V) * Real.exp (β * (m * (24 * (V : ℝ)))))
        = ((v⁻¹ ^ 16) ^ V * v ^ (16 * V)) *
            (Real.exp (24 * β * (s₁ - m)) ^ V * Real.exp (β * (m * (24 * (V : ℝ))))) := by
          ring
      _ = Real.exp (β * (s₁ * (24 * (V : ℝ)))) := by rw [hvv, hee, one_mul]
  have hA0 : 0 ≤ v⁻¹ ^ 16 * Real.exp (24 * β * (s₁ - m)) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hv.le) _) (Real.exp_pos _).le
  rw [← hid] at h1
  exact le_of_pow_le_pow_left₀ hV hA0 (le_of_mul_le_mul_right h1 hc)

/-! ## 1. The value of the plaquette function on one plaquette, and its four covariances -/

section Algebra

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The plaquette function at the plaquette of the plane `(a, b)` based at the site `x`. -/
def plaqVal (s : G → ℝ) (a b : Fin 4) (hab : a < b) (U : Link4D N → G) (x : Site4D N) : ℝ :=
  s (plaquetteHolonomy4D U (x, ⟨(a, b), hab⟩))

/-- A plaquette with a time side at a time below `n` reads only links outside the negative half:
two configurations that agree there give it one value. -/
theorem plaqVal_supp_time [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (s : G → ℝ)
    (b : Fin 4) (hb : (0 : Fin 4) < b) {x : Site4D N} (hx0 : (x 0).val < n)
    {U V : Link4D N → G} (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    plaqVal s 0 b hb U x = plaqVal s 0 b hb V x := by
  have hb0 : b ≠ 0 := (ne_of_lt hb).symm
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
  have e1 := hlink0 x rfl
  have e2 := hlinkSp (shiftSite4D x 0) b hb0 (Or.inr (by simp [shiftSite4D]))
  have e3 := hlink0 (shiftSite4D x b) (by simp [shiftSite4D, hb0.symm])
  have e4 := hlinkSp x b hb0 (Or.inl rfl)
  unfold plaqVal plaquetteHolonomy4D
  dsimp only
  rw [e1, e2, e3, e4]

/-- A plaquette of space at a time up to `n` reads only links outside the negative half. -/
theorem plaqVal_supp_space {n : ℕ} (s : G → ℝ) (a b : Fin 4) (hab : a < b) (ha : a ≠ 0)
    {x : Site4D N} (hx0 : (x 0).val ≤ n) {U V : Link4D N → G}
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    plaqVal s a b hab U x = plaqVal s a b hab V x := by
  have hb : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hab).ne'
  have hlinkSp : ∀ (y : Site4D N) (μ : Fin 4), μ ≠ 0 → y 0 = x 0 → U (y, μ) = V (y, μ) := by
    intro y μ hμ hy
    refine hUV (y, μ) ?_
    unfold isNegHalfLink; simp only [hμ, ↓reduceIte, hy]; omega
  have e1 := hlinkSp x a ha rfl
  have e2 := hlinkSp (shiftSite4D x a) b hb (by simp [shiftSite4D, ha.symm])
  have e3 := hlinkSp (shiftSite4D x b) a ha (by simp [shiftSite4D, hb.symm])
  have e4 := hlinkSp x b hb rfl
  unfold plaqVal plaquetteHolonomy4D
  dsimp only
  rw [e1, e2, e3, e4]

/-- The site reflection on a plaquette with a time side: the value at the reflected
configuration is the value at the plaquette of the time `-t - 1`. -/
theorem plaqVal_refl_time {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (b : Fin 4) (hb : (0 : Fin 4) < b)
    (U : Link4D N → G) (x : Site4D N) :
    plaqVal s 0 b hb (reflLinkConfig0 U) x =
      plaqVal s 0 b hb U (Function.update x 0 (-x 0 - 1)) := by
  have hback : Function.update (Function.update x 0 (-x 0 - 1)) 0
      (-Function.update x 0 (-x 0 - 1) 0 - 1) = x := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp only [Function.update_self]; ring
    · simp [hν]
  have hperm : reflPlaq0 ((Function.update x 0 (-x 0 - 1), ⟨(0, b), hb⟩) : Plaquette4D N) =
      (x, ⟨(0, b), hb⟩) := by
    simp only [reflPlaq0_apply, ↓reduceIte, hback]
  have h := s_plaquetteHolonomy4D_refl hs_conj hs_inv U
    ((Function.update x 0 (-x 0 - 1), ⟨(0, b), hb⟩) : Plaquette4D N)
  rw [hperm] at h
  exact h

/-- The site reflection on a plaquette of space: the value at the reflected configuration is
the value at the plaquette of the time `-t`. -/
theorem plaqVal_refl_space {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (a b : Fin 4) (hab : a < b) (ha : a ≠ 0)
    (U : Link4D N → G) (x : Site4D N) :
    plaqVal s a b hab (reflLinkConfig0 U) x =
      plaqVal s a b hab U (Function.update x 0 (-x 0)) := by
  have hback : reflSite0 (Function.update x 0 (-x 0)) = x := reflSite0_involutive x
  have hperm : reflPlaq0 ((Function.update x 0 (-x 0), ⟨(a, b), hab⟩) : Plaquette4D N) =
      (x, ⟨(a, b), hab⟩) := by
    simp only [reflPlaq0_apply, ha, ↓reduceIte, hback]
  have h := s_plaquetteHolonomy4D_refl hs_conj hs_inv U
    ((Function.update x 0 (-x 0), ⟨(a, b), hab⟩) : Plaquette4D N)
  rw [hperm] at h
  exact h

/-- The time shift on a plaquette: the value at the shifted configuration is the value at the
shifted site. -/
theorem plaqVal_shift0 (s : G → ℝ) (a b : Fin 4) (hab : a < b) (j : ℤ) (U : Link4D N → G)
    (x : Site4D N) :
    plaqVal s a b hab (shift0Conf j U) x = plaqVal s a b hab U (shift0Site j x) :=
  congrArg s (plaquetteHolonomy4D_shift0Conf j U ((x, ⟨(a, b), hab⟩) : Plaquette4D N))

/-- The product of `h` of the plaquette function over the orbit of the plaquette of the plane
`(0, 1)` at the site `(0, 0, 1, 1)` under the site reflections of a dyadic box: every time,
every first coordinate, the odd second and third coordinates. -/
def orbitProd [∀ μ, NeZero (N μ)] (h : ℝ → ℝ) (s : G → ℝ) (k : Fin 4 → ℕ)
    (U : Link4D N → G) : ℝ :=
  ∏ j₃ ∈ Finset.range (2 ^ (k 3 - 1)), ∏ j₂ ∈ Finset.range (2 ^ (k 2 - 1)),
    ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
      h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
        ((2 * j₃ + 1 : ℕ) : ZMod (N 3))))

/-- The sum over the same orbit of `θ` times the deficit `s 1 - s (U_p)`. -/
def orbitDeficit [∀ μ, NeZero (N μ)] (θ : ℝ) (s : G → ℝ) (k : Fin 4 → ℕ)
    (U : Link4D N → G) : ℝ :=
  ∑ j₃ ∈ Finset.range (2 ^ (k 3 - 1)), ∑ j₂ ∈ Finset.range (2 ^ (k 2 - 1)),
    ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
      θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
        ((2 * j₃ + 1 : ℕ) : ZMod (N 3))))

/-- The orbit product of the exponential of the deficit is the exponential of the orbit's
deficit sum. -/
theorem orbitProd_exp_eq [∀ μ, NeZero (N μ)] (θ : ℝ) (s : G → ℝ) (k : Fin 4 → ℕ)
    (U : Link4D N → G) :
    orbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s k U = Real.exp (orbitDeficit θ s k U) := by
  unfold orbitProd orbitDeficit
  simp only [Real.exp_sum]

end Algebra

/-! ## 2. The plaquettes of the orbit are distinct -/

section Orbit

variable {N : Fin 4 → ℕ}

/-- The plaquette of the orbit with the index `x = (j₃, j₂, t₁, t₀)`. -/
def orbitPlaq (N : Fin 4 → ℕ) (x : ℕ × ℕ × ZMod (N 1) × ZMod (N 0)) : Plaquette4D N :=
  (mkSite4D (N := N) x.2.2.2 x.2.2.1 ((2 * x.2.1 + 1 : ℕ) : ZMod (N 2))
    ((2 * x.1 + 1 : ℕ) : ZMod (N 3)), ⟨(0, 1), lt01⟩)

/-- The plaquettes of the orbit are distinct. -/
theorem orbitPlaq_injOn [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ)
    (hk : ∀ μ, 1 ≤ k μ) :
    Set.InjOn (orbitPlaq N)
      (↑(Finset.range (2 ^ (k 3 - 1)) ×ˢ (Finset.range (2 ^ (k 2 - 1)) ×ˢ
        ((Finset.univ : Finset (ZMod (N 1))) ×ˢ (Finset.univ : Finset (ZMod (N 0)))))) :
          Set (ℕ × ℕ × ZMod (N 1) × ZMod (N 0))) := by
  have hN2 : N 2 = 2 * 2 ^ (k 2 - 1) := by rw [hN 2]; exact two_pow_eq_two_mul (hk 2)
  have hN3 : N 3 = 2 * 2 ^ (k 3 - 1) := by rw [hN 3]; exact two_pow_eq_two_mul (hk 3)
  intro x hx y hy hxy
  have hxS := Finset.mem_coe.mp hx
  have hyS := Finset.mem_coe.mp hy
  have hx3 : x.1 < 2 ^ (k 3 - 1) := Finset.mem_range.mp (Finset.mem_product.mp hxS).1
  have hx2 : x.2.1 < 2 ^ (k 2 - 1) :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hxS).2).1
  have hy3 : y.1 < 2 ^ (k 3 - 1) := Finset.mem_range.mp (Finset.mem_product.mp hyS).1
  have hy2 : y.2.1 < 2 ^ (k 2 - 1) :=
    Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hyS).2).1
  have hsite : mkSite4D (N := N) x.2.2.2 x.2.2.1 ((2 * x.2.1 + 1 : ℕ) : ZMod (N 2))
        ((2 * x.1 + 1 : ℕ) : ZMod (N 3)) =
      mkSite4D (N := N) y.2.2.2 y.2.2.1 ((2 * y.2.1 + 1 : ℕ) : ZMod (N 2))
        ((2 * y.1 + 1 : ℕ) : ZMod (N 3)) :=
    congrArg (fun p : Plaquette4D N ↦ p.1) hxy
  have h0 : x.2.2.2 = y.2.2.2 := congrFun hsite 0
  have h1 : x.2.2.1 = y.2.2.1 := congrFun hsite 1
  have h2 : ((2 * x.2.1 + 1 : ℕ) : ZMod (N 2)) = ((2 * y.2.1 + 1 : ℕ) : ZMod (N 2)) :=
    congrFun hsite 2
  have h3 : ((2 * x.1 + 1 : ℕ) : ZMod (N 3)) = ((2 * y.1 + 1 : ℕ) : ZMod (N 3)) :=
    congrFun hsite 3
  have hx2' : 2 * x.2.1 + 1 < N 2 := by omega
  have hy2' : 2 * y.2.1 + 1 < N 2 := by omega
  have hx3' : 2 * x.1 + 1 < N 3 := by omega
  have hy3' : 2 * y.1 + 1 < N 3 := by omega
  have h2v := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt hx2', ZMod.val_natCast_of_lt hy2'] at h2v
  have h3v := congrArg ZMod.val h3
  rw [ZMod.val_natCast_of_lt hx3', ZMod.val_natCast_of_lt hy3'] at h3v
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext h1 h0))

/-- The sum of a nonnegative function of the plaquettes over the orbit is at most its sum over
all the plaquettes. -/
theorem orbit_sum_le [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ)
    (hk : ∀ μ, 1 ≤ k μ) (f : Plaquette4D N → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ j₃ ∈ Finset.range (2 ^ (k 3 - 1)), ∑ j₂ ∈ Finset.range (2 ^ (k 2 - 1)),
        ∑ t₁ : ZMod (N 1), ∑ t₀ : ZMod (N 0),
          f (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
            ((2 * j₃ + 1 : ℕ) : ZMod (N 3)), ⟨(0, 1), lt01⟩) ≤
      ∑ p : Plaquette4D N, f p := by
  classical
  have hflat := sum_nested_eq_sum_product (α := ZMod (N 1)) (γ := ZMod (N 0))
    (2 ^ (k 3 - 1)) (2 ^ (k 2 - 1))
    (fun j₃ j₂ t₁ t₀ ↦ f (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
      ((2 * j₃ + 1 : ℕ) : ZMod (N 3)), ⟨(0, 1), lt01⟩))
  have himg := Finset.sum_image (f := f) (orbitPlaq_injOn k hN hk)
  have huniv : ∑ p ∈ (Finset.range (2 ^ (k 3 - 1)) ×ˢ (Finset.range (2 ^ (k 2 - 1)) ×ˢ
      ((Finset.univ : Finset (ZMod (N 1))) ×ˢ (Finset.univ : Finset (ZMod (N 0)))))).image
        (orbitPlaq N), f p ≤ ∑ p : Plaquette4D N, f p :=
    Finset.sum_le_univ_sum_of_nonneg hf
  exact (hflat.trans himg.symm).le.trans huniv

end Orbit

/-! ## 2b. The orbit pays at most the deficit of the whole action -/

section OrbitDeficit

variable {G : Type*} [Group G]

/-- The orbit's deficit sum is at most `β` times the deficit of the whole action. -/
theorem orbitDeficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hmax : ∀ g, s g ≤ s 1)
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (U : Link4D N → G) :
    orbitDeficit θ s k U ≤
      β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ)) - β * plaqSum s U := by
  have hβ : 0 ≤ β := hθ0.trans hθβ
  have horb := orbit_sum_le k hN hk
    (fun p : Plaquette4D N ↦ β * (s 1 - s (plaquetteHolonomy4D U p)))
    (fun p ↦ mul_nonneg hβ (sub_nonneg.mpr (hmax _)))
  have h1 : ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)) =
      s 1 * (Fintype.card (Plaquette4D N) : ℝ) -
        ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hall : ∑ p : Plaquette4D N, β * (s 1 - s (plaquetteHolonomy4D U p)) =
      β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ)) -
        β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p) := by
    rw [← Finset.mul_sum, h1, mul_sub]
  refine le_trans ?_ (horb.trans (le_of_eq hall))
  unfold orbitDeficit
  exact Finset.sum_le_sum fun j₃ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
    Finset.sum_le_sum fun t₁ _ ↦ Finset.sum_le_sum fun t₀ _ ↦
      mul_le_mul_of_nonneg_right hθβ (sub_nonneg.mpr (hmax _))

end OrbitDeficit

/-! ## 3. The axis permutations on one plaquette -/

section Perm

variable {G : Type*} [Group G] [MeasurableSpace G] {N : Fin 4 → ℕ}

/-- An axis permutation that reverses the two directions of a plaquette: the value at the
permuted configuration is the value of the plaquette of the preimage plane at the pulled-back
site (the holonomy is inverted, and `s` is invariant under inverse). -/
theorem plaqVal_perm_rev {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (σ : Equiv.Perm (Fin 4))
    (U : Link4D (N ∘ σ) → G) (y : Site4D N) {a b a' b' : Fin 4} (hab : a < b)
    (hab' : a' < b') (ha : σ b' = a) (hb : σ a' = b) :
    plaqVal s a b hab (permLinkConfig G σ U) y = plaqVal s a' b' hab' U (permSitePull σ y) := by
  subst ha hb
  have hhol : plaquetteHolonomy4D (permLinkConfig G σ U) (y, ⟨(σ b', σ a'), hab⟩) =
      (plaquetteHolonomy4D U (permSitePull σ y, ⟨(a', b'), hab'⟩))⁻¹ := by
    unfold plaquetteHolonomy4D
    dsimp only
    rw [permLinkConfig_apply G σ U y b',
      permLinkConfig_apply G σ U (shiftSite4D y (σ b')) a',
      permLinkConfig_apply G σ U (shiftSite4D y (σ a')) b',
      permLinkConfig_apply G σ U y a',
      permSitePull_shift σ y b', permSitePull_shift σ y a']
    group
  unfold plaqVal
  rw [hhol, hs_inv]

end Perm

/-! ## 4. Continuity -/

section Continuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Fin 4 → ℕ}

/-- The value of a continuous plaquette function on one plaquette is continuous in the
configuration. -/
theorem continuous_plaqVal {s : G → ℝ} (hs : Continuous s) (a b : Fin 4) (hab : a < b)
    (x : Site4D N) : Continuous (fun U : Link4D N → G ↦ plaqVal s a b hab U x) :=
  hs.comp (continuous_plaquetteHolonomy4D G (x, ⟨(a, b), hab⟩))

/-- The orbit product of a continuous `h` of a continuous plaquette function is continuous. -/
theorem continuous_orbitProd [∀ μ, NeZero (N μ)] {h : ℝ → ℝ} (hh : Continuous h) {s : G → ℝ}
    (hs : Continuous s) (k : Fin 4 → ℕ) :
    Continuous (fun U : Link4D N → G ↦ orbitProd h s k U) := by
  unfold orbitProd
  exact continuous_finsetProd _ fun j₃ _ ↦ continuous_finsetProd _ fun j₂ _ ↦
    continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun t₀ _ ↦
      hh.comp (continuous_plaqVal hs 0 1 lt01 _)

end Continuity

/-! ## 5. The four doubling steps -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Step 0: the doubling along the axis `0` (the plaquette has a time side). -/
theorem chess_step0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ^ (2 ^ k 0) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ t₀ : ZMod (N 0), h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ 0 1 1))) := by
  let g0 : (Link4D N → G) → ZMod (N 0) → ℝ :=
    fun U t₀ ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ 0 1 1))
  have hN0_even : N 0 = 2 * 2 ^ (k 0 - 1) := by rw [hN 0]; exact two_pow_eq_two_mul (hk 0)
  exact ymExpect4D_dyadic_slab_axis0 G (N := N) (k := k 0) (hN 0) (hk 0)
    hs hs_conj hs_inv β g0
    (fun t₀ ↦ hh.comp (continuous_plaqVal hs 0 1 lt01 _))
    (fun U t₀ ↦ hh0 _)
    (fun t ht U V hUV ↦ by
      unfold g0
      have hv : ((mkSite4D (N := N) (t : ZMod (N 0)) 0 1 1) 0).val < 2 ^ (k 0 - 1) := by
        change ((t : ZMod (N 0))).val < 2 ^ (k 0 - 1)
        rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
      rw [plaqVal_supp_time hN0_even s 1 lt01 hv hUV])
    (fun U t₀ ↦ by
      unfold g0
      rw [plaqVal_refl_time hs_conj hs_inv]
      have h0 : mkSite4D (N := N) t₀ 0 1 1 0 = t₀ := rfl
      have hu : Function.update (mkSite4D (N := N) t₀ 0 1 1) 0 (-t₀ - 1) =
          mkSite4D (N := N) (-t₀ - 1) 0 1 1 := by
        ext ν; fin_cases ν <;> simp [mkSite4D]
      rw [h0, hu])
    (fun U j t₀ ↦ by
      unfold g0
      rw [plaqVal_shift0]
      have hu : shift0Site j (mkSite4D (N := N) t₀ 0 1 1) =
          mkSite4D (N := N) (t₀ + (j : ZMod (N 0))) 0 1 1 := by
        ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
      rw [hu])

/-- Step 1: the doubling along the axis `1`, through the exchange of the axes `0` and `1` (the
plaquette is again one with a time side, its orientation reversed). -/
theorem chess_step1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ 0 1 1)))) ^ (2 ^ k 1) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ 1 1))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_perm_axes G hs_inv β N σ]
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ 1 1) =
        plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1) := by
    intro U t₀ t₁
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt01 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ 1 1) =
        mkSite4D (N := N ∘ σ) t₁ t₀ 1 1 := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  simp_rw [hpull]
  let g1 : (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun U t₁ ↦ ∏ t₀ : ZMod ((N ∘ σ) 1),
      h (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1))
  have hN1_even : (N ∘ σ) 0 = 2 * 2 ^ (k 1 - 1) := by
    change N 1 = _; rw [hN 1]; exact two_pow_eq_two_mul (hk 1)
  exact ymExpect4D_dyadic_slab_axis0 G (N := N ∘ σ) (k := k 1) (hN 1) (hk 1)
    hs hs_conj hs_inv β g1
    (fun t₁ ↦ continuous_finsetProd _ fun t₀ _ ↦ hh.comp (continuous_plaqVal hs 0 1 lt01 _))
    (fun U t₁ ↦ Finset.prod_nonneg fun t₀ _ ↦ hh0 _)
    (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₀ 1 1) 0).val <
          2 ^ (k 1 - 1) := by
        change ((t : ZMod ((N ∘ σ) 0))).val < 2 ^ (k 1 - 1)
        rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
      rw [plaqVal_supp_time hN1_even s 1 lt01 hv hUV])
    (fun U t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_refl_time hs_conj hs_inv]
      have h0 : mkSite4D (N := N ∘ σ) t₁ t₀ 1 1 0 = t₁ := rfl
      have hu : Function.update (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1) 0 (-t₁ - 1) =
          mkSite4D (N := N ∘ σ) (-t₁ - 1) t₀ 1 1 := by
        ext ν; fin_cases ν <;> simp [mkSite4D]
      rw [h0, hu])
    (fun U j t₁ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_shift0]
      have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₁ t₀ 1 1) =
          mkSite4D (N := N ∘ σ) (t₁ + (j : ZMod ((N ∘ σ) 0))) t₀ 1 1 := by
        ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
      rw [hu])

/-- Step 2: the doubling of the odd slices along the axis `2`, through the exchange of the axes
`0` and `2` (the plaquette becomes a plaquette of space, of the plane `(1, 2)`). -/
theorem chess_step2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ 1 1)))) ^ (2 ^ (k 2 - 1)) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ j₂ ∈ Finset.range (2 ^ (k 2 - 1)), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U
            (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2)) 1))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_perm_axes G hs_inv β N σ]
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ t₂ 1) =
        plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) := by
    intro U t₀ t₁ t₂
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt12 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ 1) =
        mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1 := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  simp_rw [hpull]
  let g2 : (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun U t₂ ↦ ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 2),
      h (plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1))
  have hN2_even : (N ∘ σ) 0 = 2 * 2 ^ (k 2 - 1) := by
    change N 2 = _; rw [hN 2]; exact two_pow_eq_two_mul (hk 2)
  exact ymExpect4D_dyadic_odd_slice_axis0 G (N := N ∘ σ) (k := k 2) (hN 2) (hk 2)
    hs hs_conj hs_inv β g2
    (fun t₂ ↦ continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun t₀ _ ↦
      hh.comp (continuous_plaqVal hs 1 2 lt12 _))
    (fun U t₂ ↦ Finset.prod_nonneg fun t₁ _ ↦ Finset.prod_nonneg fun t₀ _ ↦ hh0 _)
    (fun t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁ t₀ 1) 0).val ≤
          2 ^ (k 2 - 1) := by
        change ((t : ZMod ((N ∘ σ) 0))).val ≤ 2 ^ (k 2 - 1)
        have hlt : t < (N ∘ σ) 0 := by
          have hp : 0 < 2 ^ (k 2 - 1) := by positivity
          omega
        rw [ZMod.val_natCast_of_lt hlt]; exact ht
      rw [plaqVal_supp_space s 1 2 lt12 (by decide) hv hUV])
    (fun U t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_refl_space hs_conj hs_inv 1 2 lt12 (by decide)]
      have h0 : mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1 0 = t₂ := rfl
      have hu : Function.update (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) 0 (-t₂) =
          mkSite4D (N := N ∘ σ) (-t₂) t₁ t₀ 1 := by
        ext ν; fin_cases ν <;> simp [mkSite4D]
      rw [h0, hu])
    (fun U j t₂ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₀ _ ↦ by
      rw [plaqVal_shift0]
      have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ 1) =
          mkSite4D (N := N ∘ σ) (t₂ + (j : ZMod ((N ∘ σ) 0))) t₁ t₀ 1 := by
        ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
      rw [hu])

/-- Step 3: the doubling of the odd slices along the axis `3`, through the exchange of the axes
`0` and `3` (the plaquette becomes a plaquette of space, of the plane `(1, 3)`). -/
theorem chess_step3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N
        (fun U ↦ ∏ j₂ ∈ Finset.range (2 ^ (k 2 - 1)), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (plaqVal s 0 1 lt01 U
            (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2)) 1)))) ^
        (2 ^ (k 3 - 1)) ≤
      ymExpect4D G s β N
        (fun U ↦ ∏ j₃ ∈ Finset.range (2 ^ (k 3 - 1)), ∏ j₂ ∈ Finset.range (2 ^ (k 2 - 1)),
          ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
            h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * j₂ + 1 : ℕ) : ZMod (N 2))
              ((2 * j₃ + 1 : ℕ) : ZMod (N 3))))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  rw [← ymExpect4D_perm_axes G hs_inv β N σ, ← ymExpect4D_perm_axes G hs_inv β N σ]
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)) (t₃ : ZMod (N 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        plaqVal s 1 3 lt13 U (mkSite4D (N := N ∘ σ) t₃ t₁ t₂ t₀) := by
    intro U t₀ t₁ t₂ t₃
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt13 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        mkSite4D (N := N ∘ σ) t₃ t₁ t₂ t₀ := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  simp_rw [hpull]
  let g3 : (Link4D (N ∘ σ) → G) → ZMod ((N ∘ σ) 0) → ℝ :=
    fun U t₃ ↦ ∏ j₂ ∈ Finset.range (2 ^ (k 2 - 1)), ∏ t₁ : ZMod ((N ∘ σ) 1),
      ∏ t₀ : ZMod ((N ∘ σ) 3),
        h (plaqVal s 1 3 lt13 U (mkSite4D (N := N ∘ σ) t₃ t₁
          ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀))
  have hN3_even : (N ∘ σ) 0 = 2 * 2 ^ (k 3 - 1) := by
    change N 3 = _; rw [hN 3]; exact two_pow_eq_two_mul (hk 3)
  exact ymExpect4D_dyadic_odd_slice_axis0 G (N := N ∘ σ) (k := k 3) (hN 3) (hk 3)
    hs hs_conj hs_inv β g3
    (fun t₃ ↦ continuous_finsetProd _ fun j₂ _ ↦ continuous_finsetProd _ fun t₁ _ ↦
      continuous_finsetProd _ fun t₀ _ ↦ hh.comp (continuous_plaqVal hs 1 3 lt13 _))
    (fun U t₃ ↦ Finset.prod_nonneg fun j₂ _ ↦ Finset.prod_nonneg fun t₁ _ ↦
      Finset.prod_nonneg fun t₀ _ ↦ hh0 _)
    (fun t ht U V hUV ↦ Finset.prod_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0).val ≤ 2 ^ (k 3 - 1) := by
          change ((t : ZMod ((N ∘ σ) 0))).val ≤ 2 ^ (k 3 - 1)
          have hlt : t < (N ∘ σ) 0 := by
            have hp : 0 < 2 ^ (k 3 - 1) := by positivity
            omega
          rw [ZMod.val_natCast_of_lt hlt]; exact ht
        rw [plaqVal_supp_space s 1 3 lt13 (by decide) hv hUV])
    (fun U t₃ ↦ Finset.prod_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_refl_space hs_conj hs_inv 1 3 lt13 (by decide)]
        have h0 : mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ 0 = t₃ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0 (-t₃) =
            mkSite4D (N := N ∘ σ) (-t₃) t₁ ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
    (fun U j t₃ ↦ Finset.prod_congr rfl fun j₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) =
            mkSite4D (N := N ∘ σ) (t₃ + (j : ZMod ((N ∘ σ) 0))) t₁
              ((2 * j₂ + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])

/-! ## 6. PC1: the chessboard estimate for one plaquette -/

/-- **PC1, THE CHESSBOARD ESTIMATE FOR ONE PLAQUETTE.**  On a box with `N μ = 2 ^ k μ`,
`1 ≤ k μ`, for a continuous plaquette function invariant under conjugation and under inverse and
a continuous `h ≥ 0`: the expectation of `h` of the plaquette of the plane `(0, 1)` at the site
`(0, 0, 1, 1)`, to the power `2 ^ k 0 * 2 ^ k 1 * 2 ^ (k 2 - 1) * 2 ^ (k 3 - 1)` (a quarter of
the number of sites), is at most the expectation of the product of `h` over the plaquette's
orbit. -/
theorem ymExpect4D_chessboard_plaquette {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) :
    (ymExpect4D G s β N (fun U ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ^
        (2 ^ k 0 * 2 ^ k 1 * 2 ^ (k 2 - 1) * 2 ^ (k 3 - 1)) ≤
      ymExpect4D G s β N (fun U ↦ orbitProd h s k U) := by
  have h0 := chess_step0 k hN hk hs hs_conj hs_inv β hh hh0
  have h1 := chess_step1 k hN hk hs hs_conj hs_inv β hh hh0
  have h2 := chess_step2 k hN hk hs hs_conj hs_inv β hh hh0
  have h3 := chess_step3 k hN hk hs hs_conj hs_inv β hh hh0
  have hE0 : 0 ≤ ymExpect4D G s β N
      (fun U ↦ h (plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1))) :=
    ymExpect4D_nonneg G hs β N fun U ↦ hh0 _
  have a1 := (pow_le_pow_left₀ (pow_nonneg hE0 _) h0 (2 ^ k 1)).trans h1
  have a2 := (pow_le_pow_left₀ (pow_nonneg (pow_nonneg hE0 _) _) a1 (2 ^ (k 2 - 1))).trans h2
  have a3 := (pow_le_pow_left₀ (pow_nonneg (pow_nonneg (pow_nonneg hE0 _) _) _) a2
    (2 ^ (k 3 - 1))).trans h3
  rw [pow_mul, pow_mul, pow_mul]
  exact a3

/-! ## 7. PC2: the exponential moment of the deficit of one plaquette -/

/-- The expectation of the orbit product of `exp (θ (s 1 - s (U_p)))`, times the partition
function, is at most the Boltzmann weight of `s 1` on every plaquette (`0 ≤ θ ≤ β`): the
orbit's plaquettes are distinct, so the product is paid by the action. -/
theorem ymExpect4D_orbitProd_exp_mul_partition_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ}
    (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N (fun U ↦ orbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s k U) *
        wilsonPartition4D G s β N ≤
      Real.exp (β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ))) := by
  have hZ := wilsonPartition4D_pos G hs β N
  have hFcont : Continuous (fun U : Link4D N → G ↦
      orbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s k U) :=
    continuous_orbitProd
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      hs k
  have hpt : ∀ U : Link4D N → G,
      wilsonBoltzmann4D s β U * orbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s k U ≤
        Real.exp (β * (s 1 * (Fintype.card (Plaquette4D N) : ℝ))) := by
    intro U
    have key := orbitDeficit_le k hN hk hmax hθ0 hθβ U
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, orbitProd_exp_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint := integral_mono (integrable_boltzmann_mul G hs β N hFcont) (integrable_const _) hpt
  rw [integral_const, probReal_univ, one_smul] at hint
  unfold ymExpect4D
  rw [div_mul_cancel₀ _ hZ.ne']
  exact hint

/-- **PC2, THE EXPONENTIAL MOMENT OF THE DEFICIT OF ONE PLAQUETTE.**  On a dyadic box, with
`s ≤ s 1` and a floor `m` of the plaquette on an open `W ∋ 1`: for `0 ≤ θ ≤ β` the expectation
of `exp (θ (s 1 - s (U_p)))` at the plaquette of the plane `(0, 1)` at the site `(0, 0, 1, 1)`
is at most `(probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))`: no box, and the coupling only through
the floor. -/
theorem ymExpect4D_exp_plaquette_deficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) :
    ymExpect4D G s β N
        (fun U ↦ Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m)) := by
  have hβ : 0 ≤ β := hθ0.trans hθβ
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = 2 ^ k 0 * 2 ^ k 1 * 2 ^ (k 2 - 1) * 2 ^ (k 3 - 1) := ⟨_, rfl⟩
  have hVne : V ≠ 0 := by rw [hV]; positivity
  have hcardL : Fintype.card (Link4D N) = 16 * V := by
    rw [card_link4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3, hV,
      two_pow_eq_two_mul (hk 2), two_pow_eq_two_mul (hk 3)]
    ring
  have hcardP : (Fintype.card (Plaquette4D N) : ℝ) = 24 * (V : ℝ) := by
    have hnat : Fintype.card (Plaquette4D N) = 24 * V := by
      rw [card_plaquette4D, Fin.prod_univ_four, hN 0, hN 1, hN 2, hN 3, hV,
        two_pow_eq_two_mul (hk 2), two_pow_eq_two_mul (hk 3)]
      ring
    rw [hnat]; norm_num
  have hX0 : 0 ≤ ymExpect4D G s β N (fun U ↦
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) :=
    ymExpect4D_nonneg G hs β N fun U ↦ (Real.exp_pos _).le
  have hch : (ymExpect4D G s β N (fun U ↦
      Real.exp (θ * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1))))) ^ V ≤
        ymExpect4D G s β N (fun U ↦ orbitProd (fun r ↦ Real.exp (θ * (s 1 - r))) s k U) := by
    rw [hV]
    exact ymExpect4D_chessboard_plaquette k hN hk hs hs_conj hs_inv β
      (h := fun r ↦ Real.exp (θ * (s 1 - r)))
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      (fun r ↦ (Real.exp_pos _).le)
  have hA := ymExpect4D_orbitProd_exp_mul_partition_le k hN hk hs hmax hθ0 hθβ
  rw [hcardP] at hA
  have hlow := wilsonPartition4D_ge_smallBall hs hW hm hβ N
  rw [hcardL, hcardP] at hlow
  exact chess_arith hVne hX0 hv hch hA hlow

/-- **PC2 as staked.**  At `θ = β / 2`: the expectation of `exp ((β / 2) (s 1 - s (U_p)))` is
at most `(probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))`, at every `β ≥ 0`. -/
theorem ymExpect4D_exp_half_plaquette_deficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) :
    ymExpect4D G s β N
        (fun U ↦ Real.exp (β / 2 * (s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)))) ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m)) :=
  ymExpect4D_exp_plaquette_deficit_le k hN hk hs hs_conj hs_inv hmax hW h1W hm
    (by linarith) (by linarith)

/-! ## 8. Chernoff's inequality and PC3, the large-field bound -/

/-- **CHERNOFF'S INEQUALITY FOR THE DEFICIT OF A PLAQUETTE.**  On every box, for every plaquette
`p` and every `θ ≥ 0`: a bound `K` of the expectation of `exp (θ (s 1 - s (U_p)))` gives the
bound `exp (-(θ δ)) * K` of the probability of the deficit `s 1 - s (U_p)` being at least
`δ`. -/
theorem wilsonProb4D_deficit_le_of_expMoment {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (p : Plaquette4D N) {θ δ K : ℝ} (hθ : 0 ≤ θ)
    (hmom : ymExpect4D G s β N
      (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ K) :
    wilsonProb4D G s β N {U | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      Real.exp (-(θ * δ)) * K := by
  have hcont : Continuous (fun U : Link4D N → G ↦ s 1 - s (plaquetteHolonomy4D U p)) :=
    continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hmeas : MeasurableSet {U : Link4D N → G | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} :=
    (isClosed_le continuous_const hcont).measurableSet
  have hFcont : Continuous (fun U : Link4D N → G ↦
      Real.exp (-(θ * δ)) * Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hcont))
  have hle := wilsonProb4D_le_ymExpect4D G hs β N hmeas hFcont
    (fun U ↦ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    (fun U hU ↦ by
      have hU' : δ ≤ s 1 - s (plaquetteHolonomy4D U p) := hU
      have h1 : (1 : ℝ) ≤
          Real.exp (-(θ * δ) + θ * (s 1 - s (plaquetteHolonomy4D U p))) :=
        Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hU' hθ])
      rw [Real.exp_add] at h1
      exact h1)
  have hEq := ymExpect4D_const_mul G s β N (Real.exp (-(θ * δ)))
    (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p))))
  exact (hle.trans (le_of_eq hEq)).trans
    (mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le)

/-- The large-field bound from a floor of the plaquette at `δ / 96`: on a dyadic box, at every
`β ≥ 0`, the probability of a deficit of at least `δ` at the plaquette of the plane `(0, 1)` at
the site `(0, 0, 1, 1)` is at most `(probHaar G W)⁻¹ ^ 16 * exp (-(β δ / 4))`. -/
theorem plaquette_largeField_of_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) :
    wilsonProb4D G s β N
        {U | δ ≤ s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)} ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  have hmom := ymExpect4D_exp_half_plaquette_deficit_le k hN hk hs hs_conj hs_inv hmax hW h1W
    hm hβ
  have hch := wilsonProb4D_deficit_le_of_expMoment hs β
    ((mkSite4D (N := N) 0 0 1 1, ⟨(0, 1), lt01⟩) : Plaquette4D N) (δ := δ)
    (by linarith : (0 : ℝ) ≤ β / 2) hmom
  have h2 : Real.exp (-(β * δ / 4)) =
      Real.exp (-(β / 2 * δ)) * Real.exp (24 * β * (s 1 - (s 1 - δ / 96))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : Real.exp (-(β / 2 * δ)) * ((((probHaar G) W).toReal)⁻¹ ^ 16 *
      Real.exp (24 * β * (s 1 - (s 1 - δ / 96)))) =
        (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
    rw [h2]
    ring
  exact hch.trans (le_of_eq he)

/-- **PC3, THE LARGE-FIELD BOUND.**  For a continuous plaquette function invariant under
conjugation and under inverse and largest at the identity, and every deficit `δ > 0`, there is
a constant `C > 0` such that at every `β ≥ 0` and on every dyadic box the probability of a
deficit of at least `δ` at the plaquette of the plane `(0, 1)` at the site `(0, 0, 1, 1)` is at
most `C * exp (-(β δ / 4))`.  The constant is free of the box and of the coupling. -/
theorem plaquette_largeField_bound {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (k : Fin 4 → ℕ), (∀ μ, N μ = 2 ^ k μ) → (∀ μ, 1 ≤ k μ) →
      wilsonProb4D G s β N
          {U | δ ≤ s 1 - plaqVal s 0 1 lt01 U (mkSite4D (N := N) 0 0 1 1)} ≤
        C * Real.exp (-(β * δ / 4)) := by
  obtain ⟨W, hW, h1W, hm⟩ := exists_open_plaquette_floor hs (η := δ / 96) (by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  refine ⟨(((probHaar G) W).toReal)⁻¹ ^ 16, pow_pos (inv_pos.mpr hv) _, ?_⟩
  intro β hβ N _ k hN hk
  exact plaquette_largeField_of_floor k hN hk hs hs_conj hs_inv hmax hW h1W hm hβ

end Main

end

end Aperanton.PlaquetteChessboard4D

#print axioms Aperanton.PlaquetteChessboard4D.ymExpect4D_chessboard_plaquette
#print axioms Aperanton.PlaquetteChessboard4D.ymExpect4D_orbitProd_exp_mul_partition_le
#print axioms Aperanton.PlaquetteChessboard4D.ymExpect4D_exp_plaquette_deficit_le
#print axioms Aperanton.PlaquetteChessboard4D.ymExpect4D_exp_half_plaquette_deficit_le
#print axioms Aperanton.PlaquetteChessboard4D.wilsonProb4D_deficit_le_of_expMoment
#print axioms Aperanton.PlaquetteChessboard4D.plaquette_largeField_of_floor
#print axioms Aperanton.PlaquetteChessboard4D.plaquette_largeField_bound
