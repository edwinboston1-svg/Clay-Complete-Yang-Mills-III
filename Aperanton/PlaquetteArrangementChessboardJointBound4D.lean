/-
  Aperanton.PlaquetteArrangementChessboardJointBound4D
  The reflection estimate on the four axes for an ARRANGEMENT of several functions of the
  plaquettes of one reflection orbit, on a box of four even sides. (UNB) is not proved; (A) is
  not proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.EvenBoxPlaquetteChessboard4D
import Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

/-!
# The chessboard on the four axes for an arrangement of plaquette functions

WHY. The library's estimate for one plaquette (`ymExpect4D_chessboard_plaquette_even`, row `EB2`)
bounds ONE function of ONE plaquette by the total over the plaquette's orbit under the site
reflections. The sum over sets of rough cells on the line that gives `hoffB` needs the bound of
a product of DIFFERENT functions at DIFFERENT plaquettes of the orbit (a rough plaquette here,
nothing there). Roots 855 and 856 are that bound along one axis. This module runs them along
the four axes in turn; the kinds of one axis are the arrangements of the other axes.

THE ORBIT. The plaquettes of the plane `(0, 1)` at the sites `(t₀, t₁, 2 k₂ + 1, 2 k₃ + 1)`:
every `t₀`, every `t₁`, the odd places of the axes `2` and `3` (`orbitPlaqVal`).

WHAT THE MODULE HOLDS, on a box with `N μ = 2 n μ`, for a finite family of continuous functions
`h a ≥ 0` of the plaquette value and weights `w a > 0`.

* `PAC0` (`orbit_step0`), `PAC1` (`orbit_step1`): the two axes along which the plaquette is a
  slab function (root 855; the axis `1` through the exchange of the axes `0` and `1`).
* `PAC2` (`orbit_step2`), `PAC3` (`orbit_step3`): the two axes on which the plaquette sits on a
  hyperplane of sites (the odd slices of root 856, through the exchanges of the axis `0` with
  the axes `2` and `3`); the half sides `n 2`, `n 3` are even.
* `PAC4` (`ymExpect4D_orbit_arrangement_le`). THE FOUR AXES. If for each kind `a` the
  expectation of the product of `h a` over the whole orbit is at most the product of `w a` over
  the orbit, then for EVERY arrangement `τ` of kinds on the orbit
  `ymExpect4D (∏ over the orbit of h (τ ·)) ≤ ∏ over the orbit of w (τ ·)`.
* `PAC5` (`ymExpect4D_orbit_set_joint_le`). THE JOINT BOUND FOR A SET OF PLAQUETTES. For one
  continuous `h ≥ 0` whose product over the whole orbit has the expectation at most `W` to the
  number of plaquettes of the orbit, and EVERY set `S` of plaquettes of the orbit:
  `ymExpect4D (∏ over S of h) ≤ W ^ S.card`.

WHAT IT IS NOT. One orbit: the plaquettes of the plane `(0, 1)` at the odd places of the axes
`2` and `3`. The other five planes are reached by the exchanges of the axes, and the even
places by a shift of one step; a set of plaquettes of several orbits is bounded through
Hölder's inequality over the orbits, which is not in this module. The hypothesis of `PAC5` (the
bound of the all-orbit total) is the library's for the exponential of the deficit (rows `EB3`
of `EvenBoxPlaquetteChessboard4D`), in the indexing of the odd places by a range; the passage
between the two indexings is not in this module. It binds `ymExpect4D`; it holds for every
compact group and every coupling.
-/

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.EvenSideChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.MultiFunctionSlabChessboardJointBound4D
open Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

namespace Aperanton.PlaquetteArrangementChessboardJointBound4D

noncomputable section

/-! ## Section 0. Nested products in another order -/

theorem prod_rot3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∏ a, ∏ b, ∏ c, f a b c = ∏ c, ∏ a, ∏ b, f a b c := by
  calc ∏ a, ∏ b, ∏ c, f a b c = ∏ a, ∏ c, ∏ b, f a b c :=
        Finset.prod_congr rfl fun a _ ↦ Finset.prod_comm
    _ = ∏ c, ∏ a, ∏ b, f a b c := Finset.prod_comm

theorem prod_rot4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∏ a, ∏ b, ∏ c, ∏ d, f a b c d = ∏ d, ∏ a, ∏ b, ∏ c, f a b c d := by
  calc ∏ a, ∏ b, ∏ c, ∏ d, f a b c d = ∏ a, ∏ d, ∏ b, ∏ c, f a b c d :=
        Finset.prod_congr rfl fun a _ ↦ prod_rot3 (f a)
    _ = ∏ d, ∏ a, ∏ b, ∏ c, f a b c d := Finset.prod_comm

/-! ## Section 1. The orbit and the two slab axes -/

section Main

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The plaquette function at the plaquette of the plane `(0, 1)` at the site
    `(t₀, t₁, 2 k₂ + 1, 2 k₃ + 1)`. -/
abbrev orbitPlaqVal {N : Fin 4 → ℕ} (s : G → ℝ) (n : Fin 4 → ℕ) (U : Link4D N → G)
    (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1)) (k₂ : ZMod (n 2)) (k₃ : ZMod (n 3)) : ℝ :=
  plaqVal s 0 1 lt01 U (mkSite4D (N := N) t₀ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2))
    ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)))

/-- **`PAC0` (`orbit_step0`).** The axis `0`. If every arrangement that does not depend on `t₀`
    has the bound, every arrangement has it. -/
theorem orbit_step0 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} [Finite A] (h : A → ℝ → ℝ) (hh : ∀ a, Continuous (h a))
    (hh0 : ∀ a r, 0 ≤ h a r) (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hC1 : ∀ τ₁ : ZMod (N 1) → ZMod (n 2) → ZMod (n 3) → A,
      ymExpect4D G s β N (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        ∏ t₀ : ZMod (N 0), h (τ₁ t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
        ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₀ : ZMod (N 0),
          w (τ₁ t₁ k₂ k₃))
    (τ : ZMod (N 0) → ZMod (N 1) → ZMod (n 2) → ZMod (n 3) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3), h (τ t₀ t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
      ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        w (τ t₀ t₁ k₂ k₃) := by
  have hN0 : N 0 = 2 * n 0 := hN 0
  have hn0 : 0 < n 0 := half_side_pos hN 0
  exact ymExpect4D_multi_slab_chess_axis0 (N := N) (n := n 0) hN0 hn0 hs hs_conj hs_inv β
    (A := ZMod (N 1) → ZMod (n 2) → ZMod (n 3) → A)
    (fun b U t₀ ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
      h (b t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃))
    (fun b t₀ ↦ continuous_finsetProd _ fun t₁ _ ↦ continuous_finsetProd _ fun k₂ _ ↦
      continuous_finsetProd _ fun k₃ _ ↦ (hh _).comp (continuous_plaqVal hs 0 1 lt01 _))
    (fun b U t₀ ↦ Finset.prod_nonneg fun t₁ _ ↦ Finset.prod_nonneg fun k₂ _ ↦
      Finset.prod_nonneg fun k₃ _ ↦ hh0 _ _)
    (fun b t ht U V hUV ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        have hv : ((mkSite4D (N := N) (t : ZMod (N 0)) t₁
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))) 0).val <
            n 0 := by
          change ((t : ZMod (N 0))).val < n 0
          rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
        simp only [orbitPlaqVal]
        rw [plaqVal_supp_time hN0 s 1 lt01 hv hUV])
    (fun b U t₀ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        simp only [orbitPlaqVal]
        rw [plaqVal_refl_time hs_conj hs_inv]
        have h0 : mkSite4D (N := N) t₀ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)) 0 = t₀ := rfl
        have hu : Function.update (mkSite4D (N := N) t₀ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))) 0 (-t₀ - 1) =
            mkSite4D (N := N) (-t₀ - 1) t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)) := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
    (fun b U j t₀ ↦ Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun k₂ _ ↦
      Finset.prod_congr rfl fun k₃ _ ↦ by
        simp only [orbitPlaqVal]
        rw [plaqVal_shift0]
        have hu : shift0Site j (mkSite4D (N := N) t₀ t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))) =
            mkSite4D (N := N) (t₀ + (j : ZMod (N 0))) t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)) := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
    (fun b ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), w (b t₁ k₂ k₃))
    (fun b ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      hw _)
    (fun b ↦ by
      have hb := hC1 b
      have hL : (fun U : Link4D N → G ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1),
          ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
            h (b t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) = fun U ↦
          ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ t₀ : ZMod (N 0),
            h (b t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃) :=
        funext fun U ↦ (prod_rot4 fun (t₁ : ZMod (N 1)) (k₂ : ZMod (n 2)) (k₃ : ZMod (n 3))
          (t₀ : ZMod (N 0)) ↦ h (b t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)).symm
      have hR : ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₀ : ZMod (N 0),
          w (b t₁ k₂ k₃) =
          (∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), w (b t₁ k₂ k₃)) ^ (N 0) := by
        simp only [Finset.prod_const, Finset.card_univ, ZMod.card, Finset.prod_pow]
      exact le_of_eq_of_le (congrArg (ymExpect4D G s β N) hL) (hb.trans (le_of_eq hR)))
    τ

/-- **`PAC1` (`orbit_step1`).** The axis `1`, through the exchange of the axes `0` and `1`. If
    every arrangement that depends on `(k₂, k₃)` only has the bound, every arrangement that does
    not depend on `t₀` has it. -/
theorem orbit_step1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} [Finite A] (h : A → ℝ → ℝ) (hh : ∀ a, Continuous (h a))
    (hh0 : ∀ a r, 0 ≤ h a r) (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hC2 : ∀ τ₂ : ZMod (n 2) → ZMod (n 3) → A,
      ymExpect4D G s β N (fun U ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ t₁ : ZMod (N 1),
        ∏ t₀ : ZMod (N 0), h (τ₂ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
        ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
          w (τ₂ k₂ k₃))
    (τ : ZMod (N 1) → ZMod (n 2) → ZMod (n 3) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        ∏ t₀ : ZMod (N 0), h (τ t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
      ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₀ : ZMod (N 0),
        w (τ t₁ k₂ k₃) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)) (t₃ : ZMod (N 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀ t₂ t₃) := by
    intro U t₀ t₁ t₂ t₃
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt01 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        mkSite4D (N := N ∘ σ) t₁ t₀ t₂ t₃ := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  have hN1_even : (N ∘ σ) 0 = 2 * n 1 := by
    change N 1 = _; exact hN 1
  have hn1 : 0 < n 1 := half_side_pos hN 1
  have hconst : ∀ b : ZMod (n 2) → ZMod (n 3) → A,
      ymExpect4D G s β (N ∘ σ) (fun U ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3), ∏ t₀ : ZMod (N 0),
          h (b k₂ k₃) (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))) ≤
        (∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₀ : ZMod (N 0), w (b k₂ k₃)) ^ (N 1) := by
    intro b
    have hb := hC2 b
    unfold orbitPlaqVal at hb
    rw [← ymExpect4D_perm_axes G hs_inv β N σ] at hb
    simp_rw [hpull] at hb
    have hL : (fun U : Link4D (N ∘ σ) → G ↦ ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3), ∏ t₀ : ZMod (N 0),
          h (b k₂ k₃) (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))) =
        fun U ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (b k₂ k₃) (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)))) :=
      funext fun U ↦ (prod_rot3 fun (k₂ : ZMod (n 2)) (k₃ : ZMod (n 3)) (t₁ : ZMod (N 1)) ↦
        ∏ t₀ : ZMod (N 0), h (b k₂ k₃) (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀
          ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))).symm
    have hR : ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
        w (b k₂ k₃) =
        (∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₀ : ZMod (N 0), w (b k₂ k₃)) ^ (N 1) := by
      simp only [Finset.prod_const, Finset.card_univ, ZMod.card, Finset.prod_pow]
    exact le_of_eq_of_le (congrArg (ymExpect4D G s β (N ∘ σ)) hL) (hb.trans (le_of_eq hR))
  unfold orbitPlaqVal
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  simp_rw [hpull]
  exact ymExpect4D_multi_slab_chess_axis0 (N := N ∘ σ) (n := n 1) hN1_even hn1
    hs hs_conj hs_inv β (A := ZMod (n 2) → ZMod (n 3) → A)
    (fun b U t₁ ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ t₀ : ZMod ((N ∘ σ) 1),
      h (b k₂ k₃) (plaqVal s 0 1 lt01 U (mkSite4D (N := N ∘ σ) t₁ t₀
        ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)))))
    (fun b t₁ ↦ continuous_finsetProd _ fun k₂ _ ↦ continuous_finsetProd _ fun k₃ _ ↦
      continuous_finsetProd _ fun t₀ _ ↦ (hh _).comp (continuous_plaqVal hs 0 1 lt01 _))
    (fun b U t₁ ↦ Finset.prod_nonneg fun k₂ _ ↦ Finset.prod_nonneg fun k₃ _ ↦
      Finset.prod_nonneg fun t₀ _ ↦ hh0 _ _)
    (fun b t ht U V hUV ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₀
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0).val < n 1 := by
          change ((t : ZMod ((N ∘ σ) 0))).val < n 1
          rw [ZMod.val_natCast_of_lt (by omega)]; exact ht
        rw [plaqVal_supp_time hN1_even s 1 lt01 hv hUV])
    (fun b U t₁ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_refl_time hs_conj hs_inv]
        have h0 : mkSite4D (N := N ∘ σ) t₁ t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) 0 = t₁ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₁ t₀
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0 (-t₁ - 1) =
            mkSite4D (N := N ∘ σ) (-t₁ - 1) t₀ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
    (fun b U j t₁ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun k₃ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₁ t₀
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) =
            mkSite4D (N := N ∘ σ) (t₁ + (j : ZMod ((N ∘ σ) 0))) t₀
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2))
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
    (fun b ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₀ : ZMod ((N ∘ σ) 1), w (b k₂ k₃))
    (fun b ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      hw _)
    hconst τ

/-! ## Section 2. The two axes on which the plaquette sits on a hyperplane of sites -/

/-- **`PAC2` (`orbit_step2`).** The axis `2`, through the exchange of the axes `0` and `2`: the
    odd slices (root 856). If every arrangement that depends on `k₃` only has the bound, every
    arrangement that depends on `(k₂, k₃)` only has it. -/
theorem orbit_step2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' : ℕ} (h2 : n 2 = 2 * n₂')
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} [Finite A] (h : A → ℝ → ℝ) (hh : ∀ a, Continuous (h a))
    (hh0 : ∀ a r, 0 ≤ h a r) (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hC3 : ∀ τ₃ : ZMod (n 3) → A,
      ymExpect4D G s β N (fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1),
        ∏ t₀ : ZMod (N 0), h (τ₃ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
        ∏ k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
          w (τ₃ k₃))
    (τ : ZMod (n 2) → ZMod (n 3) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ t₁ : ZMod (N 1),
        ∏ t₀ : ZMod (N 0), h (τ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
      ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
        w (τ k₂ k₃) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
  have hpull : ∀ (U : Link4D (N ∘ σ) → G) (t₀ : ZMod (N 0)) (t₁ : ZMod (N 1))
      (t₂ : ZMod (N 2)) (t₃ : ZMod (N 3)),
      plaqVal s 0 1 lt01 (permLinkConfig G σ U) (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀ t₃) := by
    intro U t₀ t₁ t₂ t₃
    rw [plaqVal_perm_rev hs_inv σ U _ lt01 lt12 (by decide) (by decide)]
    have hx : permSitePull σ (mkSite4D (N := N) t₀ t₁ t₂ t₃) =
        mkSite4D (N := N ∘ σ) t₂ t₁ t₀ t₃ := by
      ext ν; fin_cases ν <;> rfl
    rw [hx]
  have hN2_even : (N ∘ σ) 0 = 2 * n 2 := by
    change N 2 = _; exact hN 2
  have hn2 : 0 < n 2 := half_side_pos hN 2
  have hconst : ∀ b : ZMod (n 3) → A,
      ymExpect4D G s β (N ∘ σ) (fun U ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (b k₃) (plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ)
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))) ≤
        (∏ k₃ : ZMod (n 3), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), w (b k₃)) ^ (n 2) := by
    intro b
    have hb := hC3 b
    unfold orbitPlaqVal at hb
    rw [← ymExpect4D_perm_axes G hs_inv β N σ] at hb
    simp_rw [hpull] at hb
    have hL : (fun U : Link4D (N ∘ σ) → G ↦ ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (b k₃) (plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ)
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod (N 3))))) =
        fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h (b k₃) (plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ)
            ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)))) :=
      funext fun U ↦ Finset.prod_comm
    have hR : ∏ k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
        w (b k₃) =
        (∏ k₃ : ZMod (n 3), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), w (b k₃)) ^ (n 2) := by
      simp only [Finset.prod_const, Finset.card_univ, ZMod.card, Finset.prod_pow]
    exact le_of_eq_of_le (congrArg (ymExpect4D G s β (N ∘ σ)) hL) (hb.trans (le_of_eq hR))
  unfold orbitPlaqVal
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  simp_rw [hpull]
  exact ymExpect4D_multi_odd_slice_chess_axis0 (N := N ∘ σ) (n := n 2) (n' := n₂') hN2_even
    hn2 h2 hs hs_conj hs_inv β (A := ZMod (n 3) → A)
    (fun b U t₂ ↦ ∏ k₃ : ZMod (n 3), ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 2),
      h (b k₃) (plaqVal s 1 2 lt12 U (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
        ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)))))
    (fun b t₂ ↦ continuous_finsetProd _ fun k₃ _ ↦ continuous_finsetProd _ fun t₁ _ ↦
      continuous_finsetProd _ fun t₀ _ ↦ (hh _).comp (continuous_plaqVal hs 1 2 lt12 _))
    (fun b U t₂ ↦ Finset.prod_nonneg fun k₃ _ ↦ Finset.prod_nonneg fun t₁ _ ↦
      Finset.prod_nonneg fun t₀ _ ↦ hh0 _ _)
    (fun b t ht U V hUV ↦ Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁ t₀
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0).val ≤ n 2 := by
          change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 2
          have hlt : t < (N ∘ σ) 0 := by omega
          rw [ZMod.val_natCast_of_lt hlt]; exact ht
        rw [plaqVal_supp_space s 1 2 lt12 (by decide) hv hUV])
    (fun b U t₂ ↦ Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_refl_space hs_conj hs_inv 1 2 lt12 (by decide)]
        have h0 : mkSite4D (N := N ∘ σ) t₂ t₁ t₀
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) 0 = t₂ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) 0 (-t₂) =
            mkSite4D (N := N ∘ σ) (-t₂) t₁ t₀ ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
    (fun b U j t₂ ↦ Finset.prod_congr rfl fun k₃ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₂ t₁ t₀
            ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3))) =
            mkSite4D (N := N ∘ σ) (t₂ + (j : ZMod ((N ∘ σ) 0))) t₁ t₀
              ((2 * k₃.val + 1 : ℕ) : ZMod ((N ∘ σ) 3)) := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
    (fun b ↦ ∏ k₃ : ZMod (n 3), ∏ _t₁ : ZMod ((N ∘ σ) 1), ∏ _t₀ : ZMod ((N ∘ σ) 2), w (b k₃))
    (fun b ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      hw _)
    hconst τ

/-- **`PAC3` (`orbit_step3`).** The axis `3`, through the exchange of the axes `0` and `3`: the
    odd slices. If the constant arrangement of each kind has the bound, every arrangement that
    depends on `k₃` only has it. -/
theorem orbit_step3 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₃' : ℕ} (h3 : n 3 = 2 * n₃')
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} [Finite A] (h : A → ℝ → ℝ) (hh : ∀ a, Continuous (h a))
    (hh0 : ∀ a r, 0 ≤ h a r) (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hall : ∀ a : A,
      ymExpect4D G s β N (fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1),
        ∏ t₀ : ZMod (N 0), h a (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
        ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), w a)
    (τ : ZMod (n 3) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1),
        ∏ t₀ : ZMod (N 0), h (τ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
      ∏ k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
        w (τ k₃) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let _ : ∀ ν, NeZero ((N ∘ σ) ν) := fun ν ↦ inferInstanceAs (NeZero (N (σ ν)))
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
  have hN3_even : (N ∘ σ) 0 = 2 * n 3 := by
    change N 3 = _; exact hN 3
  have hn3 : 0 < n 3 := half_side_pos hN 3
  have hconst : ∀ a : A,
      ymExpect4D G s β (N ∘ σ) (fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2),
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0),
          h a (plaqVal s 1 3 lt13 U (mkSite4D (N := N ∘ σ)
            ((2 * k₃.val + 1 : ℕ) : ZMod (N 3)) t₁ ((2 * k₂.val + 1 : ℕ) : ZMod (N 2)) t₀))) ≤
        (∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), w a) ^ (n 3) := by
    intro a
    have ha := hall a
    unfold orbitPlaqVal at ha
    rw [← ymExpect4D_perm_axes G hs_inv β N σ] at ha
    simp_rw [hpull] at ha
    have hR : ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
        w a = (∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), w a) ^ (n 3) := by
      simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
    exact ha.trans (le_of_eq hR)
  unfold orbitPlaqVal
  rw [← ymExpect4D_perm_axes G hs_inv β N σ]
  simp_rw [hpull]
  exact ymExpect4D_multi_odd_slice_chess_axis0 (N := N ∘ σ) (n := n 3) (n' := n₃') hN3_even
    hn3 h3 hs hs_conj hs_inv β (A := A)
    (fun a U t₃ ↦ ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod ((N ∘ σ) 1), ∏ t₀ : ZMod ((N ∘ σ) 3),
      h a (plaqVal s 1 3 lt13 U (mkSite4D (N := N ∘ σ) t₃ t₁
        ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀)))
    (fun a t₃ ↦ continuous_finsetProd _ fun k₂ _ ↦ continuous_finsetProd _ fun t₁ _ ↦
      continuous_finsetProd _ fun t₀ _ ↦ (hh _).comp (continuous_plaqVal hs 1 3 lt13 _))
    (fun a U t₃ ↦ Finset.prod_nonneg fun k₂ _ ↦ Finset.prod_nonneg fun t₁ _ ↦
      Finset.prod_nonneg fun t₀ _ ↦ hh0 _ _)
    (fun a t ht U V hUV ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        have hv : ((mkSite4D (N := N ∘ σ) (t : ZMod ((N ∘ σ) 0)) t₁
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0).val ≤ n 3 := by
          change ((t : ZMod ((N ∘ σ) 0))).val ≤ n 3
          have hlt : t < (N ∘ σ) 0 := by omega
          rw [ZMod.val_natCast_of_lt hlt]; exact ht
        rw [plaqVal_supp_space s 1 3 lt13 (by decide) hv hUV])
    (fun a U t₃ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_refl_space hs_conj hs_inv 1 3 lt13 (by decide)]
        have h0 : mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ 0 = t₃ := rfl
        have hu : Function.update (mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) 0 (-t₃) =
            mkSite4D (N := N ∘ σ) (-t₃) t₁ ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
          ext ν; fin_cases ν <;> simp [mkSite4D]
        rw [h0, hu])
    (fun a U j t₃ ↦ Finset.prod_congr rfl fun k₂ _ ↦ Finset.prod_congr rfl fun t₁ _ ↦
      Finset.prod_congr rfl fun t₀ _ ↦ by
        rw [plaqVal_shift0]
        have hu : shift0Site j (mkSite4D (N := N ∘ σ) t₃ t₁
            ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀) =
            mkSite4D (N := N ∘ σ) (t₃ + (j : ZMod ((N ∘ σ) 0))) t₁
              ((2 * k₂.val + 1 : ℕ) : ZMod ((N ∘ σ) 2)) t₀ := by
          ext ν; fin_cases ν <;> simp [shift0Site, mkSite4D]
        rw [hu])
    (fun a ↦ ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod ((N ∘ σ) 1), ∏ _t₀ : ZMod ((N ∘ σ) 3), w a)
    (fun a ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
      hw a)
    hconst τ

/-! ## Section 3. The four axes together, and the joint bound for a set of plaquettes -/

/-- **`PAC4` (`ymExpect4D_orbit_arrangement_le`).** THE CHESSBOARD ON THE FOUR AXES FOR AN
    ARRANGEMENT OF PLAQUETTE FUNCTIONS. On a box with `N μ = 2 n μ` whose half sides `n 2`,
    `n 3` are even: a finite family of continuous functions `h a ≥ 0` and weights `w a > 0`. If
    for each kind `a` the expectation of the product of `h a` over the whole orbit is at most
    the product of `w a` over the orbit, then for EVERY arrangement `τ` of kinds on the orbit the
    expectation of the product of the `h (τ ·)` is at most the product of the `w (τ ·)`. -/
theorem ymExpect4D_orbit_arrangement_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} [Finite A] (h : A → ℝ → ℝ) (hh : ∀ a, Continuous (h a))
    (hh0 : ∀ a r, 0 ≤ h a r) (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hall : ∀ a : A,
      ymExpect4D G s β N (fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2), ∏ t₁ : ZMod (N 1),
        ∏ t₀ : ZMod (N 0), h a (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
        ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), w a)
    (τ : ZMod (N 0) → ZMod (N 1) → ZMod (n 2) → ZMod (n 3) → A) :
    ymExpect4D G s β N (fun U ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2),
        ∏ k₃ : ZMod (n 3), h (τ t₀ t₁ k₂ k₃) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
      ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        w (τ t₀ t₁ k₂ k₃) :=
  orbit_step0 n hN hs hs_conj hs_inv β h hh hh0 w hw
    (orbit_step1 n hN hs hs_conj hs_inv β h hh hh0 w hw
      (orbit_step2 n hN h2 hs hs_conj hs_inv β h hh hh0 w hw
        (orbit_step3 n hN h3 hs hs_conj hs_inv β h hh hh0 w hw hall))) τ

/-- The family of two kinds of plaquette functions: `h`, and the function `1`. -/
def boolFun (h : ℝ → ℝ) : Bool → ℝ → ℝ
  | true => h
  | false => fun _ ↦ 1

/-- **`PAC5` (`ymExpect4D_orbit_set_joint_le`).** THE JOINT BOUND FOR A SET OF PLAQUETTES OF ONE
    ORBIT. For a continuous `h ≥ 0` whose product over the whole orbit has the expectation at
    most the product of `W > 0` over the orbit: for EVERY set `S` of plaquettes of the orbit the
    expectation of the product of `h` over `S` is at most `W ^ S.card`. -/
theorem ymExpect4D_orbit_set_joint_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 * n μ) [NeZero (n 2)] [NeZero (n 3)] {n₂' n₃' : ℕ}
    (h2 : n 2 = 2 * n₂') (h3 : n 3 = 2 * n₃') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ r, 0 ≤ h r) {W : ℝ} (hW : 0 < W)
    (hall : ymExpect4D G s β N (fun U ↦ ∏ k₃ : ZMod (n 3), ∏ k₂ : ZMod (n 2),
        ∏ t₁ : ZMod (N 1), ∏ t₀ : ZMod (N 0), h (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) ≤
      ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), W)
    (S : Finset (ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3))) :
    ymExpect4D G s β N
        (fun U ↦ ∏ i ∈ S, h (orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2)) ≤
      W ^ S.card := by
  classical
  have key : ∀ (f : ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3) → Bool → ℝ),
      (∀ i, f i false = 1) →
      ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        f (t₀, t₁, k₂, k₃) (decide ((t₀, t₁, k₂, k₃) ∈ S)) = ∏ i ∈ S, f i true := by
    intro f hf
    have h4 : ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        f (t₀, t₁, k₂, k₃) (decide ((t₀, t₁, k₂, k₃) ∈ S)) =
        ∏ i : ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3), f i (decide (i ∈ S)) := by
      simp only [Fintype.prod_prod_type]
    rw [h4]
    have h1 : ∏ i ∈ S, f i (decide (i ∈ S)) =
        ∏ i : ZMod (N 0) × ZMod (N 1) × ZMod (n 2) × ZMod (n 3), f i (decide (i ∈ S)) :=
      Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by
        rw [decide_eq_false hi]
        exact hf i
    rw [← h1]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [decide_eq_true hi]
  have hmain := ymExpect4D_orbit_arrangement_le n hN h2 h3 hs hs_conj hs_inv β (boolFun h)
    (fun a ↦ by
      cases a
      · exact continuous_const
      · exact hh)
    (fun a r ↦ by
      cases a
      · exact zero_le_one
      · exact hh0 r)
    (boolWeight W)
    (fun a ↦ by
      cases a
      · exact zero_lt_one
      · exact hW)
    (fun a ↦ by
      cases a
      · change ymExpect4D G s β N (fun _ ↦ ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2),
            ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0), (1 : ℝ)) ≤
          ∏ _k₃ : ZMod (n 3), ∏ _k₂ : ZMod (n 2), ∏ _t₁ : ZMod (N 1), ∏ _t₀ : ZMod (N 0),
            (1 : ℝ)
        simp only [Finset.prod_const_one]
        exact le_of_eq (ymExpect4D_const G hs β N 1)
      · exact hall)
    (fun t₀ t₁ k₂ k₃ ↦ decide ((t₀, t₁, k₂, k₃) ∈ S))
  have hfun : (fun U : Link4D N → G ↦ ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1),
      ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
        boolFun h (decide ((t₀, t₁, k₂, k₃) ∈ S)) (orbitPlaqVal s n U t₀ t₁ k₂ k₃)) =
      fun U ↦ ∏ i ∈ S, h (orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2) :=
    funext fun U ↦ key
      (fun i b ↦ boolFun h b (orbitPlaqVal s n U i.1 i.2.1 i.2.2.1 i.2.2.2)) fun _ ↦ rfl
  have hwt : ∏ t₀ : ZMod (N 0), ∏ t₁ : ZMod (N 1), ∏ k₂ : ZMod (n 2), ∏ k₃ : ZMod (n 3),
      boolWeight W (decide ((t₀, t₁, k₂, k₃) ∈ S)) = W ^ S.card :=
    (key (fun _ b ↦ boolWeight W b) fun _ ↦ rfl).trans (Finset.prod_const W)
  exact le_of_eq_of_le (congrArg (ymExpect4D G s β N) hfun.symm)
    (hmain.trans (le_of_eq hwt))

end Main

end

end Aperanton.PlaquetteArrangementChessboardJointBound4D
