/-
  Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
  The conditional mean over a ball of fine links, on a cube that is the finest box of a ladder
  of block steps, is tied to the ladder's pyramid: its weighted exponential moment under
  Wilson's measure is at most the ladder's weighted exponential moment of the conditional mean
  over the pyramid, when the fine radius is at least `2^(r + 1) (R' + 1) - 1`.
-/
import Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
import Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D

/-!
# The ball's conditional mean onto the ladder's pyramid, by a transport of boxes

The ladder of `r + 1` block steps over the coarsest box `cube4 M` has the finest box
`scaleBox4D (r + 1) (cube4 M)`, equal to a cube `cube4 M'` by a proof and not by unfolding;
`ballCondExpect` lives on cubes. This module carries configurations across an equality of
boxes and puts `ballCondExpect` itself into the step of
`ExteriorMeanJensenOntoLadderPyramid4D`.

WHAT THE MODULE PROVES.

* `BCT0` (`torusCoordDist_le_two_mul_half_add_one`,
  `siteInfDist_le_two_mul_halfSite4D_add_one`,
  `siteInfDist_add_one_le_two_pow_mul_coarseProjSite`). THE REVERSE OF THE HALVING BOUND. On
  the circle of `2 M` points the distance of two points is at most twice the distance of their
  halves plus one; so for two sites of the box `scaleBox4D r Nc`,

      dist (x, y) + 1 ≤ 2^r (dist (coarseProjSite r x, coarseProjSite r y) + 1).

* `BCT1` (`castSite`, `castLink`, `castCfg` and their rules; `ymExpect4D_castCfg`). The
  transport of sites, links and configurations along an equality `N₁ = N₂` of boxes; it is
  continuous, it keeps the distance of sites, and Wilson's expectation on `N₁` of a function of
  the transported configuration is Wilson's expectation on `N₂`.
* `BCT2` (`ymExpect4D_weight_mul_exp_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect`). THE
  TIE OF THE BALL. Let `h : scaleBox4D (r + 1) (cube4 M) = cube4 M'`, `z_f` a site of the finest
  box, and `2^(r + 1) (R' + 1) ≤ ρ + 1`. For continuous `ψ'`, `χ'` on the cube with `χ' ≥ 0`
  reading only the links outside the ball of radius `ρ` around the transported `z_f`, and all
  real `a`, `c`:

      E_Wilson[χ' exp (a (ballCondExpect ρ ψ' - c))] ≤
        E_ladder[χ'(top) exp (a (pyrCondExpect ψ' - c))],

  the pyramid being the one of coarse radius `R'` around `coarseProjSite (r + 1) z_f`.
* `BCT3` (`ymExpect4D_weight_mul_exp_abs_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect`).
  The same with `exp (a |ballCondExpect ρ ψ' - c|)` on the left and the sum of the ladder's
  expectations at `a` and at `-a` on the right.
* `BCT4`
  (`ymExpect4D_weight_mul_exp_abs_ballCondExpect_origin_le_iterTowerExpect4D_pyrCondExpect`).
  `BCT3` at the origin: the ball around the origin of the cube and the pyramid around the
  origin of the coarsest box (`castSite_zero`, `halfSite4D_zero`, `coarseProjSite_zero`).
* `BCT5` (`ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid`). THE ANNULUS MEAN FROM THE
  PYRAMID. Let `2^(r + 1) (R' + 1) ≤ R + 1`, `R ≥ 1`, `a ≥ 0`, `χ` a continuous weight with
  values in `[0, 1]` that reads only the links outside the ball of radius `R`, and `B` a bound
  of the centred conditional mean over that ball. If the ladder's `χ`-weighted exponential
  moments of `a (pyrCondExpect ψ₀ - fieldMean)` and of `-a (pyrCondExpect ψ₀ - fieldMean)` are
  both at most `M₁`, then, with the closed event
  `E' = softGoodExteriorEvent … R 0 χ (1 / (a B + 1))`:

      E_Wilson[1_{E'} exp (a |annulusCondCentred R|)] ≤ e (2 M₁ + 1),
      E_Wilson[1_{E'ᶜ}] ≤ R (a B + 1) E_Wilson[1 - χ].

THE DOMAIN OF THE THEOREMS. `BCT0`: every circle of `2 M` points with `M ≥ 1`, every box with
nonzero sides, every number of halvings. `BCT1`: every pair of equal boxes; the finest box of
`r` block steps over `cube4 M` is `cube4 (2^r M)` (`scaleBox4D_cube4_eq`). `BCT2` to `BCT5`:
every compact group with its Haar measure, every continuous `s`, every sequence `aSeq` and
coupling `β₀`, every coarsest box `cube4 M`, every `r`, `R'`, `ρ` with
`2^(r + 1) (R' + 1) ≤ ρ + 1`, every site `z_f` of the finest box (`BCT2`, `BCT3`; the origin in
`BCT4`, `BCT5`), and every `M'` with `scaleBox4D (r + 1) (cube4 M) = cube4 M'`
(`M' = 2^(r + 1) M` is one).
-/

set_option autoImplicit false

namespace Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D

noncomputable section

/-! ## Section 0 (`BCT0`). The reverse of the halving bound -/

/-- The value of the cast of a natural number into `ZMod n` is at most the number. -/
theorem zmod_val_natCast_le_self {n : ℕ} [NeZero n] (m : ℕ) : ((m : ZMod n).val) ≤ m := by
  rw [ZMod.val_natCast]
  exact Nat.mod_le m n

/-- **`BCT0` (`torusCoordDist_le_two_mul_half_add_one`).** On the circle of `2 M` points, the
    distance of two points is at most twice the distance of their halves plus one. -/
theorem torusCoordDist_le_two_mul_half_add_one {M : ℕ} [NeZero M] (u v : ZMod (2 * M)) :
    torusCoordDist (2 * M) u v ≤
      2 * torusCoordDist M (((u.val / 2 : ℕ) : ZMod M)) (((v.val / 2 : ℕ) : ZMod M)) + 1 := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : NeZero (2 * M) := ⟨by omega⟩
  have key : ∀ u v : ZMod (2 * M),
      min (u - v).val (v - u).val ≤
        2 * ((((u.val / 2 : ℕ) : ZMod M)) - (((v.val / 2 : ℕ) : ZMod M))).val + 1 := by
    intro u v
    obtain ⟨A, hA⟩ : ∃ A : ℕ, A = u.val / 2 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ, B = v.val / 2 := ⟨_, rfl⟩
    obtain ⟨εu, hεu⟩ : ∃ εu : ℕ, εu = u.val % 2 := ⟨_, rfl⟩
    obtain ⟨εv, hεv⟩ : ∃ εv : ℕ, εv = v.val % 2 := ⟨_, rfl⟩
    rw [← hA, ← hB]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (((A : ℕ) : ZMod M) - ((B : ℕ) : ZMod M)).val := ⟨_, rfl⟩
    rw [← hk]
    have huval : u.val = 2 * A + εu := by
      rw [hA, hεu]
      exact (Nat.div_add_mod _ 2).symm
    have hvval : v.val = 2 * B + εv := by
      rw [hB, hεv]
      exact (Nat.div_add_mod _ 2).symm
    have hu : u = ((2 * A + εu : ℕ) : ZMod (2 * M)) := by
      rw [← huval, ZMod.natCast_zmod_val]
    have hv : v = ((2 * B + εv : ℕ) : ZMod (2 * M)) := by
      rw [← hvval, ZMod.natCast_zmod_val]
    have hAB : ((A : ℕ) : ZMod M) = ((B + k : ℕ) : ZMod M) := by
      rw [Nat.cast_add, hk, ZMod.natCast_zmod_val]
      ring
    have hmod : A ≡ B + k [MOD M] := (ZMod.natCast_eq_natCast_iff A (B + k) M).mp hAB
    have hmod2 : 2 * A ≡ 2 * (B + k) [MOD 2 * M] := Nat.ModEq.mul_left' 2 hmod
    have h2 : ((2 * A : ℕ) : ZMod (2 * M)) = ((2 * (B + k) : ℕ) : ZMod (2 * M)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod2
    have h2' : (2 : ZMod (2 * M)) * (A : ZMod (2 * M)) =
        2 * ((B : ZMod (2 * M)) + (k : ZMod (2 * M))) := by
      have h := h2
      push_cast at h
      exact h
    have hdiff : u - v =
        ((2 * k + εu : ℕ) : ZMod (2 * M)) - ((εv : ℕ) : ZMod (2 * M)) := by
      rw [hu, hv]
      push_cast
      linear_combination h2'
    have hεu1 : εu = 0 ∨ εu = 1 := by omega
    have hεv1 : εv = 0 ∨ εv = 1 := by omega
    rcases hεu1 with h0 | h1 <;> rcases hεv1 with g0 | g1
    · have hsub : u - v = ((2 * k : ℕ) : ZMod (2 * M)) := by
        rw [hdiff, h0, g0, Nat.add_zero, Nat.cast_zero, sub_zero]
      calc min (u - v).val (v - u).val ≤ (u - v).val := min_le_left _ _
        _ ≤ 2 * k := by
            rw [hsub]
            exact zmod_val_natCast_le_self (2 * k)
        _ ≤ 2 * k + 1 := Nat.le_succ _
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hvu : v - u = ((1 : ℕ) : ZMod (2 * M)) := by
          have e : v - u = -(u - v) := by ring
          rw [e, hdiff, h0, g1, hk0]
          simp
        calc min (u - v).val (v - u).val ≤ (v - u).val := min_le_right _ _
          _ ≤ 1 := by
              rw [hvu]
              exact zmod_val_natCast_le_self 1
          _ ≤ 2 * k + 1 := by omega
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        have hsub : u - v = ((2 * j + 1 : ℕ) : ZMod (2 * M)) := by
          rw [hdiff, h0, g1, hj]
          push_cast
          ring
        calc min (u - v).val (v - u).val ≤ (u - v).val := min_le_left _ _
          _ ≤ 2 * j + 1 := by
              rw [hsub]
              exact zmod_val_natCast_le_self (2 * j + 1)
          _ ≤ 2 * k + 1 := by omega
    · have hsub : u - v = ((2 * k + 1 : ℕ) : ZMod (2 * M)) := by
        rw [hdiff, h1, g0, Nat.cast_zero, sub_zero]
      calc min (u - v).val (v - u).val ≤ (u - v).val := min_le_left _ _
        _ ≤ 2 * k + 1 := by
            rw [hsub]
            exact zmod_val_natCast_le_self (2 * k + 1)
    · have hsub : u - v = ((2 * k : ℕ) : ZMod (2 * M)) := by
        rw [hdiff, h1, g1, Nat.cast_add (2 * k) 1, add_sub_cancel_right]
      calc min (u - v).val (v - u).val ≤ (u - v).val := min_le_left _ _
        _ ≤ 2 * k := by
            rw [hsub]
            exact zmod_val_natCast_le_self (2 * k)
        _ ≤ 2 * k + 1 := Nat.le_succ _
  have h1 := key u v
  have h2 := key v u
  rw [min_comm] at h2
  unfold torusCoordDist
  rcases le_total ((((u.val / 2 : ℕ) : ZMod M)) - (((v.val / 2 : ℕ) : ZMod M))).val
      ((((v.val / 2 : ℕ) : ZMod M)) - (((u.val / 2 : ℕ) : ZMod M))).val with hle | hle
  · rw [min_eq_left hle]
    exact h1
  · rw [min_eq_right hle]
    exact h2

/-- **`BCT0` (`siteInfDist_le_two_mul_halfSite4D_add_one`).** The distance of two sites of a
    doubled box is at most twice the distance of their halves plus one. -/
theorem siteInfDist_le_two_mul_halfSite4D_add_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (x y : Site4D (fun μ ↦ 2 * Nc μ)) :
    siteInfDist x y ≤ 2 * siteInfDist (halfSite4D x) (halfSite4D y) + 1 := by
  unfold siteInfDist
  refine Finset.sup_le fun μ _ ↦ ?_
  have h := torusCoordDist_le_two_mul_half_add_one (x μ) (y μ)
  have hsup : torusCoordDist (Nc μ) ((((x μ).val / 2 : ℕ) : ZMod (Nc μ)))
        ((((y μ).val / 2 : ℕ) : ZMod (Nc μ))) ≤
      Finset.univ.sup
        (fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (halfSite4D x ν) (halfSite4D y ν)) :=
    Finset.le_sup
      (f := fun ν : Fin 4 ↦ torusCoordDist (Nc ν) (halfSite4D x ν) (halfSite4D y ν))
      (Finset.mem_univ μ)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsup) 1)

/-- **`BCT0` (`siteInfDist_add_one_le_two_pow_mul_coarseProjSite`).** THE REVERSE OF THE HALVING
    BOUND OVER `r` HALVINGS: the distance of two sites of `scaleBox4D r Nc` plus one is at most
    `2^r` times the distance of their coarse projections plus one. -/
theorem siteInfDist_add_one_le_two_pow_mul_coarseProjSite :
    ∀ (r : ℕ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (x y : Site4D (scaleBox4D r Nc)),
      siteInfDist x y + 1 ≤
        2 ^ r * (siteInfDist (coarseProjSite r x) (coarseProjSite r y) + 1)
  | 0, _, _, x, y => by
      change siteInfDist x y + 1 ≤ 2 ^ 0 * (siteInfDist x y + 1)
      exact le_of_eq (by rw [pow_zero, one_mul])
  | r + 1, Nc, _, x, y => by
      have ih := siteInfDist_add_one_le_two_pow_mul_coarseProjSite r
        (halfSite4D x) (halfSite4D y)
      have h1 := siteInfDist_le_two_mul_halfSite4D_add_one x y
      have h1' : siteInfDist x y + 1 ≤
          2 * (siteInfDist (halfSite4D x) (halfSite4D y) + 1) :=
        (Nat.add_le_add_right h1 1).trans (le_of_eq (by ring))
      change siteInfDist x y + 1 ≤
        2 ^ (r + 1) * (siteInfDist (coarseProjSite r (halfSite4D x))
          (coarseProjSite r (halfSite4D y)) + 1)
      exact h1'.trans ((Nat.mul_le_mul_left 2 ih).trans (le_of_eq (by rw [pow_succ]; ring)))

/-- The half of the origin is the origin. -/
theorem halfSite4D_zero {Nc : Fin 4 → ℕ} :
    halfSite4D (0 : Site4D (fun μ ↦ 2 * Nc μ)) = 0 := by
  funext μ
  change ((((0 : ZMod (2 * Nc μ)).val / 2 : ℕ) : ZMod (Nc μ))) = 0
  rw [ZMod.val_zero, Nat.zero_div, Nat.cast_zero]

/-- The coarse projection of the origin is the origin. -/
theorem coarseProjSite_zero :
    ∀ (r : ℕ) {Nc : Fin 4 → ℕ}, coarseProjSite r (0 : Site4D (scaleBox4D r Nc)) = 0
  | 0, _ => rfl
  | r + 1, Nc => by
      change coarseProjSite r
        (halfSite4D (0 : Site4D (fun μ ↦ 2 * scaleBox4D r Nc μ))) = 0
      rw [halfSite4D_zero]
      exact coarseProjSite_zero r

/-! ## Section 1 (`BCT1`). The transport along an equality of boxes -/

/-- The finest box of a ladder of `r` block steps over the cube of side `M` is the cube of side
    `2^r M`. -/
theorem scaleBox4D_cube4_eq (r M : ℕ) : scaleBox4D r (cube4 M) = cube4 (2 ^ r * M) := by
  funext μ
  exact scaleBox4D_apply r (cube4 M) μ

/-- The transport of a site along an equality of boxes. -/
def castSite {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) (x : Site4D N₁) : Site4D N₂ := h ▸ x

/-- The transport of a link along an equality of boxes. -/
def castLink {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) (e : Link4D N₁) : Link4D N₂ := h ▸ e

/-- The transport of a configuration along an equality of boxes. -/
def castCfg {G : Type*} {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) (U : Link4D N₁ → G) :
    Link4D N₂ → G := h ▸ U

/-- The transport of the origin is the origin. -/
theorem castSite_zero {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) :
    castSite h (0 : Site4D N₁) = 0 := by
  subst h
  rfl

/-- The base site of a transported link is the transported base site. -/
theorem castLink_fst {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) (e : Link4D N₁) :
    (castLink h e).1 = castSite h e.1 := by
  subst h
  rfl

/-- A transported configuration at a transported link is the configuration at the link. -/
theorem castCfg_castLink {G : Type*} {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂)
    (U : Link4D N₁ → G) (e : Link4D N₁) : castCfg h U (castLink h e) = U e := by
  subst h
  rfl

/-- Transporting forth and back is the identity. -/
theorem castCfg_symm_castCfg {G : Type*} {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂)
    (U : Link4D N₁ → G) : castCfg h.symm (castCfg h U) = U := by
  subst h
  rfl

/-- The transport keeps the distance of two sites. -/
theorem siteInfDist_castSite {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂) (x y : Site4D N₁) :
    siteInfDist (castSite h x) (castSite h y) = siteInfDist x y := by
  subst h
  rfl

/-- The transport of configurations is continuous. -/
theorem continuous_castCfg {G : Type*} [TopologicalSpace G] {N₁ N₂ : Fin 4 → ℕ}
    (h : N₁ = N₂) : Continuous (castCfg (G := G) h) := by
  subst h
  exact continuous_id

/-- Two configurations that agree off the links carried into a set have transports that agree
    off the set. -/
theorem castCfg_agree_of_agree {G : Type*} {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂)
    {P : Link4D N₂ → Prop} {U₁ U₂ : Link4D N₁ → G}
    (hag : ∀ e : Link4D N₁, ¬ P (castLink h e) → U₁ e = U₂ e) :
    ∀ e' : Link4D N₂, ¬ P e' → castCfg h U₁ e' = castCfg h U₂ e' := by
  subst h
  exact hag

/-- Two configurations that agree off a set have back-transports that agree off the links
    carried into the set. -/
theorem castCfg_symm_agree_of_agree {G : Type*} {N₁ N₂ : Fin 4 → ℕ} (h : N₁ = N₂)
    {P : Link4D N₂ → Prop} {U₁' U₂' : Link4D N₂ → G}
    (hag : ∀ e' : Link4D N₂, ¬ P e' → U₁' e' = U₂' e') :
    ∀ e : Link4D N₁, ¬ P (castLink h e) → castCfg h.symm U₁' e = castCfg h.symm U₂' e := by
  subst h
  exact hag

/-- **`BCT1` (`ymExpect4D_castCfg`).** Wilson's expectation on `N₁` of a function of the
    transported configuration is Wilson's expectation on `N₂`. -/
theorem ymExpect4D_castCfg
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)]
    (h : N₁ = N₂) (F : (Link4D N₂ → G) → ℝ) :
    ymExpect4D G s β N₁ (fun U ↦ F (castCfg h U)) = ymExpect4D G s β N₂ F := by
  subst h
  rfl

/-! ## Section 2 (`BCT2`). The tie of the ball -/

/-- **`BCT2`
    (`ymExpect4D_weight_mul_exp_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect`).** THE TIE
    OF THE BALL: UNDER WILSON'S MEASURE ON A CUBE THAT IS THE FINEST BOX OF A LADDER, THE
    WEIGHTED EXPONENTIAL MOMENT OF THE CONDITIONAL MEAN OVER A BALL OF FINE RADIUS `ρ` IS AT
    MOST THE LADDER'S WEIGHTED EXPONENTIAL MOMENT OF THE CONDITIONAL MEAN OVER THE PYRAMID OF
    COARSE RADIUS `R'`, WHEN `2^(r + 1) (R' + 1) ≤ ρ + 1`. -/
theorem ymExpect4D_weight_mul_exp_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' ρ : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M)))
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ ρ + 1)
    {ψ' χ' : (Link4D (cube4 M') → G) → ℝ}
    (hψ' : Continuous ψ') (hχ' : Continuous χ') (hχ'0 : ∀ U, 0 ≤ χ' U)
    (hχ'_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ (castSite h z_f) e → U₁ e = U₂ e) →
      χ' U₁ = χ' U₂)
    (a c : ℝ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ' U * Real.exp (a *
          (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R'
            (coarseProjSite (r + 1) z_f) (fun U ↦ ψ' (castCfg h U))
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) := by
  have hcast : Continuous (castCfg (G := G) h) := continuous_castCfg h
  have hψc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ψ' (castCfg h U)) := hψ'.comp hcast
  have hbc' : Continuous (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ') :=
    (continuous_ballCondExpect G hs β₀ M' ρ (castSite h z_f) hψ').2
  have hbc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := hbc'.comp hcast
  have hχc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      χ' (castCfg h U)) := hχ'.comp hcast
  -- the pyramid's finest links lie in the ball
  have hgeo : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M)),
      torusInfDist M (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e.1) ≤ R' →
      ballLinkPred M' ρ (castSite h z_f) (castLink h e) := by
    intro e he
    change torusInfDist M' (castSite h z_f) (castLink h e).1 ≤ ρ
    rw [castLink_fst]
    have h1 : torusInfDist M' (castSite h z_f) (castSite h e.1) = siteInfDist z_f e.1 :=
      siteInfDist_castSite h z_f e.1
    rw [h1]
    have h2 := siteInfDist_add_one_le_two_pow_mul_coarseProjSite (r + 1) z_f e.1
    have h3 : siteInfDist (coarseProjSite (r + 1) z_f) (coarseProjSite (r + 1) e.1) ≤ R' := he
    have h4 := Nat.mul_le_mul_left (2 ^ (r + 1)) (Nat.add_le_add_right h3 1)
    exact Nat.le_of_add_le_add_right (h2.trans (h4.trans hρ))
  -- the law of the ball's conditional mean, transported
  have hlaw : ∀ G_ext : (Link4D (scaleBox4D (r + 1) (cube4 M)) → G) → ℝ, Continuous G_ext →
      (∀ U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
        (∀ e, ¬ ballLinkPred M' ρ (castSite h z_f) (castLink h e) → U₁ e = U₂ e) →
        G_ext U₁ = G_ext U₂) →
      ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U * ψ' (castCfg h U)) =
        ymExpect4D G s β₀ (scaleBox4D (r + 1) (cube4 M))
          (fun U ↦ G_ext U *
            ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) := by
    intro G_ext hGc hGext
    have hGx'c : Continuous (fun U' : Link4D (cube4 M') → G ↦
        G_ext (castCfg h.symm U')) := hGc.comp (continuous_castCfg h.symm)
    have hGx'_ext : ∀ U₁' U₂' : Link4D (cube4 M') → G,
        (∀ e' : Link4D (cube4 M'), ¬ ballLinkPred M' ρ (castSite h z_f) e' →
          U₁' e' = U₂' e') →
        G_ext (castCfg h.symm U₁') = G_ext (castCfg h.symm U₂') := fun U₁' U₂' hag ↦
      hGext _ _ (castCfg_symm_agree_of_agree h hag)
    have hlib := ymExpect4D_mul_ballCondExpect_eq G hs β₀ (r := ρ) (castSite h z_f)
      hGx'c hψ' hGx'_ext
    have t1 := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ G_ext (castCfg h.symm U') * ψ' U')
    have t2 := ymExpect4D_castCfg G s β₀ h
      (fun U' ↦ G_ext (castCfg h.symm U') *
        ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U')
    have e1 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
          G_ext U * ψ' (castCfg h U)) =
        fun U ↦ G_ext (castCfg h.symm (castCfg h U)) * ψ' (castCfg h U) := by
      funext U
      rw [castCfg_symm_castCfg]
    have e2 : (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
          G_ext U * ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U)) =
        fun U ↦ G_ext (castCfg h.symm (castCfg h U)) *
          ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' (castCfg h U) := by
      funext U
      rw [castCfg_symm_castCfg]
    rw [e1, e2]
    exact t1.trans (hlib.trans t2.symm)
  have hstep := ymExpect4D_weight_mul_exp_exteriorMean_le_iterTowerExpect4D_pyrCondExpect G hs
    aSeq β₀ (R' := R') (coarseProjSite (r + 1) z_f)
    (fun e ↦ ballLinkPred M' ρ (castSite h z_f) (castLink h e)) hgeo hψc hbc hχc
    (fun U ↦ hχ'0 (castCfg h U))
    (fun U₁ U₂ hag ↦ ballCondExpect_congr_exterior G s β₀ (castSite h z_f) ψ'
      (castCfg_agree_of_agree h hag))
    (fun U₁ U₂ hag ↦ hχ'_ext _ _ (castCfg_agree_of_agree h hag))
    hlaw a c
  have hleft := ymExpect4D_castCfg G s β₀ h
    (fun U' ↦ χ' U' * Real.exp (a *
      (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U' - c)))
  exact (le_of_eq hleft.symm).trans hstep

/-! ## Section 3 (`BCT3`). The form with the absolute value -/

/-- **`BCT3`
    (`ymExpect4D_weight_mul_exp_abs_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect`).** The
    weighted exponential moment of `a |ballCondExpect ρ ψ' - c|` under Wilson's measure is at
    most the sum of the ladder's weighted exponential moments of `a (pyrCondExpect ψ' - c)` and
    of `-a (pyrCondExpect ψ' - c)`. -/
theorem ymExpect4D_weight_mul_exp_abs_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' ρ : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M)))
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ ρ + 1)
    {ψ' χ' : (Link4D (cube4 M') → G) → ℝ}
    (hψ' : Continuous ψ') (hχ' : Continuous χ') (hχ'0 : ∀ U, 0 ≤ χ' U)
    (hχ'_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ (castSite h z_f) e → U₁ e = U₂ e) →
      χ' U₁ = χ' U₂)
    (a c : ℝ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ' U * Real.exp (a *
          |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R'
            (coarseProjSite (r + 1) z_f) (fun U ↦ ψ' (castCfg h U))
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) +
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M (r + 1) R'
            (coarseProjSite (r + 1) z_f) (fun U ↦ ψ' (castCfg h U))
            (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) := by
  have hbc : Continuous (fun U : Link4D (cube4 M') → G ↦
      ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c) :=
    (continuous_ballCondExpect G hs β₀ M' ρ (castSite h z_f) hψ').2.sub continuous_const
  have hLc : Continuous (fun U : Link4D (cube4 M') → G ↦
      χ' U * Real.exp (a * |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c|)) :=
    hχ'.mul (Real.continuous_exp.comp (continuous_const.mul hbc.abs))
  have hPc : Continuous (fun U : Link4D (cube4 M') → G ↦
      χ' U * Real.exp (a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) :=
    hχ'.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hNc : Continuous (fun U : Link4D (cube4 M') → G ↦
      χ' U * Real.exp (-a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) :=
    hχ'.mul (Real.continuous_exp.comp (continuous_const.mul hbc))
  have hSc : Continuous (fun U : Link4D (cube4 M') → G ↦
      χ' U * Real.exp (a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c)) +
        χ' U * Real.exp (-a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) :=
    hPc.add hNc
  have hpt : ∀ U : Link4D (cube4 M') → G,
      χ' U * Real.exp (a * |ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c|) ≤
        χ' U * Real.exp (a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c)) +
          χ' U *
            Real.exp (-a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c)) := by
    intro U
    rcases le_total 0 (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c) with hsgn | hsgn
    · rw [abs_of_nonneg hsgn]
      have h0 := mul_nonneg (hχ'0 U)
        (Real.exp_pos (-a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))).le
      linarith
    · rw [abs_of_nonpos hsgn]
      have e : a * -(ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c) =
          -a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c) := by ring
      rw [e]
      have h0 := mul_nonneg (hχ'0 U)
        (Real.exp_pos (a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))).le
      linarith
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β₀ (cube4 M') hLc hSc hpt
  have hadd : ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ' U *
            Real.exp (a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c)) +
          χ' U *
            Real.exp (-a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) =
      ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ χ' U *
            Real.exp (a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) +
        ymExpect4D G s β₀ (cube4 M')
          (fun U ↦ χ' U *
            Real.exp (-a * (ballCondExpect G s β₀ M' ρ (castSite h z_f) ψ' U - c))) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β₀ (cube4 M') hPc hNc
  rw [hadd] at hmono
  have hP := ymExpect4D_weight_mul_exp_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect G hs
    aSeq β₀ h z_f hρ hψ' hχ' hχ'0 hχ'_ext a c
  have hN := ymExpect4D_weight_mul_exp_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect G hs
    aSeq β₀ h z_f hρ hψ' hχ' hχ'0 hχ'_ext (-a) c
  exact hmono.trans (add_le_add hP hN)

/-! ## Section 4 (`BCT4`). The form at the origin -/

/-- **`BCT4`
    (`ymExpect4D_weight_mul_exp_abs_ballCondExpect_origin_le_iterTowerExpect4D_pyrCondExpect`).**
    `BCT3` for the ball around the origin of the cube and the pyramid around the origin of the
    coarsest box. -/
theorem ymExpect4D_weight_mul_exp_abs_ballCondExpect_origin_le_iterTowerExpect4D_pyrCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' ρ : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ ρ + 1)
    {ψ' χ' : (Link4D (cube4 M') → G) → ℝ}
    (hψ' : Continuous ψ') (hχ' : Continuous χ') (hχ'0 : ∀ U, 0 ≤ χ' U)
    (hχ'_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ 0 e → U₁ e = U₂ e) → χ' U₁ = χ' U₂)
    (a c : ℝ) :
    ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ' U * Real.exp (a * |ballCondExpect G s β₀ M' ρ 0 ψ' U - c|)) ≤
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ' (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) +
      iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ' (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ' (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 - c))) := by
  have hz : castSite h (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) = 0 := castSite_zero h
  have hχz : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' ρ
        (castSite h (0 : Site4D (scaleBox4D (r + 1) (cube4 M)))) e → U₁ e = U₂ e) →
      χ' U₁ = χ' U₂ := by
    rw [hz]
    exact hχ'_ext
  have h3 := ymExpect4D_weight_mul_exp_abs_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect G
    hs aSeq β₀ h (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) hρ hψ' hχ' hχ'0 hχz a c
  rw [hz, coarseProjSite_zero] at h3
  exact h3

/-! ## Section 5 (`BCT5`). The annulus mean from the pyramid -/

/-- **`BCT5` (`ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid`).** THE ANNULUS MEAN
    FROM THE PYRAMID: IF THE LADDER'S `χ`-WEIGHTED EXPONENTIAL MOMENTS OF `a` TIMES AND OF `-a`
    TIMES THE CENTRED CONDITIONAL MEAN OVER THE PYRAMID ARE AT MOST `M₁`, THEN THE EXPONENTIAL
    MOMENT OF `a` TIMES THE ANNULUS MEAN ON THE SOFT EVENT IS AT MOST `e (2 M₁ + 1)` AND THE
    COMPLEMENT OF THE EVENT WEIGHS AT MOST `R (a B + 1)` TIMES THE WEIGHT OF `1 - χ`. -/
theorem ymExpect4D_annulusCondCentred_mgf_and_compl_of_pyramid
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ) {M r R' M' R : ℕ}
    [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ} (hψ : Continuous (ψ 0))
    {a B M₁ : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ) (hχ0 : ∀ U, 0 ≤ χ U)
    (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hpyr_pos : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ M₁)
    (hpyr_neg : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' 0
            (fun U ↦ ψ 0 (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ M₁) :
    MeasurableSet (softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * M₁ + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  have h4 :=
    ymExpect4D_weight_mul_exp_abs_ballCondExpect_origin_le_iterTowerExpect4D_pyrCondExpect G hs
      aSeq β₀ h hρ hψ hχ hχ0 hχ_ext a (fieldMean s β₀ (cube4 M') ψ)
  have hsingle : ymExpect4D G s β₀ (cube4 M')
      (fun U ↦ χ U * Real.exp (a * |ballCondExpect G s β₀ M' R 0 (ψ 0) U -
        fieldMean s β₀ (cube4 M') ψ|)) ≤ 2 * M₁ :=
    (h4.trans (add_le_add hpyr_pos hpyr_neg)).trans (le_of_eq (two_mul M₁).symm)
  exact ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall G hs β₀ hR
    (0 : Site4D (cube4 M')) hψ ha hB hχ hχ0 hχ1 hsingle

end

end Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
