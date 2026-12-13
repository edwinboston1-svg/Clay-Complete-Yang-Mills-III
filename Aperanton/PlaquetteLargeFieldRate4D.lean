/-
  PlaquetteLargeFieldRate4D: every plaquette, and the rate in the coupling for SU(2) (the slope
  page's section 107; seat iii-5e, 2026-11-20).

  PART I, every compact group.  `PlaquetteChessboard4D` bounds the exponential moment of the
  deficit of ONE plaquette (the plane `(0, 1)` at the site `(0, 0, 1, 1)`) of a dyadic box.

  * LR1 `ymExpect4D_plaquette_le_of_base`: a bound of `E[f (s (U_p))]` at the base plaquette of
    every dyadic box at the coupling `β` holds at every plaquette of every dyadic box at the
    coupling `β` (the invariance of `ymExpect4D` under the exchange of axes and translations).
  * LR2 `ymExpect4D_exp_plaquette_deficit_le_all`, `plaquette_largeField_bound_all`: PC2 and PC3
    at every plaquette.

  PART II, SU(2) with the plaquette function `charPlaq SU2Group su2FundRep` of `(UNB)`.

  * LR3 `su2_ball_mass_ge`: `r ^ 3 / (6 π ^ 3) ≤ probHaar {g | su2Angle g < r}` for `0 < r ≤ π`.
  * LR4 `su2_plaquette_floor`: four elements of angle below `r` have a plaquette of value at
    least `2 - 16 r ^ 2`.
  * LR5 `su2_exp_plaquette_deficit_le`: at `β ≥ 1`, `0 ≤ θ ≤ β`, every plaquette of every dyadic
    box, `E[exp (θ (2 - s (U_p)))] ≤ su2RateConst * β ^ 24`.
  * LR6 `su2_plaquette_largeField`: the probability of a deficit of at least `δ` is at most
    `su2RateConst * β ^ 24 * exp (-(β δ))`.

  WHAT IT IS NOT.  The boxes are dyadic.  The exponent `24 = 16 * 3 / 2` and the constant are not
  sharp.  The circle has the same statement with another exponent, so no row is a step to
  `(UNB)`.  `(UNB)` is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.PlaquetteChessboard4D
import Aperanton.HotDeconfinementAndLinkGap
import Aperanton.SU2HotWitness
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option linter.style.setOption false

open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.WeakCouplingFloor4D
open Aperanton.PlaquetteChessboard4D

namespace Aperanton.PlaquetteLargeFieldRate4D

noncomputable section

/-! ## 1. Translations and the exchange of axes on one plaquette -/

section Covariance

variable {G : Type*} [Group G] [MeasurableSpace G] {N : Fin 4 → ℕ}

/-- The translation of a configuration on a plaquette: the value at the translated
configuration at the translated site is the value at the site. -/
theorem plaqVal_shiftConfig (s : G → ℝ) (a b : Fin 4) (hab : a < b) (v : Site4D N)
    (U : Link4D N → G) (x : Site4D N) :
    plaqVal s a b hab (Aperanton.Peristrophe.shiftConfig v U) (x + v) = plaqVal s a b hab U x :=
  congrArg s (Aperanton.Peristrophe.plaquetteHolonomy4D_shiftConfig v U x ⟨(a, b), hab⟩)

end Covariance

/-- For every plane `(a, b)` there is an exchange of the axes that sends `1` to `a` and `0` to
`b`. -/
theorem exists_perm_plane (a b : Fin 4) (hab : a < b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 1 = a ∧ σ 0 = b := by
  have hne : a ≠ b := ne_of_lt hab
  refine ⟨Equiv.swap b 0 * Equiv.swap (Equiv.swap b 0 a) 1, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_self]
  · have hc : Equiv.swap b 0 a ≠ 0 := by
      intro h
      have h2 := congrArg (Equiv.swap b 0) h
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
      exact hne h2
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (b := 1) hc.symm (by decide),
      Equiv.swap_apply_right]

section Transport

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The expectation of a function of one plaquette does not depend on the site. -/
theorem ymExpect4D_plaqVal_site_indep {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (f : ℝ → ℝ) (a b : Fin 4) (hab : a < b) (x y : Site4D N) :
    ymExpect4D G s β N (fun U ↦ f (plaqVal s a b hab U x)) =
      ymExpect4D G s β N (fun U ↦ f (plaqVal s a b hab U y)) := by
  have h := Aperanton.Peristrophe.ymExpect4D_shiftConfig s β (x - y)
    (fun U : Link4D N → G ↦ f (plaqVal s a b hab U x))
  have hpt : ∀ U : Link4D N → G,
      plaqVal s a b hab (Aperanton.Peristrophe.shiftConfig (x - y) U) x =
        plaqVal s a b hab U y := by
    intro U
    have h0 := plaqVal_shiftConfig s a b hab (x - y) U y
    have hxy : y + (x - y) = x := by abel
    rw [hxy] at h0
    exact h0
  simp only [hpt] at h
  exact h.symm

/-- **LR1, EVERY PLAQUETTE FROM THE BASE PLAQUETTE.**  For a plaquette function invariant under
inverse: a bound `K` of `E[f (s (U_p))]` at the base plaquette (the plane `(0, 1)` at the site
`(0, 0, 1, 1)`) of EVERY dyadic box at the coupling `β` holds at every plaquette of every dyadic
box at the coupling `β`. -/
theorem ymExpect4D_plaquette_le_of_base {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (f : ℝ → ℝ) {K : ℝ}
    (hbase : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)] (k' : Fin 4 → ℕ),
      (∀ μ, N' μ = 2 ^ k' μ) → (∀ μ, 1 ≤ k' μ) →
      ymExpect4D G s β N' (fun U ↦ f (plaqVal s 0 1 lt01 U (mkSite4D (N := N') 0 0 1 1))) ≤ K)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ)
    (hk : ∀ μ, 1 ≤ k μ) (p : Plaquette4D N) :
    ymExpect4D G s β N (fun U ↦ f (s (plaquetteHolonomy4D U p))) ≤ K := by
  obtain ⟨y, ⟨⟨a, b⟩, hab⟩⟩ := p
  obtain ⟨σ, ha, hb⟩ := exists_perm_plane a b hab
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  have h1 : ymExpect4D G s β N (fun U ↦ f (s (plaquetteHolonomy4D U (y, ⟨(a, b), hab⟩)))) =
      ymExpect4D G s β (N ∘ σ) (fun U ↦ f (plaqVal s 0 1 lt01 U (permSitePull σ y))) := by
    rw [← ymExpect4D_perm_axes G hs_inv β N σ]
    have hpt : ∀ U : Link4D (N ∘ σ) → G,
        s (plaquetteHolonomy4D (permLinkConfig G σ U) (y, ⟨(a, b), hab⟩)) =
          plaqVal s 0 1 lt01 U (permSitePull σ y) :=
      fun U ↦ plaqVal_perm_rev hs_inv σ U y hab lt01 ha hb
    simp only [hpt]
  have h2 := ymExpect4D_plaqVal_site_indep (N := N ∘ σ) s β f 0 1 lt01 (permSitePull σ y)
    (mkSite4D (N := N ∘ σ) 0 0 1 1)
  rw [h1, h2]
  exact hbase (N ∘ σ) (k ∘ σ) (fun μ ↦ hN (σ μ)) (fun μ ↦ hk (σ μ))

end Transport

/-! ## 2. LR2: the bounds of `PlaquetteChessboard4D` at every plaquette -/

section All

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **LR2, THE EXPONENTIAL MOMENT AT EVERY PLAQUETTE.**  On a dyadic box, with `s ≤ s 1` and a
floor `m` of the plaquette on an open `W ∋ 1`: for `0 ≤ θ ≤ β` and EVERY plaquette `p`, the
expectation of `exp (θ (s 1 - s (U_p)))` is at most
`(probHaar G W)⁻¹ ^ 16 * exp (24 β (s 1 - m))`. -/
theorem ymExpect4D_exp_plaquette_deficit_le_all {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {m : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, m ≤ s (a * b * c⁻¹ * d⁻¹))
    {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D G s β N (fun U ↦ Real.exp (θ * (s 1 - s (plaquetteHolonomy4D U p)))) ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - m)) := by
  refine ymExpect4D_plaquette_le_of_base hs_inv β (fun x ↦ Real.exp (θ * (s 1 - x))) ?_
    k hN hk p
  intro N2 _ k2 hN2 hk2
  exact ymExpect4D_exp_plaquette_deficit_le k2 hN2 hk2 hs hs_conj hs_inv hmax hW h1W hm
    hθ0 hθβ

/-- The large-field bound at every plaquette from a floor of the plaquette at `δ / 96`. -/
theorem plaquette_largeField_of_floor_all {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {δ : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - δ / 96 ≤ s (a * b * c⁻¹ * d⁻¹))
    {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D N) :
    wilsonProb4D G s β N {U | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
      (((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (-(β * δ / 4)) := by
  have hmom := ymExpect4D_exp_plaquette_deficit_le_all k hN hk hs hs_conj hs_inv hmax hW h1W
    hm (θ := β / 2) (β := β) (by linarith) (by linarith) p
  have hch := wilsonProb4D_deficit_le_of_expMoment hs β p (δ := δ)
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

/-- **LR2, THE LARGE-FIELD BOUND AT EVERY PLAQUETTE.**  For every deficit `δ > 0` there is a
constant `C > 0`, free of the box, of the plaquette and of the coupling, such that at every
`β ≥ 0`, on every dyadic box and at EVERY plaquette, the probability of a deficit of at least
`δ` is at most `C * exp (-(β δ / 4))`. -/
theorem plaquette_largeField_bound_all {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (k : Fin 4 → ℕ), (∀ μ, N μ = 2 ^ k μ) → (∀ μ, 1 ≤ k μ) → ∀ p : Plaquette4D N,
      wilsonProb4D G s β N {U | δ ≤ s 1 - s (plaquetteHolonomy4D U p)} ≤
        C * Real.exp (-(β * δ / 4)) := by
  obtain ⟨W, hW, h1W, hm⟩ := exists_open_plaquette_floor hs (η := δ / 96) (by positivity)
  have hv : 0 < ((probHaar G) W).toReal :=
    ENNReal.toReal_pos (hW.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  refine ⟨(((probHaar G) W).toReal)⁻¹ ^ 16, pow_pos (inv_pos.mpr hv) _, ?_⟩
  intro β hβ N _ k hN hk p
  exact plaquette_largeField_of_floor_all k hN hk hs hs_conj hs_inv hmax hW h1W hm hβ p

end All

/-! ## 3. SU(2): the plaquette function, its floor near the identity, and the mass of a ball -/

/-- The class angle of SU(2) is at most `π`. -/
theorem su2Angle_le_pi (g : SU2Group) : su2Angle g ≤ Real.pi :=
  Real.arccos_le_pi _

/-- The plaquette function of SU(2) is twice the cosine of the class angle. -/
theorem su2_charPlaq_eq_two_cos (g : SU2Group) :
    charPlaq SU2Group su2FundRep g = 2 * Real.cos (su2Angle g) := by
  have h := su2_halfTrace_mem_Icc g
  rw [Aperanton.SU2HotWitness.charPlaq_eq, ← su2HalfTrace_eq_re_00]
  unfold su2Angle
  rw [Real.cos_arccos h.1 h.2]

/-- The plaquette function of SU(2) is largest at the identity. -/
theorem su2_charPlaq_le_one (g : SU2Group) :
    charPlaq SU2Group su2FundRep g ≤ charPlaq SU2Group su2FundRep 1 := by
  rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one, su2_charPlaq_eq_two_cos]
  linarith [Real.cos_le_one (su2Angle g)]

/-- **LR4, THE FLOOR OF SU(2).**  Four elements of class angle below `r` have a plaquette of
value at least `2 - 16 r ^ 2`. -/
theorem su2_plaquette_floor {r : ℝ} {a b c d : SU2Group} (ha : su2Angle a < r)
    (hb : su2Angle b < r) (hc : su2Angle c < r) (hd : su2Angle d < r) :
    2 - 16 * r ^ 2 ≤ charPlaq SU2Group su2FundRep (a * b * c⁻¹ * d⁻¹) := by
  have hang : su2Angle (a * b * c⁻¹ * d⁻¹) ≤ 4 * r := by
    have h1 := su2_angle_mul_le (a * b * c⁻¹) d⁻¹
    have h2 := su2_angle_mul_le (a * b) c⁻¹
    have h3 := su2_angle_mul_le a b
    rw [su2Angle_inv] at h1 h2
    linarith
  have hnn := su2Angle_nonneg (a * b * c⁻¹ * d⁻¹)
  have hr : 0 ≤ 4 * r := hnn.trans hang
  have hsq : su2Angle (a * b * c⁻¹ * d⁻¹) ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ hnn hang 2
  have hcos := Real.one_sub_sq_div_two_le_cos (x := su2Angle (a * b * c⁻¹ * d⁻¹))
  rw [su2_charPlaq_eq_two_cos]
  nlinarith

/-- The bump of the ball of radius `r`: `0` on values up to `2 cos r`, at most `1` on values up
to `2`, at least `1 / 2` on values from `1 + cos r`. -/
def ballBump (r x : ℝ) : ℝ := max 0 ((x - 2 * Real.cos r) / (2 - 2 * Real.cos r))

/-- The bump is continuous. -/
theorem continuous_ballBump (r : ℝ) : Continuous (ballBump r) := by
  unfold ballBump
  exact continuous_const.max ((continuous_id.sub continuous_const).div_const _)

/-- The bump is nonnegative. -/
theorem ballBump_nonneg (r x : ℝ) : 0 ≤ ballBump r x := le_max_left _ _

/-- The bump is at most `1` on values up to `2`. -/
theorem ballBump_le_one {r x : ℝ} (hcr : Real.cos r < 1) (hx : x ≤ 2) : ballBump r x ≤ 1 := by
  have hD : 0 < 2 - 2 * Real.cos r := by linarith
  unfold ballBump
  refine max_le zero_le_one ?_
  rw [div_le_one hD]
  linarith

/-- The bump vanishes on values up to `2 cos r`. -/
theorem ballBump_eq_zero {r x : ℝ} (hcr : Real.cos r < 1) (hx : x ≤ 2 * Real.cos r) :
    ballBump r x = 0 := by
  have hD : 0 < 2 - 2 * Real.cos r := by linarith
  unfold ballBump
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le)

/-- The bump is at least `1 / 2` on values from `1 + cos r`. -/
theorem half_le_ballBump {r x : ℝ} (hcr : Real.cos r < 1) (hx : 1 + Real.cos r ≤ x) :
    1 / 2 ≤ ballBump r x := by
  have hD : 0 < 2 - 2 * Real.cos r := by linarith
  unfold ballBump
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀ hD]
  linarith

/-- **LR3, THE BALL OF SU(2).**  For `0 < r ≤ π` the Haar mass of the ball of class angle below
`r` is at least `r ^ 3 / (6 π ^ 3)`. -/
theorem su2_ball_mass_ge {r : ℝ} (hr : 0 < r) (hrπ : r ≤ Real.pi) :
    r ^ 3 / (6 * Real.pi ^ 3) ≤ ((probHaar SU2Group) {g : SU2Group | su2Angle g < r}).toReal := by
  have hπ := Real.pi_pos
  have hcr : Real.cos r < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hrπ hr
    rwa [Real.cos_zero] at h
  have hball_meas : MeasurableSet {g : SU2Group | su2Angle g < r} :=
    (isOpen_lt continuous_su2Angle continuous_const).measurableSet
  -- the bump of the plaquette function is below the indicator of the ball
  have hpt : ∀ g : SU2Group, ballBump r (charPlaq SU2Group su2FundRep g) ≤
      Set.indicator {g : SU2Group | su2Angle g < r} (1 : SU2Group → ℝ) g := by
    intro g
    by_cases hg : su2Angle g < r
    · rw [Set.indicator_of_mem (show g ∈ {g : SU2Group | su2Angle g < r} from hg)]
      refine ballBump_le_one hcr ?_
      rw [su2_charPlaq_eq_two_cos]
      linarith [Real.cos_le_one (su2Angle g)]
    · rw [Set.indicator_of_notMem (show g ∉ {g : SU2Group | su2Angle g < r} from hg)]
      refine le_of_eq (ballBump_eq_zero hcr ?_)
      rw [su2_charPlaq_eq_two_cos]
      have hle : r ≤ su2Angle g := not_lt.mp hg
      have hcos : Real.cos (su2Angle g) ≤ Real.cos r :=
        Real.cos_le_cos_of_nonneg_of_le_pi hr.le (su2Angle_le_pi g) hle
      linarith
  have hint1 : Integrable (fun g : SU2Group ↦ ballBump r (charPlaq SU2Group su2FundRep g))
      (probHaar SU2Group) :=
    ((continuous_ballBump r).comp
      (continuous_charPlaq SU2Group su2FundRep)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (Set.indicator {g : SU2Group | su2Angle g < r} (1 : SU2Group → ℝ))
      (probHaar SU2Group) :=
    (integrable_const (1 : ℝ)).indicator hball_meas
  have hmono := integral_mono hint1 hint2 hpt
  rw [integral_indicator_one hball_meas,
    Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (ballBump r) (continuous_ballBump r)]
    at hmono
  -- the interval integral from below
  have hGcont : Continuous (fun θ : ℝ ↦ ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2) :=
    ((continuous_ballBump r).comp (continuous_const.mul Real.continuous_cos)).mul
      (Real.continuous_sin.pow 2)
  have hG0 : ∀ θ : ℝ, 0 ≤ ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2 := fun θ ↦
    mul_nonneg (ballBump_nonneg r _) (sq_nonneg _)
  have hr2 : r / 2 ≤ Real.pi := by linarith
  have hsplit : (∫ θ in (0 : ℝ)..(r / 2), ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2) +
      (∫ θ in (r / 2)..Real.pi, ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hGcont.intervalIntegrable 0 (r / 2)) (hGcont.intervalIntegrable (r / 2) Real.pi)
  have htail : 0 ≤ ∫ θ in (r / 2)..Real.pi, ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2 :=
    intervalIntegral.integral_nonneg hr2 fun θ _ ↦ hG0 θ
  have hc0 : 0 ≤ Real.cos (r / 2) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hc1 : Real.cos (r / 2) ≤ 1 := Real.cos_le_one _
  have hdbl : Real.cos r = 2 * Real.cos (r / 2) ^ 2 - 1 := by
    have h := Real.cos_sq (r / 2)
    have h2 : 2 * (r / 2) = r := by ring
    rw [h2] at h
    linarith
  have hhead : ∫ θ in (0 : ℝ)..(r / 2), 2 / Real.pi ^ 2 * θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(r / 2), ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _)
      (hGcont.intervalIntegrable _ _) ?_
    intro θ hθ
    have hθ0 : 0 ≤ θ := hθ.1
    have hθr : θ ≤ r / 2 := hθ.2
    have hsin : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 (by linarith)
    have hsin0 : 0 ≤ 2 / Real.pi * θ := by positivity
    have hsq : (2 / Real.pi * θ) ^ 2 ≤ Real.sin θ ^ 2 := pow_le_pow_left₀ hsin0 hsin 2
    have hcθ : Real.cos (r / 2) ≤ Real.cos θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hr2 hθr
    have hkey : 1 + Real.cos r ≤ 2 * Real.cos θ := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
    have hhalf : 1 / 2 ≤ ballBump r (2 * Real.cos θ) := half_le_ballBump hcr hkey
    calc 2 / Real.pi ^ 2 * θ ^ 2 = 1 / 2 * (2 / Real.pi * θ) ^ 2 := by ring
      _ ≤ ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2 :=
          mul_le_mul hhalf hsq (sq_nonneg _) (ballBump_nonneg r _)
  have hval : ∫ θ in (0 : ℝ)..(r / 2), 2 / Real.pi ^ 2 * θ ^ 2 =
      r ^ 3 / (12 * Real.pi ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  have hI : r ^ 3 / (12 * Real.pi ^ 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, ballBump r (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    rw [← hsplit, ← hval]
    linarith
  have hfinal : r ^ 3 / (6 * Real.pi ^ 3) = 2 / Real.pi * (r ^ 3 / (12 * Real.pi ^ 2)) := by
    ring
  rw [hfinal, ← measureReal_def]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans hmono

/-! ## 4. LR5 and LR6: the moment and the large-field bound with their rate -/

/-- The constant of the rate: `(6 π ^ 3) ^ 16 * exp 384`. -/
def su2RateConst : ℝ := (6 * Real.pi ^ 3) ^ 16 * Real.exp 384

/-- **LR5, THE MOMENT WITH ITS RATE.**  For SU(2) with its plaquette function, at every
`β ≥ 1`, every `0 ≤ θ ≤ β` and every plaquette of every dyadic box:
`E[exp (θ (2 - s (U_p)))] ≤ su2RateConst * β ^ 24`. -/
theorem su2_exp_plaquette_deficit_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {β θ : ℝ} (hβ : 1 ≤ β) (hθ0 : 0 ≤ θ)
    (hθβ : θ ≤ β) (p : Plaquette4D N) :
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
        (fun U ↦ Real.exp (θ * (2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)))) ≤
      su2RateConst * β ^ 24 := by
  have hβ0 : 0 < β := by linarith
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = 1 / Real.sqrt β := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hr_def]; positivity
  have hr1 : r ≤ 1 := by
    rw [hr_def, div_le_one hsqrt]
    exact hsqrt1
  have hrπ : r ≤ Real.pi := hr1.trans (by linarith [Real.pi_gt_three])
  have hr2 : r ^ 2 = 1 / β := by
    rw [hr_def, div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hW : IsOpen {g : SU2Group | su2Angle g < r} :=
    isOpen_lt continuous_su2Angle continuous_const
  have h1W : (1 : SU2Group) ∈ {g : SU2Group | su2Angle g < r} := by
    change su2Angle 1 < r
    rw [su2Angle_one]
    exact hr
  have hPC := ymExpect4D_exp_plaquette_deficit_le_all k hN hk
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    (charPlaq_inv SU2Group su2FundRep) su2_charPlaq_le_one hW h1W
    (m := 2 - 16 * r ^ 2)
    (fun a ha b hb c hc d hd ↦ su2_plaquette_floor ha hb hc hd) hθ0 hθβ p
  rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one] at hPC
  have hβr : β * r ^ 2 = 1 := by
    rw [hr2, mul_one_div, div_self hβ0.ne']
  have hexp : 24 * β * (2 - (2 - 16 * r ^ 2)) = 384 := by
    have h : 24 * β * (2 - (2 - 16 * r ^ 2)) = 384 * (β * r ^ 2) := by ring
    rw [h, hβr, mul_one]
  rw [hexp] at hPC
  have hv := su2_ball_mass_ge hr hrπ
  have hv0 : 0 < r ^ 3 / (6 * Real.pi ^ 3) := by positivity
  have hinv : (((probHaar SU2Group) {g : SU2Group | su2Angle g < r}).toReal)⁻¹ ≤
      (r ^ 3 / (6 * Real.pi ^ 3))⁻¹ := inv_anti₀ hv0 hv
  have hr48 : (r ^ 3) ^ 16 = (r ^ 2) ^ 24 := by ring
  have hinv_eq : ((r ^ 3 / (6 * Real.pi ^ 3))⁻¹) ^ 16 = (6 * Real.pi ^ 3) ^ 16 * β ^ 24 := by
    rw [inv_div, div_pow, hr48, hr2, one_div, inv_pow, div_inv_eq_mul]
  have hpow : (((probHaar SU2Group) {g : SU2Group | su2Angle g < r}).toReal)⁻¹ ^ 16 ≤
      (6 * Real.pi ^ 3) ^ 16 * β ^ 24 := by
    rw [← hinv_eq]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hinv 16
  have hfin : su2RateConst * β ^ 24 = (6 * Real.pi ^ 3) ^ 16 * β ^ 24 * Real.exp 384 := by
    unfold su2RateConst
    ring
  rw [hfin]
  exact hPC.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)

/-- **LR6, THE LARGE-FIELD BOUND WITH ITS RATE.**  For SU(2) with its plaquette function, at
every `β ≥ 1`, every real `δ` and every plaquette of every dyadic box, the probability of a
deficit of at least `δ` is at most `su2RateConst * β ^ 24 * exp (-(β δ))`. -/
theorem su2_plaquette_largeField {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Fin 4 → ℕ)
    (hN : ∀ μ, N μ = 2 ^ k μ) (hk : ∀ μ, 1 ≤ k μ) {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N)
    (δ : ℝ) :
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) β N
        {U | δ ≤ 2 - charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U p)} ≤
      su2RateConst * β ^ 24 * Real.exp (-(β * δ)) := by
  have hmom := su2_exp_plaquette_deficit_le k hN hk hβ (by linarith : (0 : ℝ) ≤ β) le_rfl p
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq SU2Group su2FundRep)
    β p (θ := β) (δ := δ) (K := su2RateConst * β ^ 24) (by linarith)
    (by rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one]; exact hmom)
  rw [Aperanton.CentreFluxSU2Sectors4D.charPlaq_one] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

end

end Aperanton.PlaquetteLargeFieldRate4D

#print axioms Aperanton.PlaquetteLargeFieldRate4D.ymExpect4D_plaquette_le_of_base
#print axioms Aperanton.PlaquetteLargeFieldRate4D.ymExpect4D_exp_plaquette_deficit_le_all
#print axioms Aperanton.PlaquetteLargeFieldRate4D.plaquette_largeField_bound_all
#print axioms Aperanton.PlaquetteLargeFieldRate4D.su2_ball_mass_ge
#print axioms Aperanton.PlaquetteLargeFieldRate4D.su2_plaquette_floor
#print axioms Aperanton.PlaquetteLargeFieldRate4D.su2_exp_plaquette_deficit_le
#print axioms Aperanton.PlaquetteLargeFieldRate4D.su2_plaquette_largeField
