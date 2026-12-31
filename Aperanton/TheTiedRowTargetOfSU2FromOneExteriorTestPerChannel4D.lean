/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheLargestWilsonPredictionOverAllNestedBallRadii4D
import Aperanton.AllFixedAnnulusOrdersFromLogarithmicTestsOnDyadicWilsonBalls4D
import Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
import Aperanton.PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D
import Aperanton.PairOfARawChannelOfATowerFromTheBoundOfItsAnnulusConditionals4D

/-!
# One exterior test for the annulus clause of the tied-row target

At each fixed separation test just one site and the exterior of the
ball of radius 2r+1 under the ordinary Wilson law. Apply that test at
one fourth of the requested separation. A maximal inequality then
controls the entire annulus at the larger separation. Polynomial tower
growth pays for the removed exceptional set. In particular no tuple
of tilted laws is a hypothesis of this route.

The exterior estimate for the actual channels is still an input. This
does not establish the joint excess variance or the entropy of the
prediction experiment.
-/

namespace Aperanton.WilsonExteriorTower
noncomputable section
open Filter Set Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (cube4)
open Aperanton.ContinuumRungBridge4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiChannelWightmanAndEMT4D Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.WilsonLastCrossing
open Aperanton.Peristrophe (shiftConfig ymExpect4D_shiftConfig)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.PairOfARawChannelOfATower4D (tendsto_level_mul_twoLoopSpacing)
open Aperanton.SubExpMGFFourLayerMasterWeld4D
  (const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

section One

variable {M : ℕ} [NeZero M]
local notation "Ω" => (Link4D (cube4 M) → G)
local notation "S" => Site4D (cube4 M)

/-- The only exterior probability used. Centering is by the original law. -/
def exterior (s : G → ℝ) (β : ℝ) (ψ : S → Ω → ℝ) (r : ℕ) (a : ℝ) : Set Ω :=
  {U | a < |ballCondExpect G s β M (2 * r + 1) 0 (ψ 0) U - fieldMean s β (cube4 M) ψ|}

def largeAnnulus (s : G → ℝ) (β : ℝ) (ψ : S → Ω → ℝ) (R : ℕ) (a : ℝ) (z : S) : Set Ω :=
  {U | a < |annulusCondCentred G s β M R ψ z U|}

theorem large_measurable {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {ψ : S → Ω → ℝ} (hψ : ∀ z, Continuous (ψ z)) (R : ℕ) (a : ℝ) (z : S) :
    MeasurableSet (largeAnnulus s β ψ R a z) :=
  (isOpen_lt continuous_const (continuous_annulusCondCentred G hs β hψ z).abs).measurableSet

omit [T2Space G] [SecondCountableTopology G] in
theorem large_shift (s : G → ℝ) (β : ℝ) {ψ : S → Ω → ℝ}
    (hshift : ∀ (x v : S) (U : Ω), ψ (x + v) (shiftConfig v U) = ψ x U)
    (R : ℕ) (a : ℝ) (z : S) :
    mass s β (largeAnnulus s β ψ R a z) = mass s β (largeAnnulus s β ψ R a 0) := by
  unfold mass restricted
  rw [← ymExpect4D_shiftConfig s β z ((largeAnnulus s β ψ R a z).indicator (fun _ ↦ (1 : ℝ)))]
  congr 1
  funext U
  have h := annulusCondCentred_shift_site G s β (R := R) ψ hshift 0 z U
  rw [zero_add] at h
  simp only [Set.indicator, largeAnnulus, Set.mem_ofPred_eq, h]
  split_ifs with hval
  · exact (ite_eq_left hval).symm
  · exact (ite_eq_right hval).symm

/-- Finite-volume transfer at arbitrary radii. All radius choices in
the annulus are covered by the same stopping bound. -/
theorem exterior_to_annulus {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {ψ : S → Ω → ℝ} (hψ : ∀ z, Continuous (ψ z))
    {R r : ℕ} (hrR : 2 * r + 1 ≤ R) {a v t : ℝ}
    (ha : 0 ≤ a) (hv : 0 ≤ v) (ht : a + v ≤ t) :
    v * mass s β (largeAnnulus s β ψ R t 0) ≤
      2 * siteZeroSupNorm ψ * mass s β (exterior s β ψ r a) := by
  have hsup := siteZeroSupNorm_laws ψ (hψ 0)
  have hm : |fieldMean s β (cube4 M) ψ| ≤ siteZeroSupNorm ψ :=
    Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G hs β (cube4 M) (hψ 0) hsup.2.1
  have hq : ∀ U, |ballCondExpect G s β M (2 * r + 1) 0 (ψ 0) U -
      fieldMean s β (cube4 M) ψ| ≤ 2 * siteZeroSupNorm ψ := fun U ↦
    (abs_sub _ _).trans ((add_le_add
      (abs_ballCondExpect_le G hs β M _ 0 (hψ 0) hsup.2.1 U) hm).trans_eq (two_mul _).symm)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hv)
    (maximal_tail hs β 0 (hψ 0) _ ha hv (mul_nonneg zero_le_two hsup.1) _ (2 * R) hq)
  refine restrict_mono hs β (large_measurable hs β hψ R t 0)
    (hits_measurable hs β 0 (hψ 0) _ _ _ _) ?_ continuous_const continuous_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  intro U hu
  by_contra hn
  exact (not_lt.mpr ((annulus_off_hits s β 0 ψ (by omega : 1 ≤ R)
    hrR (by omega) hn).trans ht)) hu

end One

/-- Common constants are fixed before the channel, the separation and
the onset. No mixed test, spatial supremum or auxiliary field occurs. -/
def OneExteriorTest (s : G → ℝ) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (p : FullChannelIdx4D → ℕ)
    (ψ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ) : Prop :=
  ∃ (γ u : ℝ) (A : FullChannelIdx4D → ℝ), 0 < γ ∧ 0 < u ∧ (∀ α, 0 ≤ A α) ∧
    ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ u →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m : ℕ in atTop,
        let r := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
        mass s (β m) (exterior s (β m) (ψ α m) r (A α * ((r : ℝ)⁻¹) ^ p α)) ≤
          D * Real.exp (-(γ * (r : ℝ)))

/-- Both integer radii, with the extra one in the exterior ball. -/
theorem quarter_scales {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hsmall : 16 * ((0 : ℝ) + 3) * a ≤ δ / 4) :
    let R := uvAnnulusRadius δ a
    let r := uvAnnulusRadius (δ / 4) a
    1 ≤ r ∧ 2 * r + 1 ≤ R ∧ (R : ℝ) ≤ 6 * r ∧
      (r : ℝ) ≤ δ / 64 * a⁻¹ ∧ δ / (96 * a) ≤ (r : ℝ) := by
  intro R r
  obtain ⟨h1, -, h2, h3, -⟩ := uvAnnulusRadius_bounds (r_loc := 0) ha
    (by positivity : 0 < δ / 4) (by simpa using hsmall)
  obtain ⟨-, -, h4, h5, -⟩ := uvAnnulusRadius_bounds (r_loc := 0) ha hδ
    (by push_cast; linarith)
  change (r : ℝ) * a ≤ _ at h2
  change _ ≤ (r : ℝ) at h3
  change (R : ℝ) * a ≤ _ at h4
  change _ ≤ (R : ℝ) at h5
  rw [div_le_iff₀ (by positivity)] at h3 h5
  have h6 : 2 * (r : ℝ) < R := (mul_lt_mul_iff_left₀ ha).mp (by linarith)
  have h7 : 2 * r < R := by exact_mod_cast h6
  refine ⟨h1, by omega, (mul_le_mul_iff_left₀ ha).mp (by linarith), ?_, ?_⟩
  · rw [← div_eq_mul_inv, le_div_iff₀ ha]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- The two subexponential costs, the inner ceiling and the denominator,
are paid before taking a tuple of sites. -/
theorem pay_scales {δ a γ r R D B x y : ℝ} (ha : 0 < a)
    (hγ : 0 < γ) (hr : 0 < r) (hR : R ≤ 6 * r) (hl : δ / (96 * a) ≤ r)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (p : ℕ)
    (hp : 2 * r ^ p ≤ Real.exp (γ * δ / 384 / a))
    (hs : B ≤ Real.exp (γ * δ / 384 / a))
    (hx : r⁻¹ ^ p * x ≤ 2 * B * y) (hy : y ≤ D * Real.exp (-(γ * r))) :
    x ≤ D * Real.exp (-(γ / 12 * R)) := by
  have hc : γ * δ / 384 / a ≤ γ * r / 4 := by
    rw [div_le_iff₀ ha]
    rw [div_le_iff₀ (by positivity)] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hγ.le]
  have he : γ * δ / 384 / a + γ * δ / 384 / a + -(γ * r) ≤ -(γ / 12 * R) := by
    linarith only [hc, mul_le_mul_of_nonneg_left hR hγ.le]
  calc
    x = r ^ p * (r⁻¹ ^ p * x) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
    _ ≤ r ^ p * (2 * B * (D * Real.exp (-(γ * r)))) :=
      mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left hy (by positivity)))
        (by positivity)
    _ = D * ((2 * r ^ p * B) * Real.exp (-(γ * r))) := by ring
    _ ≤ D * ((Real.exp (γ * δ / 384 / a) * Real.exp (γ * δ / 384 / a)) *
        Real.exp (-(γ * r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hp hs hB (Real.exp_pos _).le) (Real.exp_pos _).le) hD
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hD

/-- Ordinary one-site input at a quarter separation, annulus conclusion at
every translated site. The onset is independent of the site. -/
theorem annulus_tail {s : G → ℝ} (hs : Continuous s) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (β : ℕ → ℝ)
    (ψ : ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (hψ : ∀ m z, Continuous (ψ m z))
    (hshift : ∀ m x v U, ψ m (x + v) (shiftConfig v U) = ψ m x U)
    (hsup : ∀ {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm (ψ m) ≤ Real.exp (c / twoLoopSpacing ℓ M₁ m))
    (p : ℕ) {A γ δ D : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) (hδ : 0 < δ) (hD : 0 ≤ D)
    (h : ∀ᶠ m : ℕ in atTop,
      let r := uvAnnulusRadius (δ / 4) (twoLoopSpacing ℓ M₁ m)
      mass s (β m) (exterior s (β m) (ψ m) r (A * ((r : ℝ)⁻¹) ^ p)) ≤
        D * Real.exp (-(γ * (r : ℝ)))) :
    ∀ᶠ m : ℕ in atTop, ∀ z,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
      mass s (β m) (largeAnnulus s (β m) (ψ m) R
        ((A + 1) * 6 ^ p * ((R : ℝ)⁻¹) ^ p) z) ≤
        D * Real.exp (-(γ / 12 * (R : ℝ))) := by
  have hc : 0 < γ * δ / 384 := by positivity
  have hlim : ∀ᶠ m : ℕ in atTop,
      16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ M₁ m ≤ δ / 4 :=
    (tendsto_level_mul_twoLoopSpacing hℓ M₁).eventually (Iic_mem_nhds (by positivity))
  filter_upwards [h, hsup hc, hlim,
    const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      (2 * (δ / 64) ^ p) p hc] with m hm hu hl hp z
  let a := twoLoopSpacing ℓ M₁ m
  have ha : 0 < a := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m
  let r := uvAnnulusRadius (δ / 4) a
  intro R
  have hsml : 16 * ((0 : ℝ) + 3) * a ≤ δ / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_nonneg m) le_rfl) (by norm_num)) ha.le) hl
  obtain ⟨hr, hb, hR, hru, hrl⟩ := quarter_scales hδ ha hsml
  have hr0 : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR0 : 0 < (R : ℝ) := Nat.cast_pos.mpr (show 0 < R from lt_of_lt_of_le
    (by positivity) hb)
  have hinv : (r : ℝ)⁻¹ ≤ 6 * (R : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hR0, inv_mul_le_iff₀ hr0, mul_comm]
    exact hR
  have ht : A * ((r : ℝ)⁻¹) ^ p + ((r : ℝ)⁻¹) ^ p ≤
      (A + 1) * 6 ^ p * ((R : ℝ)⁻¹) ^ p := by
    rw [mul_assoc (A + 1), ← mul_pow, show A * ((r : ℝ)⁻¹) ^ p + ((r : ℝ)⁻¹) ^ p =
      (A + 1) * ((r : ℝ)⁻¹) ^ p by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv p) (by positivity)
  have hpr : 2 * (r : ℝ) ^ p ≤ Real.exp (γ * δ / 384 / a) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hru p)
      (by norm_num : (0 : ℝ) ≤ 2)) ?_
    rw [mul_pow, ← mul_assoc]
    exact hp
  rw [large_shift s (β m) (hshift m)]
  exact pay_scales ha hγ hr0 hR hrl hD (siteZeroSupNorm_laws _ (hψ m 0)).1 p hpr hu
    (exterior_to_annulus hs (β m) (hψ m) hb (by positivity) (by positivity) ht) hm

/-- The actual all-channel joint bound of the tower. The exceptional
probability adds over the sites. Even coincident locations are allowed
by this argument. -/
theorem tower_of_exterior [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F : FaithfulGaugeCarrier G L.repDim)
    {d : ℕ} (F' : FaithfulGaugeCarrier G d) {ℓ z₀ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (b : ℝ) (e : ℕ → ℝ) (K : ℕ → ℕ)
    (T : CurvatureRenormTower4D) (p : FullChannelIdx4D → ℕ)
    (hZ : Tendsto T.Z_trace_mix atTop (𝓝 z₀))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d
      (twoLoopSpacing ℓ M₁) T)
    (htest : OneExteriorTest F.wilsonPlaq ℓ M₁ K (twoLoopBetaSchedule G L b e) p
      (idcRawField L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p)) :
    AnnulusBoundOfTheTowerAtScheduleHyp L F F' ℓ M₁ b e K T p := by
  obtain ⟨γ, u, A, hγ, hu, hA, h⟩ := htest
  let c := fun α ↦ (A α + 1) * 6 ^ p α
  have hc : ∀ α, 0 ≤ c α := fun α ↦ mul_nonneg
    (add_nonneg (hA α) zero_le_one) (by positivity)
  refine ⟨γ / 12, Real.exp 1, u, fun _ ↦ 1, c, by positivity,
    Real.one_le_exp_iff.mpr zero_le_one, hu, hc, ?_⟩
  intro n _ αs δ hδ hδu
  let β := twoLoopBetaSchedule G L b e
  let ψ := idcRawField L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p
  let laws := idcRawField_laws L F' ℓ M₁ b e K (freeBaseRenorm4D L F' M₁ b e K T) p
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  choose D hD htest using fun i : Fin n ↦
    h (αs i) (by positivity : 0 < δ / 4) (by linarith)
  have hall := Filter.eventually_all.mpr fun i : Fin n ↦
    annulus_tail hs hℓ (K := K) β (ψ (αs i)) (fun m ↦ (laws (αs i) m).1)
      (fun m ↦ (laws (αs i) m).2.1)
      (fun {_} hq ↦ idcRawField_subExp_of_polyBoundedMultipliers L F' hℓ M₁ b e K T
        hZ hpoly p (αs i) hq) (p (αs i)) (hA (αs i)) hγ hδ (hD i) (htest i)
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ ↦ hD i), ?_⟩
  filter_upwards [hall] with m hm σ _
  let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
  let bad := fun i ↦ largeAnnulus F.wilsonPlaq (β m) (ψ (αs i) m) R
    (c (αs i) * ((R : ℝ)⁻¹) ^ p (αs i)) (σ i)
  have hb : ∀ i, MeasurableSet (bad i) := fun i ↦
    large_measurable hs (β m) (laws (αs i) m).1 R _ (σ i)
  let E := (⋃ i, bad i)ᶜ
  have hE : MeasurableSet E := (MeasurableSet.iUnion hb).compl
  refine ⟨E, fun _ _ ↦ 1, hE, fun _ _ _ ↦ zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro i U hU
    rw [one_pow, mul_one]
    exact le_of_not_gt fun hx ↦ hU (mem_iUnion.mpr ⟨i, hx⟩)
  · exact restricted_integrable hs (β m) hE continuous_const
  · refine (restrict_total hs (β m) hE continuous_const
      (fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs]
    simp [← Real.exp_nat_mul]
  · change mass F.wilsonPlaq (β m) Eᶜ ≤ _
    unfold E
    rw [compl_compl, Finset.sum_mul]
    exact (mass_iUnion_le hs (β m) bad hb).trans (Finset.sum_le_sum fun i _ ↦ hm i (σ i))

end
end Aperanton.WilsonExteriorTower

namespace Aperanton.WilsonExteriorTower
noncomputable section
open Aperanton.EndTheoremOfSU2OnTheTargetWithTiedRows4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TunedTowerWithLoopSubtractions4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)
open Aperanton.AlignedRows4D
open Aperanton.ScalarLoopRows4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.OffDiagSchwingerCompactness4D (offDiagShell4D)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open scoped Real
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D
open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.ChannelFamiliesFromLatticeOverlaps4D
open Aperanton.FamiliesOfRows4D
open Aperanton.IndependentScalarStates4D
open Aperanton.EndTheoremWithTheTowerHypothesisAtTheReducedSurface4D
open Aperanton.FloorsOnEveryBaseTowerWithAFreeOffDiagonalFactor4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_at_carrier_of_carry)
open Aperanton.CurvatureRowsWithFurtherMixing4D
open Aperanton.EndTheoremWithTheRowsOfTheTargetInSight4D (complete_with_rows_of_cold_schedule)
open Aperanton.RowsTiedToTheirOwnTerms4D
  (RowsTied FaithfulRowsTied ClayYangMillsForGroupWithTiedRows4D faithfulRowsTied_of_rowsTied)
open Aperanton.RowsOfTheTowerOfSU2KeepTheirOwnTerms4D
  (KeepsOwnTerms tower_words_kept tower_loops_kept centredRows centredRows_polyBounded
    keepsOwnTerms_centredRows)

open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.WilsonLogarithmicTests
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (StressExcessSmearedAxisSteps)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)

/-- The SU(2) conclusion with tied rows, now through the ordinary
one-origin tests on the chosen tower. This uses the same row choices,
pair floors and reconstruction as the end theorem with further mixing. -/
theorem su2_tiedRows_of_one_exterior_test
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (hcell : DyadicCellTest F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (hmid : Midpoint F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (hpair : TwoPointStepsBeyondReach F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (haxis : StressExcessSmearedAxisSteps F₂ hℓ M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (hz_lo : 0 < z_lo) (hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (hRk : KeepsOwnTerms R ℓ_conf M K)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T : CurvatureRenormTower4D,
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        OneExteriorTest (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv) →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign higherEquiv.toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
        ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨hb', hlo', hzero, _⟩ := id hcs
  have hpositive : ∀ m, 0 < faithfulTwoLoopBetaSchedule F₂ b e m := by
    rw [su2_faithfulTwoLoopBetaSchedule_eq b e]
    exact fun m ↦ su2_twoLoopBetaSchedule_pos hcs m
  have h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    cover_of_tests F₂ hℓ M K _ hpositive hcell hmid hpair haxis
  have h2A₀ : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (faithfulTwoLoopBetaSchedule F₂ b e) :=
    su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop
      L₂ F₂ (su2_carrier_wilsonPlaq su2_carrier_faithful)
      (su2_carrier_cR su2_carrier_faithful) simpleLieDim_su2 hℓ K hb' hlo' hzero
      (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
        (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
  have h2A' : CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) :=
    (congrArg (CoverAnnulusOrdersLayer2AHyp L₂ F₂ ℓ_conf M K)
      (su2_faithfulTwoLoopBetaSchedule_eq b e)).mp h2A₀
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  obtain ⟨cw, cl, hcw, hcl, hst⟩ :=
    su2_states_of_furtherMixing hℓ hcs K h2A' z_diag z_off z_tr R hzd_pos hzo_pos
  refine ⟨cw, cl, hcw, hcl, ?_⟩
  intro T hT htest hcurv hrot hward hcharge hexp
  obtain ⟨hwords, hloops, hfam⟩ := hst T ζs ζp ζT ζW hW X hT p_uv
  have hlim : EveryLimitConjunctsAtSignsHyp L₂ F₂ ℓ_conf M b e K T
      (kroneckerThetaSign higherEquiv.toEmbedding) := by
    intro C₀ hC₀
    exact everyLimitConjuncts_of_lattice_overlaps L₂ F₂ F₂ rfl hℓ M b e K T p_uv
      (kroneckerThetaSign higherEquiv.toEmbedding) hwords hloops hfam hcharge hC₀
  obtain ⟨B0, B1, k0, k1, hfl⟩ := su2_fourKindRows_floors_of_carries_on_base_offDiag L₂ F₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M b e ζs ζp ζT ζW z_off K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hW hz_lo hzo_lo (fun _ ↦ rfl) (fun _ ↦ rfl)
    p_uv hp0 hp1 (by norm_num) (by norm_num) c0 c1
  obtain ⟨hq0, hq1, hf0, hf1⟩ := hfl
  obtain ⟨Bw, kw, hkw, hfw⟩ := su2_curvDiff_floor_at_carrier_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e)
    ζW hW (by norm_num) c2
  obtain ⟨hqw, hflw⟩ := fourKindTower_curvDiff_floor_at_exponents F₂ L₂ F₂ rfl hℓ hkw M b e
    (twoLoopBetaSchedule SU2Group L₂ b e) K
    (su2ScalarTower hℓ hcs z_diag z_off z_tr (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos)
    ζs ζp ζT ζW hW (kroneckerThetaSign nonTagBijectiveEmbed)
    kroneckerThetaSign_nonTag_curvQuad_0123 Bw hfw p_uv
  have hg0 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D .pseudoscalar0mp)
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D .pseudoscalar0mp)) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      not_isCurvatureChannel_pseudoscalar m
    rw [hT, h3]
    exact ⟨B0.R, B0.t₀, _, B0.f, B0.hR, B0.ht₀, hq0, B0.hf_bdd, B0.hf_pos, hf0⟩
  have hg1 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.stress2pp 0 1))
      (scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.stress2pp 0 1))) := by
    have h3 := funext fun m ↦ scaledChannel_off_curvature L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X p_uv
      (not_isCurvatureChannel_stress 0 1) m
    rw [hT, h3]
    exact ⟨B1.R, B1.t₀, _, B1.f, B1.hR, B1.ht₀, hq1, B1.hf_bdd, B1.hf_pos, hf1⟩
  have hg2 : ReflectedPairFloorHyp L₂ F₂ ℓ_conf M b e K (tagThetaSign4D (.curvQuad 0 1 2 3))
      (fun m x U ↦
        scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv (embedTag4D (.curvQuad 0 1 2 3)) m x U -
          scaledChannel L₂ F₂ F₂ ℓ_conf M b e K T p_uv
            (embedTag4D (.curvQuad 0 2 3 1)) m x U) := by
    have h3 := fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 1) (k := 2) (l := 3) (by unfold FourDifferent; decide) m
    have h4 := fun m ↦ scaledChannel_fourDifferent L₂ F₂ ℓ_conf M b e K F₂
      (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
        (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) hX0 p_uv
      (i := 0) (j := 2) (k := 3) (l := 1) (by unfold FourDifferent; decide) m
    rw [hT]
    simp only [h3, h4]
    exact ⟨Bw.R, Bw.t₀, _, Bw.f, Bw.hR, Bw.ht₀, hqw, Bw.hf_bdd, Bw.hf_pos, hflw⟩
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  have hA1 : ∀ m : ℕ, 1 ≤ twoLoopSpacing ℓ_conf M 0 * (twoLoopSpacing ℓ_conf M m)⁻¹ :=
    fun m ↦ by
      rw [← div_eq_mul_inv, le_div_iff₀ (ha m), one_mul]
      exact twoLoopSpacing_le_first hℓ M m
  have hR' := polyBounded_withLap hℓ M hR hlow hcw hcl
  have hβ := fun m ↦ su2_twoLoopBetaSchedule_pos hcs m
  obtain ⟨hbase, -, -, -⟩ := tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0
    L₂ F₂ hℓ M K (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr
    (R.withLap ℓ_conf M cw cl).polySub hβ hzd_pos hzo_pos hZ_tr
    (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly hR'.polySub_le
  have hpT := polyBounded_scalarRows (β_G := twoLoopBetaSchedule SU2Group L₂ b e)
    (z_diag := z_diag) (z_off := z_off) (z_tr := z_tr)
    (ha_pos := ha) (hβ_pos := hβ) (hzd_pos := hzd_pos) (hzo_pos := hzo_pos)
    hbase hR' (ha 0).le hA1
  have hZT : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) := by
    rw [hT]
    exact hZ_tr
  have hP : HasPolyBoundedRenormMultipliers4D
      (su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1)
      su2IsCompactConnectedSimpleLieGroup.repDim su2IsCompactConnectedSimpleLieGroup.repDim
      (twoLoopSpacing ℓ_conf M) T := by
    rw [hT]
    exact polyBounded_withFurtherMixing ha (twoLoopSpacing_le_first hℓ M)
      (polyBounded_fourKindRowsOn hℓ M hpT ζs ζp ζT ζW hW hgrow) hX
  obtain ⟨hG, Q, ν, -, hrows, -⟩ := complete_with_rows_of_cold_schedule L₂
    su2_carrier_faithful hℓ hcs K hK h2A₀ F₂
    (reducedTowerBoundsOfTower_of_furtherMixing L₂ F₂ hℓ M b e K F₂ rfl rfl hz_ne _ hKtop
      (twoLoopBetaSchedule SU2Group L₂ b e) z_diag z_off z_tr (R.withLap ℓ_conf M cw cl)
      (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hzo_pos hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hzo_poly
      hR' ζs ζp ζT ζW hW hgrow X hX higherRank higherEquiv
      hsw hsl haux p_uv hpl T hT
      (tower_of_exterior L₂ F₂ F₂ hℓ M b e K T p_uv hZT hP htest)
      hcurv hrot hward hg0 hg1 hg2 hlim hexp)
  have hQ : RowsTied Q.jw1_local_poly := by
    refine rowsTied_of_rowsOfTheTower hrows ?_ ?_
    · rw [hT]
      exact tower_words_kept hℓ hRk hcw
    · rw [hT]
      exact tower_loops_kept hℓ hRk hcl
  exact ⟨hG, ⟨Q, hQ⟩, clayComplete_to_faithful L₂ su2_carrier_faithful Q,
    faithfulRowsTied_of_rowsTied L₂ su2_carrier_faithful Q hQ⟩

open Aperanton.SignedWilsonSchedule4D (side start target twistCap base)
open Aperanton.OccupiedStrip4D (A)
open Aperanton.DirectionalWilsonContact4D (Joint)

/-- At a fixed dyadic base the signed contact is needed just where
the winding-class cap leaves room to reach the top of the strip. -/
def RemainingContacts (j : ℕ) : Prop :=
  ∀ i t, t ∈ Set.Icc (start i) (target i) →
    A (side j i) t ∈ Set.Icc (0.035 : ℝ) 0.10 →
    0.09 < twistCap (side j i) t + 0.350001 * (target i - t) →
      Joint (side j i) t 0.01875

theorem fixed_schedule {j : ℕ} (h : RemainingContacts j) :
    ColdSchedule F₂ (4 * base j) (2 * Aperanton.SignedWilsonSchedule4D.c) (fun _ ↦ 0) :=
  Aperanton.SignedWilsonSchedule4D.cold_schedule
    (Aperanton.SignedWilsonSchedule4D.exchange_of_twist_or_contact h)

/-- Specialization to the unshifted signed schedule. No cold orbit
or cold schedule is assumed. The remaining contact comparison and
the field and continuum hypotheses below are still needed. -/
theorem su2_tiedRows_at_remaining_contacts
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    {j : ℕ} (hj : RemainingContacts j) :
    let M := 4 * base j
    let b := 2 * Aperanton.SignedWilsonSchedule4D.c
    let e := fun _ : ℕ ↦ (0 : ℝ)
    let hcs := fixed_schedule hj
    ∀ (K : ℕ → ℕ) (_hK : ∀ m : ℕ, m ≤ K m)
    (_hcell : DyadicCellTest F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (_hmid : Midpoint F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (_hpair : TwoPointStepsBeyondReach F₂ ℓ_conf M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (_haxis : StressExcessSmearedAxisSteps F₂ hℓ M K (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_off z_tr : ℕ → ℝ) (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    {z_lo : ℝ} (_hz_lo : 0 < z_lo) (_hzo_lo : ∀ m : ℕ, z_lo ≤ z_off m)
    (_hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (_hzd_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_diag m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (_hzo_poly : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      |z_off m| ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (R : RowData)
    (_hR : R.PolyBounded (twoLoopSpacing ℓ_conf M)
      su2IsCompactConnectedSimpleLieGroup.repDim)
    (_hlow : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (R.loopFactor p m)⁻¹ ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (_hRk : KeepsOwnTerms R ℓ_conf M K)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (_hsw : ∀ w : DisplacedPlaqMonomial4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedPoly4D w) = 1)
    (_hsl : ∀ p : ClosedLoopPoly4D,
      kroneckerThetaSign higherEquiv.toEmbedding (embedLoopPoly4D p) = 1)
    (_haux : AuxReflectionLaw (FaithfulGaugeCarrier.rep F₂)
      (kroneckerThetaSign higherEquiv.toEmbedding) R)
    (ζs ζp ζT ζW : ℕ → ℝ) (hW : ∀ m : ℕ, 0 < ζW m)
    (_hgrow : ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      fourKindGrowth ζs ζp ζT ζW m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (_hX0 : ∀ i j k l : Fin 4, FourDifferent i j k l → ∀ (m : ℕ) (a b c d' : Fin 4),
      X i j k l m a b c d' = 0)
    (_hX : ∀ i j k l : Fin 4, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4, |X i j k l m a b c d'|) ≤
        C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q)
    (p_uv : FullChannelIdx4D → ℕ) (_hp0 : p_uv (embedTag4D .pseudoscalar0mp) = 4)
    (_hp1 : p_uv (embedTag4D (.stress2pp 0 1)) = 4) {c_p_uv : ℕ}
    (_hpl : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (_h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (_h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (_h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)),
    ∃ (cw : DisplacedPlaqMonomial4D → ℕ → ℝ) (cl : ClosedLoopPoly4D → ℕ → ℝ),
      (∀ w m, cw w m = 0 ∨ cw w m = 1) ∧ (∀ p m, cl p m = 0 ∨ cl p m = 1) ∧
      ∀ T : CurvatureRenormTower4D,
        T = withFurtherMixing (fourKindRowsOn (su2ScalarTower hℓ hcs z_diag z_off z_tr
          (R.withLap ℓ_conf M cw cl) hzd_pos hzo_pos) hℓ M ζs ζp ζT ζW hW) X →
        OneExteriorTest (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
          (twoLoopBetaSchedule SU2Group L₂ b e) p_uv
          (idcRawField L₂ F₂ ℓ_conf M b e K (freeBaseRenorm4D L₂ F₂ M b e K T) p_uv) →
        ReflectionAtCurvatureChannelsHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv
          (kroneckerThetaSign higherEquiv.toEmbedding) →
        RotationConjunctAtRanksHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv higherRank higherEquiv →
        WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K T →
        ChargeRelationAtSignsHyp L₂ F₂ ℓ_conf M b e K T
          (kroneckerThetaSign (higherEquiv).toEmbedding) →
        ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K T p_uv →
        Nonempty (GroundedYangMills4D SU2Group L₂) ∧
        ClayYangMillsForGroupWithTiedRows4D SU2Group L₂ ∧
        ∃ QF : ClayCompleteFaithfulYangMills4D SU2Group F₂, FaithfulRowsTied QF := by
  exact su2_tiedRows_of_one_exterior_test hℓ hz_ne (fixed_schedule hj)

end
end Aperanton.WilsonExteriorTower
