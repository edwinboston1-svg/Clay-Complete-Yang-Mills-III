import Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D

/- PROBE 1 (the claim of the control is false). The reference pickup of the constant function 1
   is 1; so with `F = 1` and `B = 1`, which meet the hypotheses of `abs_oneRungRefPickup_le`,
   the absolute value of the pickup is not at most `B - 1 = 0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) :
    oneRungRefPickup G hNf s a β Λ (fun _ ↦ (1 : ℝ)) Vc = 1 :=
  stepSetCondExpect_const G hs a β (regNonTreeLinkSet hNf Λ) 1 Vc (canonicalFineField hNf Vc)

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (Λ : Finset (Site4D Nc)) (Vc : Link4D Nc → G) :
    ¬ (|oneRungRefPickup G hNf s a β Λ (fun _ ↦ (1 : ℝ)) Vc| ≤ 1 - 1) := by
  have h : oneRungRefPickup G hNf s a β Λ (fun _ ↦ (1 : ℝ)) Vc = 1 :=
    stepSetCondExpect_const G hs a β (regNonTreeLinkSet hNf Λ) 1 Vc
      (canonicalFineField hNf Vc)
  rw [h, abs_one]
  norm_num

/- PROBE 2 (the covariance at a gauge-invariant function). For `F` invariant under the gauge
   function `g`, the one-rung mean at the transformed pair of fields is the mean at the pair. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (F : (Link4D Nf → G) → ℝ)
    (g : Site4D Nf → G) (hF : ∀ U' : Link4D Nf → G, F (gaugeTransform4D g U') = F U')
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F
        (gaugeTransform4D (coarseGaugeOf (Nc := Nc) g) Vc) (gaugeTransform4D g U) =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U := by
  rw [stepSetCondExpect_gaugeTransform G hNf hs hs_conj a β S F g Vc U]
  have hFe : (fun U' : Link4D Nf → G ↦ F (gaugeTransform4D g U')) = F := funext hF
  rw [hFe]

/- PROBE 3 (degenerate instances of the pickup's two rules). A constant function is invariant
   under every gauge function and reads no link: its pickup is unchanged by a coarse gauge
   transformation and by a change of the coarse field off the 2-collar. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β c : ℝ)
    (Λ : Finset (Site4D Nc)) (g_c : Site4D Nc → G) (Vc : Link4D Nc → G) :
    oneRungRefPickup G hNf s a β Λ (fun _ ↦ c) (gaugeTransform4D g_c Vc) =
      oneRungRefPickup G hNf s a β Λ (fun _ ↦ c) Vc :=
  oneRungRefPickup_gaugeTransform G hNf hs hs_conj a β Λ g_c (fun _ ↦ rfl) Vc

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s) (a β c : ℝ)
    (Λ : Finset (Site4D Nc)) {Vc Vc' : Link4D Nc → G}
    (hV : ∀ ℓ : Link4D Nc, ℓ.1 ∈ regCollarBlocks Nc 2 Λ → Vc ℓ = Vc' ℓ) :
    oneRungRefPickup G hNf s a β Λ (fun _ ↦ c) Vc =
      oneRungRefPickup G hNf s a β Λ (fun _ ↦ c) Vc' :=
  oneRungRefPickup_congr_coarse G hNf hs a β Λ (fun _ _ _ ↦ rfl) hV

/- PROBE 4 (the regional density of the empty region). The empty region has no active coarse
   link and no collar plaquette: its regional density is 1 at every pair of fields. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ) (a β : ℝ)
    (Vc : Link4D Nc → G) (W : Link4D Nf → G) :
    regionalStepDensity G hNf s a β (∅ : Finset (Site4D Nc)) Vc W = 1 := by
  have hA : regActiveCoarseLinks Nc (∅ : Finset (Site4D Nc)) = ∅ := by
    unfold regActiveCoarseLinks
    refine Finset.filter_eq_empty_iff.mpr fun ℓ _ h ↦ ?_
    rcases h with h | h
    · exact Finset.notMem_empty _ h
    · exact Finset.notMem_empty _ h
  have hB : regCollarBlocks Nc 1 (∅ : Finset (Site4D Nc)) = ∅ := by
    unfold regCollarBlocks
    refine Finset.filter_eq_empty_iff.mpr fun z _ h ↦ ?_
    obtain ⟨z₀, hz₀, _⟩ := h
    exact Finset.notMem_empty _ hz₀
  have hT : regCollarPlaquettes hNf (∅ : Finset (Site4D Nc)) = ∅ := by
    unfold regCollarPlaquettes
    rw [hB]
    exact Finset.filter_eq_empty_iff.mpr fun p _ h ↦ Finset.notMem_empty _ h
  unfold regionalStepDensity
  rw [hA, hT, Finset.prod_empty, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]

/- PROBE 5 (the gauge action on the links of a set, at the unit gauge function). -/
example {G : Type*} [Group G] {N : Fin 4 → ℕ} (S : Link4D N → Prop) (u : Subtype S → G) :
    subLinkGauge S (1 : Site4D N → G) u = u := by
  funext e
  simp [subLinkGauge]
