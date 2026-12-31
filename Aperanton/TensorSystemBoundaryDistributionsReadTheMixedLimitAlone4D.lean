/-
  Aperanton.TensorSystemBoundaryDistributionsReadTheMixedLimitAlone4D
  Two tensor systems over the same mixed Schwinger functionals have the same forward-tube kernel on
  the tube and the same boundary distributions, so every property of those distributions that
  clause 43 of S7 asks for every system is one statement about the mixed limit; a tool under S7,
  proving no clause of it.
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.MultiChannelContinuumDischarges4D

set_option linter.style.header false

/-
  Aperanton.TensorSystemBoundaryDistributionsReadTheMixedLimitAlone4D
  Two tensor systems over the same mixed Schwinger functionals have the same forward-tube
  kernel on the forward tube and the same boundary distributions. FROM no hypothesis on
  Wilson's weight; a tool of the reconstruction layer.
-/

/-!
The boundary distributions of a tensor system read the mixed limit alone.

WHAT IT BINDS. The forward-tube kernel `mcSystemTubeKernel` of a system
`MCTensorSO4System S S_mix θ_sign`, its Wick bridge `mcSystemTubeKernel_bridge`, the boundary
value `boundedImBoundaryWightman` of a tube function, the pairing `tubePairing`, and the family
`boundaryDistOfTubeMixed` from which clause 43 of the seventh statement builds its states.

WHAT IT PROVES. `TSB1`: a regularised Minkowski point lies in the forward tube. `TSB2`: the
boundary value of a tube function reads its values on the forward tube only. `TSB3`: two
functions holomorphic on the forward tube with the same Wick pairings agree on the tube.
`TSB4`: two systems over one `S_mix` have the same kernel on the tube and the same boundary
distributions. `TSB5`: every property of the boundary distributions holds for one system
exactly when it holds for the other.

ITS STRENGTH. No statement takes a hypothesis on Wilson's weight or on a lattice limit. It
proves no clause of the seventh statement; it shows that the block asked of every system
over a mixed limit is one statement about the mixed limit.

THE DOMAIN. Every family `S`, `S_mix`, `θ_sign`, every pair of systems over it and every
time-reflection law `hTimeRefl`.
-/

namespace Aperanton.TensorSystemBoundaryDistributionsReadTheMixedLimitAlone4D

/-- **`TSB1` (`minkowskiTubeDiff_mem_forwardTubeSet`).** A regularised Minkowski point lies in
    the forward tube, for `η` in the forward cone and `ε > 0`. -/
theorem minkowskiTubeDiff_mem_forwardTubeSet (m : ℕ)
    {η : Aperanton.ClayYangMillsDefs.Spacetime4}
    (hη : η ∈ Aperanton.ClayMillenniumSpec4D.ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    (x : Aperanton.ClayYangMillsDefs.SpacetimeN (m + 1)) :
    Aperanton.ClayMillenniumSpec4D.minkowskiTubeDiff m η ε x ∈
      Aperanton.LorentzForwardTube4D.ForwardTubeSet m := by
  intro j
  have him : Aperanton.ClayMillenniumSpec4D.imVec4
      (Aperanton.ClayMillenniumSpec4D.minkowskiTubeDiff m η ε x j) = ε • η := by
    ext α
    dsimp [Aperanton.ClayMillenniumSpec4D.imVec4,
      Aperanton.ClayMillenniumSpec4D.minkowskiTubeDiff]
    simp [Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [him]
  refine ⟨mul_pos hε hη.1, ?_⟩
  have hsq : Aperanton.ClayYangMillsDefs.minkowskiSq4 (ε • η) =
      ε ^ 2 * Aperanton.ClayYangMillsDefs.minkowskiSq4 η := by
    unfold Aperanton.ClayYangMillsDefs.minkowskiSq4
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsq]
  exact mul_pos (pow_pos hε 2) hη.2

/-- **`TSB2` (`boundedImBoundaryWightman_congr_of_eqOn`).** THE BOUNDARY VALUE READS THE TUBE
    ONLY: two tube functions that agree on the forward tube have the same boundary value. -/
theorem boundedImBoundaryWightman_congr_of_eqOn {m : ℕ}
    {T₁ T₂ : (Fin m → Fin 4 → ℂ) → ℂ}
    (h₁ : DifferentiableOn ℂ T₁ (Aperanton.LorentzForwardTube4D.ForwardTubeSet m))
    (h₂ : DifferentiableOn ℂ T₂ (Aperanton.LorentzForwardTube4D.ForwardTubeSet m))
    (p₁ : Aperanton.OffDiagTubePolyBoundAndLocality4D.HasBoundedImTubePolyBound m T₁)
    (p₂ : Aperanton.OffDiagTubePolyBoundAndLocality4D.HasBoundedImTubePolyBound m T₂)
    (heq : ∀ ζ ∈ Aperanton.LorentzForwardTube4D.ForwardTubeSet m, T₁ ζ = T₂ ζ)
    {η : Aperanton.ClayYangMillsDefs.Spacetime4}
    (hη : η ∈ Aperanton.ClayMillenniumSpec4D.ForwardCone4D) :
    Aperanton.OffDiagTubePolyBoundAndLocality4D.boundedImBoundaryWightman T₁ h₁ p₁ η hη =
      Aperanton.OffDiagTubePolyBoundAndLocality4D.boundedImBoundaryWightman T₂ h₂ p₂ η hη := by
  refine DFunLike.ext _ _ fun F ↦ ?_
  refine tendsto_nhds_unique
    (Aperanton.OffDiagTubePolyBoundAndLocality4D.tendsto_boundedIm_boundary T₁ h₁ p₁ η hη F) ?_
  refine (Aperanton.OffDiagTubePolyBoundAndLocality4D.tendsto_boundedIm_boundary
    T₂ h₂ p₂ η hη F).congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
  change Aperanton.OSWightmanBoundaryAndLocality4D.tubePairing m T₂ η ε F =
    Aperanton.OSWightmanBoundaryAndLocality4D.tubePairing m T₁ η ε F
  unfold Aperanton.OSWightmanBoundaryAndLocality4D.tubePairing
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact congrArg (fun t ↦ F x * t)
    (heq _ (minkowskiTubeDiff_mem_forwardTubeSet m hη (Set.mem_Ioi.mp hε) x)).symm

/-- **`TSB3` (`tubeFn_eqOn_of_same_wick_pairings`).** Two functions holomorphic on the forward
    tube whose Wick pairings against every time-ordered off-diagonal test function coincide
    agree on the whole forward tube. -/
theorem tubeFn_eqOn_of_same_wick_pairings {m : ℕ}
    {T₁ T₂ : (Fin m → Fin 4 → ℂ) → ℂ}
    (h₁ : DifferentiableOn ℂ T₁ (Aperanton.LorentzForwardTube4D.ForwardTubeSet m))
    (h₂ : DifferentiableOn ℂ T₂ (Aperanton.LorentzForwardTube4D.ForwardTubeSet m))
    (hb : ∀ (F : Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : Aperanton.ClayYangMillsDefs.SpacetimeN (m + 1), F.1 x ≠ 0 →
        ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∫ x : Aperanton.ClayYangMillsDefs.SpacetimeN (m + 1),
          F.1 x * T₁ (Aperanton.ClayMillenniumSpec4D.wickDiff m x)) =
        ∫ x : Aperanton.ClayYangMillsDefs.SpacetimeN (m + 1),
          F.1 x * T₂ (Aperanton.ClayMillenniumSpec4D.wickDiff m x)) :
    ∀ ζ ∈ Aperanton.LorentzForwardTube4D.ForwardTubeSet m, T₁ ζ = T₂ ζ := by
  intro ζ hζ
  refine sub_eq_zero.mp ?_
  refine
    Aperanton.MultiChannelContinuumDischarges4D.eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero
      (H := fun z ↦ T₁ z - T₂ z) (h₁.sub h₂) ?_ ζ hζ
  intro F τ₀ hτ₀ hgap
  have hi₁ := Aperanton.MultiChannelGlaserBoostAndOPE4D.integrable_offDiag_mul_wick_of_gap
    h₁ F hτ₀ hgap
  have hi₂ := Aperanton.MultiChannelGlaserBoostAndOPE4D.integrable_offDiag_mul_wick_of_gap
    h₂ F hτ₀ hgap
  have hsplit :
      (∫ x : Aperanton.ClayYangMillsDefs.SpacetimeN (m + 1),
        F.1 x * (T₁ (Aperanton.ClayMillenniumSpec4D.wickDiff m x) -
          T₂ (Aperanton.ClayMillenniumSpec4D.wickDiff m x))) =
      ∫ x : Aperanton.ClayYangMillsDefs.SpacetimeN (m + 1),
        (F.1 x * T₁ (Aperanton.ClayMillenniumSpec4D.wickDiff m x) -
          F.1 x * T₂ (Aperanton.ClayMillenniumSpec4D.wickDiff m x)) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_sub _ _ _)
  exact (hsplit.trans (MeasureTheory.integral_sub hi₁ hi₂)).trans
    (sub_eq_zero.mpr (hb F fun x hx j ↦ lt_of_lt_of_le hτ₀ (hgap x hx j)))

/-- **`TSB4` (`mcSystemTubeKernel_eqOn_forwardTubeSet`).** TWO SYSTEMS OVER ONE MIXED LIMIT
    HAVE ONE KERNEL ON THE TUBE: the Wick bridge of each system reads `S_mix` and the phases
    alone, so the two kernels have the same Wick pairings. -/
theorem mcSystemTubeKernel_eqOn_forwardTubeSet
    {S : ∀ n : ℕ, Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D) →
      Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D → ℝ}
    (sys₁ sys₂ : Aperanton.MultiChannelGlaserBoostAndOPE4D.MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ)
      (αs : Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D)
      (F : Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n),
      S_mix n αs (Aperanton.ClayMillenniumSpec4D.offDiagO4N n
          Aperanton.LatticeGaugeModel4D.thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (m : ℕ) (αs : Fin (m + 1) → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D) :
    ∀ ζ ∈ Aperanton.LorentzForwardTube4D.ForwardTubeSet m,
      Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel sys₁ hTimeRefl m αs ζ =
        Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel sys₂ hTimeRefl m αs ζ :=
  tubeFn_eqOn_of_same_wick_pairings
    (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
      sys₁ hTimeRefl m αs)
    (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
      sys₂ hTimeRefl m αs)
    fun F hord ↦
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_bridge
        sys₁ hTimeRefl m αs F hord).symm.trans
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_bridge
        sys₂ hTimeRefl m αs F hord)

/-- **`TSB4` (`boundaryDistOfTubeMixed_mcSystemTubeKernel_eq`).** TWO SYSTEMS OVER ONE MIXED
    LIMIT HAVE THE SAME BOUNDARY DISTRIBUTIONS, at every arity and every tuple of channels. -/
theorem boundaryDistOfTubeMixed_mcSystemTubeKernel_eq
    {S : ∀ n : ℕ, Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D) →
      Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D → ℝ}
    (sys₁ sys₂ : Aperanton.MultiChannelGlaserBoostAndOPE4D.MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ)
      (αs : Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D)
      (F : Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n),
      S_mix n αs (Aperanton.ClayMillenniumSpec4D.offDiagO4N n
          Aperanton.LatticeGaugeModel4D.thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    Aperanton.MultiChannelWightmanAndEMT4D.boundaryDistOfTubeMixed
        (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel sys₁ hTimeRefl)
        (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
          sys₁ hTimeRefl)
        (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
          sys₁ hTimeRefl) =
      Aperanton.MultiChannelWightmanAndEMT4D.boundaryDistOfTubeMixed
        (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel sys₂ hTimeRefl)
        (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
          sys₂ hTimeRefl)
        (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
          sys₂ hTimeRefl) := by
  funext n αs
  rcases n with _ | m
  · rfl
  · exact boundedImBoundaryWightman_congr_of_eqOn
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
        sys₁ hTimeRefl m αs)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
        sys₂ hTimeRefl m αs)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
        sys₁ hTimeRefl m αs)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
        sys₂ hTimeRefl m αs)
      (mcSystemTubeKernel_eqOn_forwardTubeSet sys₁ sys₂ hTimeRefl m αs)
      Aperanton.OffDiagTubePolyBoundAndLocality4D.timeAxisEta_mem_forwardCone4D

/-- **`TSB5` (`property_of_boundaryDist_iff`).** EVERY PROPERTY OF THE BOUNDARY DISTRIBUTIONS
    IS A PROPERTY OF THE MIXED LIMIT: a property `Q` of the family, read with any proof of a
    side condition `PD` on it, holds for one system exactly when it holds for the other. -/
theorem property_of_boundaryDist_iff
    {S : ∀ n : ℕ, Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D) →
      Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D → ℝ}
    (sys₁ sys₂ : Aperanton.MultiChannelGlaserBoostAndOPE4D.MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ)
      (αs : Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D)
      (F : Aperanton.ClayMillenniumSpec4D.OffDiagSchwartzSubmodule n),
      S_mix n αs (Aperanton.ClayMillenniumSpec4D.offDiagO4N n
          Aperanton.LatticeGaugeModel4D.thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    {PD : (∀ n : ℕ, (Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D) →
      TemperedDistribution (Aperanton.ClayYangMillsDefs.SpacetimeN n) ℂ) → Prop}
    (Q : ∀ W : (∀ n : ℕ, (Fin n → Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D) →
      TemperedDistribution (Aperanton.ClayYangMillsDefs.SpacetimeN n) ℂ), PD W → Prop)
    (hp₁ : PD (Aperanton.MultiChannelWightmanAndEMT4D.boundaryDistOfTubeMixed
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel sys₁ hTimeRefl)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
        sys₁ hTimeRefl)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
        sys₁ hTimeRefl)))
    (hp₂ : PD (Aperanton.MultiChannelWightmanAndEMT4D.boundaryDistOfTubeMixed
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel sys₂ hTimeRefl)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_differentiableOn
        sys₂ hTimeRefl)
      (Aperanton.MultiChannelGlaserBoostAndOPE4D.mcSystemTubeKernel_hasBoundedImTubePolyBound
        sys₂ hTimeRefl))) :
    Q _ hp₁ ↔ Q _ hp₂ := by
  have hW := boundaryDistOfTubeMixed_mcSystemTubeKernel_eq sys₁ sys₂ hTimeRefl
  revert hp₁ hp₂
  rw [hW]
  intro hp₁ hp₂
  exact Iff.rfl

end Aperanton.TensorSystemBoundaryDistributionsReadTheMixedLimitAlone4D
