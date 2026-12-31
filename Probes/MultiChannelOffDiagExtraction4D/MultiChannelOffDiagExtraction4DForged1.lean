import Aperanton.MultiChannelOffDiagExtraction4D

/-
  Negative control G1 for `Aperanton.MultiChannelOffDiagExtraction4D`:
  `exists_subseq_mixed_offDiag_limit` handed a shell bound `hM_bad` proved for bent bare coupling
  `β_lat m + 1` on `latticeMixedSiteCorr` / `ymExpect4D` where `β_lat m` is required for
  `latticeMixedSchwinger` (must fail with exact 1 `Application type mismatch`).
-/

section Forged1Control

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelOffDiagExtraction4D

theorem forged_mc_os_g1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type} [Countable ι]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (φ_m : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (α : ι) (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_m α m x))
    (hcov : ∀ (α : ι) (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_m α m (x + v) (shiftConfig v U) = φ_m α m x U)
    (M_shell : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ)
    (hM_bad : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m + 1) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_m (αs i) m) y| ≤ M_shell n αs δ) :
    ∃ ν : ℕ → ℕ, StrictMono ν := by
  obtain ⟨ν, hν, -⟩ :=
    exists_subseq_mixed_offDiag_limit N_lat a_lat β_lat ha_pos ha_zero hIR hs
      φ_m hcont hcov M_shell hM_bad
  exact ⟨ν, hν⟩

end Forged1Control
