import Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D

/- PROBE 1 (the degenerate instance: the empty pocket). The empty pocket is `K`-connected with
   nothing asked, and its closed pocket event is the whole space: no cell is in it and no cell
   is within `K` of one of its cells. -/
example {Nc : Fin 4 → ℕ} (K : ℕ) : IsStepConnected4D K (∅ : Finset (Site4D Nc)) :=
  fun x hx ↦ absurd hx (Finset.notMem_empty x)

example {Ω : Type*} {Nc : Fin 4 → ℕ} (bad : Site4D Nc → Set Ω) (K : ℕ) (ω : Ω) :
    ω ∈ closedBadPocketEvent bad K (∅ : Finset (Site4D Nc)) := by
  change (∀ z ∈ (∅ : Finset (Site4D Nc)), ω ∈ bad z) ∧
    ∀ w : Site4D Nc, w ∉ (∅ : Finset (Site4D Nc)) →
      (∃ p ∈ (∅ : Finset (Site4D Nc)), siteInfDist p w ≤ K) → ω ∉ bad w
  refine ⟨fun z hz ↦ absurd hz (Finset.notMem_empty z), fun w _ h ↦ ?_⟩
  obtain ⟨p, hp, _⟩ := h
  exact absurd hp (Finset.notMem_empty p)

/- PROBE 2 (a pocket of one cell grows by a cell within `K`). The pocket `{p}` is
   `K`-connected (the walk `[p]`), and `{z, p}` is `K`-connected when `z` is within `K` of
   `p`. -/
example {Nc : Fin 4 → ℕ} (K : ℕ) (p z : Site4D Nc) (hz : siteInfDist p z ≤ K) :
    IsStepConnected4D K (insert z ({p} : Finset (Site4D Nc))) := by
  have hsingle : IsStepConnected4D K ({p} : Finset (Site4D Nc)) := by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact ⟨[p], List.cons_ne_nil p [], trivial,
      fun u hu ↦ by rw [List.mem_singleton.mp hu]; exact Finset.mem_singleton_self p, rfl, rfl⟩
  exact isStepConnected4D_insert hsingle (Finset.mem_singleton_self p) hz

/- PROBE 3 (the bound at `q = 0`). If every closed pocket event has weight `0`, the bound of
   the sum over the pockets is `0` for every `k ≥ 1`. -/
example (n k : ℕ) (hk : 1 ≤ k) (c : ℝ) : 2 * (n : ℝ) * (c * 0) ^ k = 0 := by
  rw [mul_zero, zero_pow (by omega), mul_zero]

/- PROBE 4 (the claim of the control is false). With exactly one bad cell and `k = 1` no pocket
   of two cells has every cell bad: a set of two cells holds a cell other than the bad one. -/
example {α : Type*} [DecidableEq α] (b : α) (P : Finset α) (hP : 2 ≤ P.card) :
    ∃ z ∈ P, z ≠ b := by
  by_contra h
  have hsub : P ⊆ {b} := fun z hz ↦ by
    by_contra hne
    exact h ⟨z, hz, fun heq ↦ hne (by rw [heq]; exact Finset.mem_singleton_self b)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  omega
