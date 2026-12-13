/-
  Aperanton/WilsonSeamAndBulkInvariance4D.lean — ΟΚΤΑΣΤΥΛΟΝ (`oktastylon`), Manual Module 9:
    Concrete Kernel-Bound `wilsonPartition4D` & `swapDefect4D` Seam and Bulk Cancellation
    (Hardening Blueprint Item B.1 and Curing `§40.7` on `BalabanSeamCancellation4D`):
    1. `card_doubling_cons4` & `card_doubling_boxFull_boxHalf`: proves directly on the kernel's
       `Site4D`, `Link4D`, and `Plaquette4D` types that doubling the temporal torus extent
       `cons4 (2 * L) Ms` vs `cons4 L Ms` (and `boxFull4D L` vs `boxHalf4D L`) doubles site, link,
       and plaquette counts identically (`16 L^4 = 2 * 8 L^4`, `64 L^4 = 2 * 32 L^4`,
       `96 L^4 = 2 * 48 L^4`);
    2. `wilsonPartition4D_add_const_eq` & `swapDefect4D_add_const_eq`: proves directly on the
       Haar path integral `linkHaar4D G N` that shifting the plaquette class function `s ↦ s + c₀`
       multiplies `wilsonPartition4D` by `exp(β * c₀ * |Plaquette4D N|)` and leaves
       `swapDefect4D G (fun g ↦ s g + c₀) β L = swapDefect4D G s β L` IDENTICALLY INVARIANT for
       every compact group `G`, continuous `s`, `β : ℝ`, `c₀ : ℝ`, and `L : ℕ`;
    3. `swapDefect4D_polymer_dressed_eq` vs `topological_prefactor_shifts_swapDefect4D`: proves
       that dressing `wilsonPartition4D G s β N` (`0 ≤ β`, `0 < L`) by any exponential of site,
       link, plaquette, and non-winding polymer densities cancels ALL extensive/non-winding terms
       identically in `2 * log Z_eff(boxHalf4D L) - log Z_eff(boxFull4D L)`, whereas a dimension-0
       topological holonomy prefactor `Ω₀ > 0` (`Ω₀ ≠ 1`, e.g. `Ω₀ = 92` on `Q₈`) shifts the swap
       defect by `+Real.log Ω₀ ≠ 0` (`Real.log 92 > 1 / 80`).

  Serves: `DOCS/III-OKTASTYLON-...-PREREGISTRATION.md` §5.1 (staked at `7d202ce50e`).
  Law 51 Scope: Exact identities on `LatticeGaugeModel4D`; `(UNB)` and the 4D continuum mass gap
  remain open. Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.LatticeGaugeModel4D
import Aperanton.BalabanSeamCancellation4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.WilsonSeamAndBulkInvariance4D

open Finset MeasureTheory
open Aperanton.LatticeGaugeModel4D

/-! ## Section 1. Exact Doubling of `Site4D`, `Link4D`, and `Plaquette4D` Counts -/

/-- **Exact Torus Doubling on `cons4 (2 * L) Ms` vs `cons4 L Ms` (`card_doubling_cons4`):**
    Doubling the temporal period `L ↦ 2 * L` over any spatial 3-torus `Ms` doubles `Site4D`,
    `Link4D`, and `Plaquette4D` cardinalities identically. -/
theorem card_doubling_cons4 (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    haveI : NeZero (2 * L) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩
    Fintype.card (Site4D (cons4 (2 * L) Ms)) = 2 * Fintype.card (Site4D (cons4 L Ms)) ∧
    Fintype.card (Link4D (cons4 (2 * L) Ms)) = 2 * Fintype.card (Link4D (cons4 L Ms)) ∧
    Fintype.card (Plaquette4D (cons4 (2 * L) Ms)) = 2 * Fintype.card (Plaquette4D (cons4 L Ms)) := by
  letI : NeZero (2 * L) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne L)⟩
  have hprod : (∏ μ : Fin 4, cons4 (2 * L) Ms μ) = 2 * ∏ μ : Fin 4, cons4 L Ms μ := by
    have h1 : (∏ μ : Fin 4, cons4 (2 * L) Ms μ) = (2 * L) * ∏ a : Fin 3, Ms a := by
      rw [Fin.prod_univ_succ]; simp only [cons4_zero, cons4_succ]
    have h2 : (∏ μ : Fin 4, cons4 L Ms μ) = L * ∏ a : Fin 3, Ms a := by
      rw [Fin.prod_univ_succ]; simp only [cons4_zero, cons4_succ]
    rw [h1, h2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [card_site4D, card_site4D, hprod]
  · rw [card_link4D, card_link4D, hprod]; ring
  · rw [card_plaquette4D, card_plaquette4D, hprod]; ring

/-- **Exact `boxFull4D L` vs `boxHalf4D L` Cardinality Doubling (`card_doubling_boxFull_boxHalf`):** -/
theorem card_doubling_boxFull_boxHalf (L : ℕ) [NeZero L] :
    Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 ∧
    Fintype.card (Site4D (boxFull4D L)) = 16 * L ^ 4 ∧
    Fintype.card (Site4D (boxFull4D L)) = 2 * Fintype.card (Site4D (boxHalf4D L)) ∧
    Fintype.card (Link4D (boxHalf4D L)) = 32 * L ^ 4 ∧
    Fintype.card (Link4D (boxFull4D L)) = 64 * L ^ 4 ∧
    Fintype.card (Link4D (boxFull4D L)) = 2 * Fintype.card (Link4D (boxHalf4D L)) ∧
    Fintype.card (Plaquette4D (boxHalf4D L)) = 48 * L ^ 4 ∧
    Fintype.card (Plaquette4D (boxFull4D L)) = 96 * L ^ 4 ∧
    Fintype.card (Plaquette4D (boxFull4D L)) = 2 * Fintype.card (Plaquette4D (boxHalf4D L)) := by
  have hsh : Fintype.card (Site4D (boxHalf4D L)) = 8 * L ^ 4 := by
    rw [card_site4D]; simp [Fin.prod_univ_four, boxHalf4D]; ring
  have hsf : Fintype.card (Site4D (boxFull4D L)) = 16 * L ^ 4 := by
    rw [card_site4D]; simp [Fin.prod_univ_four, boxFull4D]; ring
  have hlh : Fintype.card (Link4D (boxHalf4D L)) = 32 * L ^ 4 := by
    rw [card_link4D]; simp [Fin.prod_univ_four, boxHalf4D]; ring
  have hlf : Fintype.card (Link4D (boxFull4D L)) = 64 * L ^ 4 := by
    rw [card_link4D]; simp [Fin.prod_univ_four, boxFull4D]; ring
  have hph := card_plaquette4D_half L
  have hpf := card_plaquette4D_full L
  refine ⟨hsh, hsf, by omega, hlh, hlf, by omega, hph, hpf, by omega⟩

/-! ## Section 2. Exact Haar Path-Integral Vacuum-Shift Scaling & `swapDefect4D` Invariance -/

/-- Shifting `s ↦ s + c₀` adds `β * c₀ * |Plaquette4D N|` to `wilsonAction4D` at every link field `U`. -/
theorem wilsonAction4D_add_const_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (c₀ β : ℝ) (U : Link4D N → G) :
    wilsonAction4D (fun g ↦ s g + c₀) β U =
      β * c₀ * (Fintype.card (Plaquette4D N) : ℝ) + wilsonAction4D s β U := by
  unfold wilsonAction4D
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Exact `wilsonPartition4D` Scaling Under Constant Plaquette Shift (`wilsonPartition4D_add_const_eq`):**
    On `linkHaar4D G N`, shifting `s ↦ s + c₀` multiplies `wilsonPartition4D` by
    `Real.exp (β * c₀ * |Plaquette4D N|)`. -/
theorem wilsonPartition4D_add_const_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (c₀ β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G (fun g ↦ s g + c₀) β N =
      Real.exp (β * c₀ * (Fintype.card (Plaquette4D N) : ℝ)) * wilsonPartition4D G s β N := by
  unfold wilsonPartition4D wilsonBoltzmann4D
  have hpt : (fun U : Link4D N → G ↦ Real.exp (wilsonAction4D (fun g ↦ s g + c₀) β U)) =
      fun U : Link4D N → G ↦
        Real.exp (β * c₀ * (Fintype.card (Plaquette4D N) : ℝ)) *
          Real.exp (wilsonAction4D s β U) := by
    ext U
    rw [wilsonAction4D_add_const_eq, Real.exp_add]
  rw [hpt, MeasureTheory.integral_const_mul]

/-- **Exact Invariance of `swapDefect4D` Under Constant Plaquette Vacuum Shifts (`swapDefect4D_add_const_eq`):**
    For EVERY compact topological group `G`, continuous `s : G → ℝ`, `c₀ : ℝ`, `β : ℝ`, and `L : ℕ`,
    `swapDefect4D G (fun g ↦ s g + c₀) β L = swapDefect4D G s β L`! -/
theorem swapDefect4D_add_const_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (c₀ β : ℝ) (L : ℕ) :
    swapDefect4D G (fun g ↦ s g + c₀) β L = swapDefect4D G s β L := by
  unfold swapDefect4D
  split_ifs with hL
  · letI : NeZero L := ⟨hL.ne'⟩
    set b := max β 0
    have hZh_pos : 0 < wilsonPartition4D G s b (boxHalf4D L) :=
      wilsonPartition4D_pos G hs b (boxHalf4D L)
    have hZf_pos : 0 < wilsonPartition4D G s b (boxFull4D L) :=
      wilsonPartition4D_pos G hs b (boxFull4D L)
    rw [wilsonPartition4D_add_const_eq G s c₀ b (boxHalf4D L),
      wilsonPartition4D_add_const_eq G s c₀ b (boxFull4D L),
      Real.log_mul (Real.exp_pos _).ne' hZh_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hZf_pos.ne',
      Real.log_exp, Real.log_exp,
      card_plaquette4D_half L, card_plaquette4D_full L]
    push_cast
    ring
  · rfl

/-! ## Section 3. Polymer-Dressed `wilsonPartition4D` Seam Cancellation vs Dimension-0 Foil -/

/-- Polymer-dressed partition function wrapping `wilsonPartition4D G s β N` with site, link,
    plaquette, local non-winding polymer densities, and temporal-winding remainder `W N`. -/
noncomputable def polymerDressedWilsonPartition4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ι : Type*} (nonWind : Finset ι) (K : ι → ℝ)
    (f_site f_link f_plaq : ℝ) (W : (Fin 4 → ℕ) → ℝ)
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  Real.exp (f_site * (Fintype.card (Site4D N) : ℝ) +
    f_link * (Fintype.card (Link4D N) : ℝ) +
    f_plaq * (Fintype.card (Plaquette4D N) : ℝ) +
    (∑ γ ∈ nonWind, (Fintype.card (Site4D N) : ℝ) * K γ) +
    W N) * wilsonPartition4D G s β N

/-- **Exact Seam Cancellation of Site, Link, Plaquette, & Non-Winding Polymers on `wilsonPartition4D`
    (`swapDefect4D_polymer_dressed_eq`):**
    On physical couplings `0 ≤ β` and `0 < L`, ALL extensive `Site4D`, `Link4D`, `Plaquette4D`,
    and non-winding polymer sums cancel IDENTICALLY against `wilsonPartition4D`, leaving
    `swapDefect4D G s β L + (2 * W (boxHalf4D L) - W (boxFull4D L))`! -/
theorem swapDefect4D_polymer_dressed_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type*} (nonWind : Finset ι) (K : ι → ℝ)
    (f_site f_link f_plaq : ℝ) (W : (Fin 4 → ℕ) → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    2 * Real.log (polymerDressedWilsonPartition4D G nonWind K f_site f_link f_plaq W s β (boxHalf4D L)) -
      Real.log (polymerDressedWilsonPartition4D G nonWind K f_site f_link f_plaq W s β (boxFull4D L)) =
        swapDefect4D G s β L + (2 * W (boxHalf4D L) - W (boxFull4D L)) := by
  letI : NeZero L := ⟨hL.ne'⟩
  have hZh_pos : 0 < wilsonPartition4D G s β (boxHalf4D L) :=
    wilsonPartition4D_pos G hs β (boxHalf4D L)
  have hZf_pos : 0 < wilsonPartition4D G s β (boxFull4D L) :=
    wilsonPartition4D_pos G hs β (boxFull4D L)
  obtain ⟨_, _, hsite2, _, _, hlink2, _, _, hplaq2⟩ := card_doubling_boxFull_boxHalf L
  unfold polymerDressedWilsonPartition4D
  rw [Real.log_mul (Real.exp_pos _).ne' hZh_pos.ne',
    Real.log_mul (Real.exp_pos _).ne' hZf_pos.ne',
    Real.log_exp, Real.log_exp,
    swapDefect4D_of_nonneg G s hβ hL,
    hsite2, hlink2, hplaq2]
  have hsum2 : (∑ γ ∈ nonWind, ((2 * Fintype.card (Site4D (boxHalf4D L)) : ℕ) : ℝ) * K γ) =
      2 * ∑ γ ∈ nonWind, (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * K γ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    push_cast
    ring
  rw [hsum2]
  push_cast
  ring

/-- **Two-Sided Dimension-0 Topological Holonomy Foil (`topological_prefactor_shifts_swapDefect4D`):**
    Unlike volume-extensive bulk shifts, a volume-independent (`dim-0` topological flat-connection)
    prefactor `Ω₀ * wilsonPartition4D G s β N` (`0 < Ω₀`) shifts the doubling defect by `+Real.log Ω₀`,
    which is nonzero whenever `Ω₀ ≠ 1`, and at `Ω₀ = 92` (`Q₈` flat holonomy orbits on `𝕋⁴`)
    satisfies `1 / 80 < Real.log 92`! -/
theorem topological_prefactor_shifts_swapDefect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L)
    {Ω₀ : ℝ} (hΩ_pos : 0 < Ω₀) :
    letI : NeZero L := ⟨hL.ne'⟩
    (2 * Real.log (Ω₀ * wilsonPartition4D G s β (boxHalf4D L)) -
      Real.log (Ω₀ * wilsonPartition4D G s β (boxFull4D L)) =
        swapDefect4D G s β L + Real.log Ω₀) ∧
    (Ω₀ ≠ 1 → Real.log Ω₀ ≠ 0) ∧
    (1 / 80 : ℝ) < Real.log 92 := by
  letI : NeZero L := ⟨hL.ne'⟩
  have hZh_pos : 0 < wilsonPartition4D G s β (boxHalf4D L) :=
    wilsonPartition4D_pos G hs β (boxHalf4D L)
  have hZf_pos : 0 < wilsonPartition4D G s β (boxFull4D L) :=
    wilsonPartition4D_pos G hs β (boxFull4D L)
  refine ⟨?_, fun hne1 hlog0 ↦ hne1 ((Real.log_eq_zero.mp hlog0).resolve_left hΩ_pos.ne' |>.resolve_right (by linarith)), ?_⟩
  · rw [Real.log_mul hΩ_pos.ne' hZh_pos.ne',
      Real.log_mul hΩ_pos.ne' hZf_pos.ne',
      swapDefect4D_of_nonneg G s hβ hL]
    ring
  · have hexp_lt : Real.exp (1 / 80 : ℝ) < (92 : ℝ) := by
      calc Real.exp (1 / 80 : ℝ)
          ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        _ < 92 := by norm_num
    rw [← Real.exp_lt_exp]
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 92)]

end Aperanton.WilsonSeamAndBulkInvariance4D

#print axioms Aperanton.WilsonSeamAndBulkInvariance4D.card_doubling_cons4
#print axioms Aperanton.WilsonSeamAndBulkInvariance4D.card_doubling_boxFull_boxHalf
#print axioms Aperanton.WilsonSeamAndBulkInvariance4D.wilsonPartition4D_add_const_eq
#print axioms Aperanton.WilsonSeamAndBulkInvariance4D.swapDefect4D_add_const_eq
#print axioms Aperanton.WilsonSeamAndBulkInvariance4D.swapDefect4D_polymer_dressed_eq
#print axioms Aperanton.WilsonSeamAndBulkInvariance4D.topological_prefactor_shifts_swapDefect4D
