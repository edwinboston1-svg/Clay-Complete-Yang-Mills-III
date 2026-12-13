import Aperanton.MultiChannelLatticeChainForm4D
import Aperanton.MultiChannelLatticeUVAndCover4D
import Aperanton.ColdCubeWindowCluster4D
import Aperanton.CubeFieldWindow4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# The chain polynomial of gauge-invariant local bounded fields is a function of a time window;
  one rung of the multi-channel cluster inequality (`Aperanton.MultiChannelChainWindow4D`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9V
(commit `6969254d64`), module 2 of four (`MW1`, `MW2`, `MW3`). 2026-11-29.

## What this file proves

- `MW1` (`reflLinkConfig0_gaugeTransform4D`): the link reflection of a gauge-transformed
  configuration is the gauge transform of the reflected configuration, by the reflected gauge
  function. With it the reflection-symmetrised partner `cellRefl0SymPartner θ φ` of a field is
  gauge invariant when `φ` is (`cellRefl0SymPartner_gauge`). The other properties of the
  partner are stated beside it, in public: the covariance with the sign under the cell
  reflection, the continuity, the locality at the radius `r + 1`, the covariance under the
  time shift, the bound. (The covariance and the locality are in the library inside the proof
  of `MultiChannelLatticeUVAndCover4D.mixed_cellRefl0_schwinger_and_os_gap_transfer`; the
  nearness lemma under the locality is private there and its text is cut from that file by a
  script, the proof unchanged.)
- `MW2`: for a family of fields that are continuous, gauge invariant, bounded, and local in the
  library's form (`SiteNear4D` at a radius `r`), the polynomial of a combination of chains is
  gauge invariant (`mcChainPoly_gauge`), is bounded by the constant `mcWinConst`
  (`abs_mcChainPoly_le`), and reads only the links of the closed slab of a window fixed by
  the times of the cells of the test functions and `r` (`mcChainPoly_reads_slab`).
- `MW3` (`mc_rung`): ONE RUNG. On a torus `N` with `N = cons4 (2M) (2M, 2M, 2M)`,
  `M = 2^k N₀`, one cold box `swapDefect4D G (charPlaq G R) β N₀ ≤ 1/80`: for a combination
  `x` of chains whose test functions are supported in `t₁ ≤ v₀`, `|v| ≤ R₁`, with
  `(r + 1) a ≤ t₁` and the room `2 R₁ + (4 r + 4) a + j a ≤ M a`,
  `|mcForm x (shift_j x) − (mcForm x vac)²| ≤ (17/20)^(j/N₀) · max (mcForm x x − (mcForm x vac)²) 0
    + 12 · (mcWinConst B x)² · (17/20)^(2^k)`,
  by `ColdCubeWindowCluster4D.coldCube_window_variance_cluster`.

## What this file does not prove

No cold box: the cold box is a hypothesis of `mc_rung`. No statement along a sequence of
lattices; that is the next module's. The positivity of the variance is not proved here: the
closing theorem of the window cluster carries `max … 0`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelChainWindow4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecRealTime4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SlabPolynomialCluster4D
open Aperanton.SlabPolynomialAlgebra4D (shift0Conf_reflLinkConfig0)
open Aperanton.CubeFieldWindow4D (cellCoeffR_window)
open Aperanton.SlabTwoSliceReduction4D Aperanton.ColdCubeWindowCluster4D
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelLatticeUVAndCover4D (cellRefl0SymPartner)

noncomputable section

/-! ## Section 1 (`MW1`). The link reflection against a gauge transformation; the partner -/

section Reflection

variable {G : Type*} [Group G] {N : Fin 4 → ℕ}

/-- The link reflection at a temporal link. -/
lemma reflLinkConfig0_temporal (U : Link4D N → G) (y : Site4D N) :
    reflLinkConfig0 U (y, (0 : Fin 4)) =
      (U (Function.update y 0 (-y 0 - 1), (0 : Fin 4)))⁻¹ := by
  simp only [reflLinkConfig0, reflLinkPerm0_apply, ↓reduceIte]

/-- The link reflection at a spatial link. -/
lemma reflLinkConfig0_spatial (U : Link4D N → G) (y : Site4D N) {μ : Fin 4} (hμ : μ ≠ 0) :
    reflLinkConfig0 U (y, μ) = U (reflSite0 y, μ) := by
  simp only [reflLinkConfig0, reflLinkPerm0_apply, hμ, ↓reduceIte]

/-- **`MW1`. THE LINK REFLECTION OF A GAUGE-TRANSFORMED CONFIGURATION** is the gauge transform of
the reflected configuration, by the reflected gauge function. -/
theorem reflLinkConfig0_gaugeTransform4D (g : Site4D N → G) (U : Link4D N → G) :
    reflLinkConfig0 (gaugeTransform4D g U) =
      gaugeTransform4D (fun y ↦ g (reflSite0 y)) (reflLinkConfig0 U) := by
  funext e
  obtain ⟨y, μ⟩ := e
  by_cases hμ : μ = 0
  · subst hμ
    have h1 : shiftSite4D (Function.update y 0 (-y 0 - 1)) 0 = reflSite0 y := by
      unfold shiftSite4D reflSite0
      simp only [Function.update_self, Function.update_idem]
      congr 1
      ring
    have h2 : reflSite0 (shiftSite4D y 0) = Function.update y 0 (-y 0 - 1) := by
      unfold shiftSite4D reflSite0
      simp only [Function.update_self, Function.update_idem]
      congr 1
      ring
    rw [reflLinkConfig0_temporal]
    change (g (Function.update y 0 (-y 0 - 1)) * U (Function.update y 0 (-y 0 - 1), 0) *
        (g (shiftSite4D (Function.update y 0 (-y 0 - 1)) 0))⁻¹)⁻¹ =
      g (reflSite0 y) * reflLinkConfig0 U (y, 0) * (g (reflSite0 (shiftSite4D y 0)))⁻¹
    rw [reflLinkConfig0_temporal, h1, h2]
    group
  · have h3 : shiftSite4D (reflSite0 y) μ = reflSite0 (shiftSite4D y μ) := by
      unfold shiftSite4D reflSite0
      rw [Function.update_of_ne hμ, Function.update_of_ne (Ne.symm hμ)]
      exact Function.update_comm (Ne.symm hμ) _ _ _
    rw [reflLinkConfig0_spatial _ _ hμ]
    change g (reflSite0 y) * U (reflSite0 y, μ) * (g (shiftSite4D (reflSite0 y) μ))⁻¹ =
      g (reflSite0 y) * reflLinkConfig0 U (y, μ) * (g (reflSite0 (shiftSite4D y μ)))⁻¹
    rw [reflLinkConfig0_spatial _ _ hμ, h3]

/-- **`MW1`.** The reflection-symmetrised partner of a gauge-invariant field is gauge
invariant. -/
theorem cellRefl0SymPartner_gauge (θ : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hgauge : ∀ (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G),
      φ σ (gaugeTransform4D γ U) = φ σ U)
    (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G) :
    cellRefl0SymPartner θ φ σ (gaugeTransform4D γ U) = cellRefl0SymPartner θ φ σ U := by
  unfold cellRefl0SymPartner
  rw [hgauge, reflLinkConfig0_gaugeTransform4D, hgauge]

/-- The partner is covariant with the sign under the cell reflection. -/
theorem cellRefl0SymPartner_cellRefl0 {θ : ℝ} (hθ : θ * θ = 1)
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Site4D N) (U : Link4D N → G) :
    cellRefl0SymPartner θ φ (cellRefl0 σ) U =
      θ * cellRefl0SymPartner θ φ σ (reflLinkConfig0 U) := by
  unfold cellRefl0SymPartner
  rw [cellRefl0_involutive, reflLinkConfig0_involutive]
  calc (1 / 2 : ℝ) * (φ (cellRefl0 σ) U + θ * φ σ (reflLinkConfig0 U))
      = (1 / 2 : ℝ) * ((θ * θ) * φ (cellRefl0 σ) U + θ * φ σ (reflLinkConfig0 U)) := by
        rw [hθ, one_mul]
    _ = θ * ((1 / 2 : ℝ) * (φ σ (reflLinkConfig0 U) + θ * φ (cellRefl0 σ) U)) := by ring

/-- A link near the reflected cell at the radius `r` is carried by the link reflection to a link
near the cell at the radius `r + 1`. -/
theorem siteNear_reflLinkPerm0
    {N : Fin 4 → ℕ} {r : ℕ} {x : Site4D N} {e : Link4D N}
    (he : SiteNear4D N r (cellRefl0 x) e.1) :
    SiteNear4D N (r + 1) x (reflLinkPerm0 e).1 := by
  rcases he with ⟨k, hk, he_eq⟩
  by_cases hμ : e.2 = 0
  · refine ⟨Function.update k 0 (-k 0), fun ν ↦ ?_, fun ν ↦ ?_⟩
    · by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self, abs_neg]
        have h := hk 0
        omega
      · simp only [Function.update_of_ne hν]
        have h := hk ν
        omega
    · simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
      by_cases hν : ν = 0
      · subst hν
        have he0 := he_eq 0
        change -(e.1 0) - 1 = x 0 + ((-k 0 : ℤ) : ZMod (N 0))
        change e.1 0 = (-x 0 - 1) + ((k 0 : ℤ) : ZMod (N 0)) at he0
        rw [he0, Int.cast_neg]
        ring
      · have heν := he_eq ν
        simp only [cellRefl0, Function.update_of_ne hν] at heν ⊢
        exact heν
  · refine ⟨Function.update k 0 (1 - k 0), fun ν ↦ ?_, fun ν ↦ ?_⟩
    · by_cases hν : ν = 0
      · subst hν
        simp only [Function.update_self]
        have h := hk 0
        have habs : |1 - k 0| ≤ 1 + |k 0| := by simpa using abs_sub (1 : ℤ) (k 0)
        omega
      · simp only [Function.update_of_ne hν]
        have h := hk ν
        omega
    · simp only [reflLinkPerm0_apply, hμ, ↓reduceIte]
      by_cases hν : ν = 0
      · subst hν
        have he0 := he_eq 0
        change -(e.1 0) = x 0 + (((1 - k 0 : ℤ)) : ZMod (N 0))
        change e.1 0 = (-x 0 - 1) + ((k 0 : ℤ) : ZMod (N 0)) at he0
        rw [he0, Int.cast_sub, Int.cast_one]
        ring
      · have heν := he_eq ν
        simp only [reflSite0, cellRefl0, Function.update_of_ne hν] at heν ⊢
        exact heν

/-- The partner of a field local at the radius `r` is local at the radius `r + 1`. -/
theorem cellRefl0SymPartner_local (θ : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (r : ℕ)
    (hloc : ∀ (σ : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r σ e.1 → U e = V e) → φ σ U = φ σ V)
    (σ : Site4D N) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, SiteNear4D N (r + 1) σ e.1 → U e = V e) :
    cellRefl0SymPartner θ φ σ U = cellRefl0SymPartner θ φ σ V := by
  unfold cellRefl0SymPartner
  have h1 : φ σ U = φ σ V :=
    hloc σ U V fun e ⟨d, hd, he⟩ ↦ hUV e ⟨d, fun μ ↦ (hd μ).trans (by omega), he⟩
  have h2 : φ (cellRefl0 σ) (reflLinkConfig0 U) = φ (cellRefl0 σ) (reflLinkConfig0 V) := by
    refine hloc (cellRefl0 σ) (reflLinkConfig0 U) (reflLinkConfig0 V) fun e he ↦ ?_
    have hperm := hUV (reflLinkPerm0 e) (siteNear_reflLinkPerm0 he)
    unfold reflLinkConfig0
    by_cases hμ : e.2 = 0 <;> simp [hμ, hperm]
  rw [h1, h2]

/-- The cell reflection of a time-shifted site. -/
lemma cellRefl0_shift0Site (j : ℤ) (σ : Site4D N) :
    cellRefl0 (shift0Site j σ) = shift0Site (-j) (cellRefl0 σ) := by
  unfold cellRefl0 shift0Site
  simp only [Function.update_self, Function.update_idem]
  congr 1
  push_cast
  ring

/-- The partner of a field that moves with the time shift moves with the time shift. -/
theorem cellRefl0SymPartner_shift0 (θ : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hshift : ∀ (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ (shift0Site j σ) U = φ σ (shift0Conf j U))
    (j : ℤ) (σ : Site4D N) (U : Link4D N → G) :
    cellRefl0SymPartner θ φ (shift0Site j σ) U =
      cellRefl0SymPartner θ φ σ (shift0Conf j U) := by
  unfold cellRefl0SymPartner
  rw [cellRefl0_shift0Site, hshift j σ U, hshift (-j) (cellRefl0 σ) (reflLinkConfig0 U),
    shift0Conf_reflLinkConfig0, neg_neg]

/-- The partner of a bounded field has the same bound. -/
theorem abs_cellRefl0SymPartner_le {θ : ℝ} (hθ : θ * θ = 1)
    (φ : Site4D N → (Link4D N → G) → ℝ) {B : ℝ}
    (hB : ∀ (σ : Site4D N) (U : Link4D N → G), |φ σ U| ≤ B)
    (σ : Site4D N) (U : Link4D N → G) : |cellRefl0SymPartner θ φ σ U| ≤ B := by
  have hθ1 : |θ| = 1 := by
    rcases mul_self_eq_one_iff.mp hθ with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have h1 := hB σ U
  have h2 := hB (cellRefl0 σ) (reflLinkConfig0 U)
  have h3 : |θ * φ (cellRefl0 σ) (reflLinkConfig0 U)| ≤ B := by
    rw [abs_mul, hθ1, one_mul]
    exact h2
  have h4 := abs_add_le (φ σ U) (θ * φ (cellRefl0 σ) (reflLinkConfig0 U))
  unfold cellRefl0SymPartner
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end Reflection

/-! ## Section 2 (`MW2`). The polynomial of a combination of chains -/

section Window

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {ι : Type*}

/-- The partner of a continuous field is continuous. -/
theorem continuous_cellRefl0SymPartner {N : Fin 4 → ℕ} (θ : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ σ, Continuous (φ σ)) (σ : Site4D N) :
    Continuous (cellRefl0SymPartner θ φ σ) := by
  change Continuous fun U : Link4D N → G ↦
    (1 / 2 : ℝ) * (φ σ U + θ * φ (cellRefl0 σ) (reflLinkConfig0 U))
  exact continuous_const.mul ((hcont σ).add
    (continuous_const.mul ((hcont (cellRefl0 σ)).comp (continuous_reflLinkConfig0 G))))

/-- **THE CONSTANT OF A COMBINATION OF CHAINS** for fields bounded by `B`. -/
def mcWinConst (B : ι → ℝ) (x : MCPChain ι →₀ ℝ) : ℝ :=
  ∑ P ∈ x.support, |x P| * ∏ i : Fin P.1, (B (P.2.1 i) * ∫ v : Spacetime4, ‖P.2.2.1 i v‖)

lemma mcWinConst_nonneg (B : ι → ℝ) (hB0 : ∀ α, 0 ≤ B α) (x : MCPChain ι →₀ ℝ) :
    0 ≤ mcWinConst B x := by
  unfold mcWinConst
  exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (hB0 _) (integral_nonneg fun v ↦ norm_nonneg _))

/-- **`MW2`.** The polynomial of a combination of chains of bounded fields is bounded by the
constant of the combination. -/
theorem abs_mcChainPoly_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : ι → Site4D N → (Link4D N → G) → ℝ) (B : ι → ℝ) (hB0 : ∀ α, 0 ≤ B α)
    (hB : ∀ (α : ι) (σ : Site4D N) (U : Link4D N → G), |φ α σ U| ≤ B α)
    (x : MCPChain ι →₀ ℝ) (U : Link4D N → G) :
    |mcChainPoly N a φ x U| ≤ mcWinConst B x := by
  unfold mcChainPoly mcWinConst
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun P _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold mcChainMono
  rw [Finset.abs_prod]
  exact prod_le_prod_real (Finset.univ : Finset (Fin P.1))
    (fun i ↦ |smeared N a (φ (P.2.1 i)) (P.2.2.1 i) U|)
    (fun i ↦ B (P.2.1 i) * ∫ v : Spacetime4, ‖P.2.2.1 i v‖)
    (fun i _ ↦ abs_nonneg _) fun i _ ↦
    abs_smeared_le N a (φ (P.2.1 i)) (hB0 (P.2.1 i)) (hB (P.2.1 i)) (P.2.2.1 i) U

/-- **`MW2`.** The polynomial of a combination of chains of gauge-invariant fields is gauge
invariant. -/
theorem mcChainPoly_gauge {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hgauge : ∀ (α : ι) (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G),
      φ α σ (gaugeTransform4D γ U) = φ α σ U)
    (x : MCPChain ι →₀ ℝ) (γ : Site4D N → G) (U : Link4D N → G) :
    mcChainPoly N a φ x (gaugeTransform4D γ U) = mcChainPoly N a φ x U := by
  unfold mcChainPoly mcChainMono smeared
  simp only [hgauge]

/-- A link whose base site is within `r` steps of a cell at a time of the window is a link of
the closed slab of the window widened by `r` on both sides. -/
lemma slabClosed_of_siteNear {L : ℕ} {Ms : Fin 3 → ℕ} {r k₀' w' k : ℕ} (hk : k ≤ w')
    {σ : Site4D (cons4 L Ms)} (hσ : σ 0 = ((k₀' + 1 + r + k : ℕ) : ZMod L))
    {e : Link4D (cons4 L Ms)} (he : SiteNear4D (cons4 L Ms) r σ e.1) :
    slabClosed ((k₀' + 1 : ℕ) : ZMod L) (w' + 2 * r + 1) e := by
  obtain ⟨kk, hkk, heq⟩ := he
  have h0 : linkTime e = siteTime σ + ((kk 0 : ℤ) : ZMod L) := heq 0
  have hσ' : siteTime σ = ((k₀' + 1 + r + k : ℕ) : ZMod L) := hσ
  have hb := abs_le.mp (hkk 0)
  have hseg : inSeg ((k₀' + 1 : ℕ) : ZMod L) (w' + 2 * r + 1) (linkTime e) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (r : ℤ) + (k : ℤ) + kk 0 :=
      ⟨((r : ℤ) + (k : ℤ) + kk 0).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨n, by omega, ?_⟩
    have hc : ((n : ℕ) : ZMod L) = (((r : ℤ) + (k : ℤ) + kk 0 : ℤ) : ZMod L) := by
      rw [← hn]
      exact (Int.cast_natCast n).symm
    rw [h0, hσ', hc]
    push_cast
    ring
  by_cases hμ : e.2 = 0
  · exact Or.inl ⟨hμ, hseg⟩
  · exact Or.inr ⟨hμ, inSeg_mono (Nat.le_succ _) hseg⟩

/-- **`MW2`. THE POLYNOMIAL OF A COMBINATION OF CHAINS READS ONLY A CLOSED SLAB.** The fields
of the channels of the combination are local at the radius `r`; the cells of its test
functions have their times in `k₀' + 1 + r, …, k₀' + 1 + r + w'`. Then the polynomial reads
only the links of the closed slab that starts at the time `k₀' + 1` and has the width
`w' + 2 r + 1`. -/
theorem mcChainPoly_reads_slab {L : ℕ} [NeZero L] {Ms : Fin 3 → ℕ} [∀ b, NeZero (Ms b)]
    {a : ℝ} (φ : ι → Site4D (cons4 L Ms) → (Link4D (cons4 L Ms) → G) → ℝ)
    (x : MCPChain ι →₀ ℝ) (r k₀' w' : ℕ)
    (hloc : ∀ P ∈ x.support, ∀ (i : Fin P.1) (σ : Site4D (cons4 L Ms))
      (U V : Link4D (cons4 L Ms) → G),
      (∀ e : Link4D (cons4 L Ms), SiteNear4D (cons4 L Ms) r σ e.1 → U e = V e) →
        φ (P.2.1 i) σ U = φ (P.2.1 i) σ V)
    (hwin : ∀ P ∈ x.support, ∀ (i : Fin P.1) (σ : Site4D (cons4 L Ms)),
      cellCoeffR (cons4 L Ms) a (P.2.2.1 i) σ ≠ 0 →
        ∃ k : ℕ, k ≤ w' ∧ σ 0 = ((k₀' + 1 + r + k : ℕ) : ZMod L))
    (U₁ U₂ : Link4D (cons4 L Ms) → G)
    (h : ∀ e : Link4D (cons4 L Ms),
      slabClosed ((k₀' + 1 : ℕ) : ZMod L) (w' + 2 * r + 1) e → U₁ e = U₂ e) :
    mcChainPoly (cons4 L Ms) a φ x U₁ = mcChainPoly (cons4 L Ms) a φ x U₂ := by
  unfold mcChainPoly
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  congr 1
  unfold mcChainMono
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  unfold smeared
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h0 : cellCoeffR (cons4 L Ms) a (P.2.2.1 i) σ = 0
  · rw [h0, zero_mul, zero_mul]
  · obtain ⟨k, hk, hσ⟩ := hwin P hP i σ h0
    rw [hloc P hP i σ U₁ U₂ fun e he ↦ h e (slabClosed_of_siteNear hk hσ he)]

/-! ## Section 3 (`MW3`). One rung -/

/-- **`MW3`. ONE RUNG OF THE MULTI-CHANNEL CLUSTER INEQUALITY.** A torus `N` with
`N = cons4 (2M) (2M, 2M, 2M)`, `M = 2^k N₀`; one cold box `N₀`; a family of fields that are
continuous, gauge invariant, covariant with the signs `θ` under the cell reflection,
covariant under the time shift and bounded by `B`; a combination `x` of chains whose
channels have fields local at the radius `r` and whose test functions are supported in
`t₁ ≤ v₀`, `|v| ≤ R₁`, with `(r + 1) a ≤ t₁` and the room
`2 R₁ + (4 r + 4) a + j a ≤ M a`. Then the connected function of `x` at `j` lattice steps is
at most `(17/20)^(j/N₀)` times the positive part of its variance, plus
`12 (mcWinConst B x)² (17/20)^(2^k)`. -/
theorem mc_rung {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : N = cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
    {a : ℝ} (ha : 0 < a) (φ : ι → Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ (α : ι) (σ : Site4D N), Continuous (φ α σ))
    (hgauge : ∀ (α : ι) (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G),
      φ α σ (gaugeTransform4D γ U) = φ α σ U)
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (σ : Site4D N) (U : Link4D N → G),
      φ α (cellRefl0 σ) U = θ α * φ α σ (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ α (shift0Site j σ) U = φ α σ (shift0Conf j U))
    (B : ι → ℝ) (hB0 : ∀ α, 0 ≤ B α)
    (hB : ∀ (α : ι) (σ : Site4D N) (U : Link4D N → G), |φ α σ U| ≤ B α)
    (x : MCPChain ι →₀ ℝ) (r : ℕ)
    (hloc : ∀ P ∈ x.support, ∀ (i : Fin P.1) (σ : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r σ e.1 → U e = V e) →
        φ (P.2.1 i) σ U = φ (P.2.1 i) σ V)
    {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.1) (v : Spacetime4), P.2.2.1 i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (hlow : ((r : ℝ) + 1) * a ≤ t₁)
    (hroom : 2 * R₁ + (4 * (r : ℝ) + 4) * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    |mcForm (latMixS N (charPlaq G R) β a φ) θ x (mcShiftLin (a * (j : ℝ)) x) -
        (mcForm (latMixS N (charPlaq G R) β a φ) θ x (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (mcForm (latMixS N (charPlaq G R) β a φ) θ x x -
            (mcForm (latMixS N (charPlaq G R) β a φ) θ x
              (Finsupp.single (mcVac ι) 1)) ^ 2) 0 +
        12 * mcWinConst B x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  subst hN
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hsc : ∀ g u : G, charPlaq G R (g * u * g⁻¹) = charPlaq G R u := charPlaq_conj G R
  have hsi : ∀ u : G, charPlaq G R u⁻¹ = charPlaq G R u := charPlaq_inv G R
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ, w' = ⌊R₁ / a⌋₊ := ⟨_, rfl⟩
  have hw'a : (w' : ℝ) * a ≤ R₁ := by
    rw [hw']
    exact (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hR₁.le ha.le))
  have hw'R : R₁ < ((w' : ℝ) + 1) * a := by
    rw [hw']
    exact (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (R₁ / a))
  have hlow' : ((0 + 1 + r : ℕ) : ℝ) * a ≤ t₁ := by
    have e : ((0 + 1 + r : ℕ) : ℝ) = (r : ℝ) + 1 := by
      push_cast
      ring
    rw [e]
    exact hlow
  have hhigh' : R₁ < (((0 + 1 + r + w' : ℕ) : ℝ) + 1) * a := by
    have h30 : w' ≤ 0 + 1 + r + w' := by omega
    have h4 : (w' : ℝ) ≤ ((0 + 1 + r + w' : ℕ) : ℝ) := Nat.cast_le.mpr h30
    have h5 : ((w' : ℝ) + 1) * a ≤ (((0 + 1 + r + w' : ℕ) : ℝ) + 1) * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha.le
    linarith
  have hMw : 2 * w' + 4 * r + 4 + j ≤ M := by
    have e : ((2 * w' + 4 * r + 4 + j : ℕ) : ℝ) * a =
        2 * ((w' : ℝ) * a) + (4 * (r : ℝ) + 4) * a + (j : ℝ) * a := by
      push_cast
      ring
    have h6 : ((2 * w' + 4 * r + 4 + j : ℕ) : ℝ) * a ≤ (M : ℝ) * a := by
      rw [e]
      linarith
    exact Nat.cast_le.mp (le_of_mul_le_mul_right h6 ha)
  have hwin : ∀ P ∈ x.support, ∀ (i : Fin P.1)
      (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))),
      cellCoeffR (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a (P.2.2.1 i) σ ≠ 0 →
        ∃ kk : ℕ, kk ≤ w' ∧ σ 0 = ((0 + 1 + r + kk : ℕ) : ZMod (2 * M)) := by
    intro P hP i σ hσ
    obtain ⟨kk, hkk, hσ0⟩ := cellCoeffR_window ha hR₁ (fun v hv ↦ (hbd P hP i v hv).1)
      (fun v hv ↦ (hbd P hP i v hv).2) hlow' hhigh' σ hσ
    exact ⟨kk, by omega, hσ0⟩
  have hcl := coldCube_window_variance_cluster G R hβ hN₀ hcold k M hM (k₀' := 0)
    (w := w' + 2 * r + 1) (by omega) (C := mcWinConst B x)
    (F := mcChainPoly (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ x)
    (continuous_mcChainPoly a φ hcont x)
    (fun γ U ↦ mcChainPoly_gauge a φ hgauge x γ U)
    (fun U₁ U₂ h ↦ mcChainPoly_reads_slab φ x r 0 w' hloc hwin U₁ U₂ h)
    (fun U ↦ abs_mcChainPoly_le a φ B hB0 hB x U)
    j (2 * M - (2 * w' + 4 * r + 5 + j)) (by omega) (by omega)
  rw [mcForm_latMixS_shift hs hsc hsi β ha φ hcont θ hθ hcell hshift x x j,
    mcForm_latMixS_vac hs hsc hsi β ha φ hcont θ hθ hcell x,
    mcForm_latMixS hs hsc hsi β ha φ hcont θ hθ hcell x x]
  exact hcl

end Window

end

#print axioms reflLinkConfig0_gaugeTransform4D
#print axioms cellRefl0SymPartner_gauge
#print axioms cellRefl0SymPartner_cellRefl0
#print axioms cellRefl0SymPartner_local
#print axioms cellRefl0SymPartner_shift0
#print axioms abs_cellRefl0SymPartner_le
#print axioms continuous_cellRefl0SymPartner
#print axioms abs_mcChainPoly_le
#print axioms mcChainPoly_gauge
#print axioms mcChainPoly_reads_slab
#print axioms mc_rung

end Aperanton.MultiChannelChainWindow4D
