import Aperanton.PerfectDecimation

set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-!
# The cold window of SU(2) at every coupling whose decimated row is below one

Namespace `Aperanton.SU2DecimatedInterval`. The module imports `Aperanton.PerfectDecimation`
(root 497) and states its four estimates with a number `q` in the place of `9973/10000`: each takes
`0 ≤ q < 1` and `alphaD t ≤ q`, where `alphaD` is the row of `Su2OneLinkSharpRow4D`. `χ` is
`charPlaq SU2Group su2FundRep`.

* `decimated_cov_le_row`: on a box with every side even and at least three and the time extent
  `2 k + 2`, `k = 2 j + 3`, at `t ≥ 0`: under Wilson's measure of SU(2) the covariance of the
  plaquette at a site of the time `k` and a function `g` with `Measure.Weight g mg Mg` that is free
  of every link whose time is neither `0` nor `2 k + 1` is at most the mean of `g` times
  `(kept links) · 4 (kept links) · q^j / (1 - q)`.
* `abs_plaquette_shift_le_decimated_row`: on the tori of the time extents `4 j + 8` and
  `2 (4 j + 8)`, with every side of space even and at least three, the means of a plaquette at a
  site of the time `2 j + 3` differ by at most `(links) · 4 (links) · q^j / (1 - q)`.
* `abs_defectSlope_cons_le_decimated_row`: on the same two tori, twice the mean of `plaqSum χ` on
  the first less its mean on the second is, in absolute value, at most
  `2 (sites) · 6 · (links) · 4 (links) · q^j / (1 - q)`.
* `swapDefect4D_le_decimated_row`: for `β ≥ 0` with `alphaD β ≤ q`,
  `swapDefect4D SU2Group χ β (4 j + 8) ≤ β · 393216 (4 j + 8)^12 · q^j / (1 - q)`.
* `cold_window_of_row`: FROM `0 ≤ b`, `0 ≤ q < 1` and `alphaD b ≤ q`: there is `N₁` with
  `swapDefect4D SU2Group χ β N ≤ 1/80` for every `N ≥ N₁` and every `0 ≤ β ≤ b`.

The proofs follow those of `PerfectDecimation` with `q` in the place of the number: the same cover
and the same measure. `alphaD_mono` carries the row from `b` to every smaller coupling, and
`carrier_far` carries the bar from the side `4 j + 8` to every side from `32 (4 j + 8)` on.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MeasureTheory
namespace Aperanton.SU2DecimatedInterval
open Aperanton.PerfectCoverDecimation4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.DefectSlopeLocalShift4D Aperanton.SwapDefectEnlargement
open Aperanton.SimpleLieSharpRateAndE8Group4D

local notation "χ" => charPlaq SU2Group su2FundRep

variable {q : ℝ}
section Covariance

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **COV, THE COVARIANCE FROM THE DECIMATED ROW.** On a box with every side even and at least
three and time extent `2 k + 2`, `k = 2 j + 3`, at a coupling `t ≥ 0 with alphaD t ≤ q < 1`: under Wilson's
measure of SU(2), the covariance of a plaquette at a site of time `k` and a positive bounded
function `g` that reads the links of times `0` and `2 k + 1` alone is at most the mean of `g`
times the square of the number of kept links times `4 (q)^j / (1 - q)`.
The cover link of the plaquette and the cover links on the cut are integrated first, one at a
time; what is left lives on the kept links, where the decimated row acts. -/
theorem decimated_cov_le_row (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k j : ℕ}
    (hN0 : N 0 = 2 * k + 2) (hkj : k = 2 * j + 3) {t : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hq1 : q < 1) (ht1 : alphaD t ≤ q)
    (p : Plaquette4D N) (hp : (p.1 0).val = k)
    {g : (Link4D N → SU2Group) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * k + 1 → Measure.Free g e) :
    |Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
          (fun U ↦ χ (plaquetteHolonomy4D U p) * g U) -
        Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
            (fun U ↦ χ (plaquetteHolonomy4D U p)) *
          Measure.gibbs (probHaar SU2Group)
            (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g| ≤
      Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g *
        ((Fintype.card (KeptLink N) : ℝ) * (4 * (Fintype.card (KeptLink N) : ℝ)) *
          q ^ j / (1 - q)) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨W, hWdef⟩ : ∃ W : (Link4D N → SU2Group) → ℝ, W = wilsonBoltzmann4D χ t := ⟨_, rfl⟩
  rw [← hWdef]
  obtain ⟨mW, MW, hW⟩ : ∃ mW MW : ℝ, Measure.Weight W mW MW := by
    rw [hWdef]
    exact ⟨_, _, wilson_weight (N := N) hχ su2_abs_charPlaq_le t⟩
  have hcf : ∀ {a e : Link4D N},
      (∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.CondFree (probHaar SU2Group) W a e := fun hno ↦ by
    rw [hWdef]
    exact wilson_condFree χ t hno
  -- the plaquette function and the cover link of the plaquette
  obtain ⟨a, ⟨hap, hac⟩, -⟩ := existsUnique_cover h2 hE p
  obtain ⟨f, hfdef⟩ : ∃ f : (Link4D N → SU2Group) → ℝ,
      f = fun U ↦ χ (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  have hf : Measure.Obs f 2 := by
    rw [hfdef]
    exact plaq_obs hχ su2_abs_charPlaq_le p
  have hffree : ∀ e : Link4D N, e ∉ plaqBoundary p → Measure.Free f e := fun e he ω x ↦ by
    rw [hfdef]
    exact congrArg χ (plaquetteHolonomy4D_update_of_not_mem ω he x)
  -- its conditional mean at the cover link
  obtain ⟨f', hf'def⟩ : ∃ f' : (Link4D N → SU2Group) → ℝ,
      f' = Measure.condExp (probHaar SU2Group) W a f := ⟨_, rfl⟩
  have hf' : Measure.Obs f' 2 := by
    rw [hf'def]
    exact Measure.condExp_obs hW a hf
  have hf'free : ∀ e : Link4D N,
      (e ≠ a → ∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.Free f' e := fun e he ↦ by
    rw [hf'def]
    by_cases hea : e = a
    · rw [hea]
      exact Measure.free_condExp_self W a f
    · exact Measure.free_condExp hea (hcf (he hea)) (hffree e (he hea p hap))
  have hf'cov : ∀ e : Link4D N, IsCover e → Measure.Free f' e := fun e hec ↦
    hf'free e fun hea q haq ↦ not_mem_plaqBoundary_of_cover h2 hE hac hec (Ne.symm hea) haq
  -- the function of the cut, swept over the cover links of the cut
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  obtain ⟨L, hLdef⟩ : ∃ L : List (Link4D N), L = (Finset.univ.filter (fun e : Link4D N ↦
      IsCover e ∧ (linkTime e = 0 ∨ linkTime e = 2 * k + 1))).toList := ⟨_, rfl⟩
  have hLmem : ∀ s : Link4D N, s ∈ L ↔
      IsCover s ∧ (linkTime s = 0 ∨ linkTime s = 2 * k + 1) := fun s ↦ by
    rw [hLdef, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : (Link4D N → SU2Group) → ℝ,
      g' = Measure.sweep (probHaar SU2Group) W L g := ⟨_, rfl⟩
  have hg'obs : Measure.Obs g' Mg := by
    rw [hg'def]
    exact Measure.sweep_obs hW L hgobs
  have hg'lo : ∀ ω, mg ≤ g' ω := fun ω ↦ by
    rw [hg'def]
    exact Measure.le_sweep hW L hgobs hg.lo ω
  have hLcf : ∀ s ∈ L, ∀ e : Link4D N, IsCover e → s ≠ e →
      Measure.CondFree (probHaar SU2Group) W s e := fun s hs e hec hse ↦
    hcf fun q hsq ↦ not_mem_plaqBoundary_of_cover h2 hE ((hLmem s).mp hs).1 hec hse hsq
  have hg'cov : ∀ e : Link4D N, IsCover e → Measure.Free g' e := fun e hec ↦ by
    rw [hg'def]
    by_cases heL : e ∈ L
    · exact Measure.free_sweep_mem L
        (fun s hs s' hs' hss ↦ hLcf s hs s' ((hLmem s').mp hs').1 hss) g e heL
    · have hne : ¬(linkTime e = 0 ∨ linkTime e = 2 * k + 1) :=
        fun h ↦ heL ((hLmem e).mpr ⟨hec, h⟩)
      exact Measure.free_sweep L (fun s hs hse ↦ hLcf s hs e hec hse)
        (hgfree e (fun h ↦ hne (Or.inl h)) (fun h ↦ hne (Or.inr h)))
  have hg'far : ∀ e : Link4D N,
      ¬(linkTime e = 2 * k ∨ linkTime e = 2 * k + 1 ∨ linkTime e = 0 ∨ linkTime e = 1) →
      Measure.Free g' e := fun e he ↦ by
    rw [hg'def]
    exact Measure.free_sweep L
      (fun s hs _ ↦ hcf (no_common_of_cut hN0 ((hLmem s).mp hs).2 he))
      (hgfree e (fun h ↦ he (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ he (Or.inr (Or.inl h))))
  -- the three means, under Wilson's weight
  have hta := linkTime_of_mem hN0 hp hap
  have hga : Measure.Free g a := hgfree a (by omega) (by omega)
  have hfg : Measure.Obs (fun U ↦ g U * f U) (Mg * 2) :=
    ⟨hgobs.meas.mul hf.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hgobs.bd ω) (hf.bd ω) (abs_nonneg _) hgobs.nonneg_K⟩
  have hE1a : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    have e1 : (fun U ↦ f U * g U) = fun U ↦ g U * f U := funext fun U ↦ mul_comm _ _
    have e3 : (fun U ↦ f' U * g U) = fun U ↦ g U * f' U := funext fun U ↦ mul_comm _ _
    have e2 := Measure.gibbs_condExp (μ := probHaar SU2Group) hW a hfg
    rw [Measure.condExp_mul_of_free hga f, ← hf'def] at e2
    rw [e1, e3]
    exact e2.symm
  have hE1b : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g' U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    rw [hg'def]
    exact Measure.gibbs_mul_sweep hW hf' L (fun s hs ↦ hf'cov s ((hLmem s).mp hs).1) hgobs
  have hE3a : Measure.gibbs (probHaar SU2Group) W g' =
      Measure.gibbs (probHaar SU2Group) W g := by
    rw [hg'def]
    exact Measure.gibbs_sweep hW L hgobs
  have hE2a : Measure.gibbs (probHaar SU2Group) W f' =
      Measure.gibbs (probHaar SU2Group) W f := by
    rw [hf'def]
    exact Measure.gibbs_condExp hW a hf
  -- the transfer to the kept links
  have htr : ∀ {Φ : (Link4D N → SU2Group) → ℝ} {K : ℝ}, Measure.Obs Φ K →
      (∀ e : Link4D N, IsCover e → Measure.Free Φ e) →
      Measure.gibbs (probHaar SU2Group) W Φ =
        Measure.gibbs (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
          (fun u₀ ↦ Φ (merge (fun _ ↦ 1) u₀)) := fun hΦ hfree ↦ by
    rw [hWdef]
    exact gibbs_wilson_eq_gibbs_decimated hχ su2_abs_charPlaq_le t hΦ hfree
  obtain ⟨F, hFdef⟩ : ∃ F : (KeptLink N → SU2Group) → ℝ,
      F = fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : (KeptLink N → SU2Group) → ℝ,
      Γ = fun u₀ ↦ g' (merge (fun _ ↦ 1) u₀) := ⟨_, rfl⟩
  have hFval : ∀ u₀ : KeptLink N → SU2Group, F u₀ = f' (merge (fun _ ↦ 1) u₀) := fun u₀ ↦ by
    rw [hFdef]
  have hΓval : ∀ u₀ : KeptLink N → SU2Group, Γ u₀ = g' (merge (fun _ ↦ 1) u₀) := fun u₀ ↦ by
    rw [hΓdef]
  have hmm : Measurable fun u₀ : KeptLink N → SU2Group ↦
      merge (fun _ : CoverLink N ↦ (1 : SU2Group)) u₀ := measurable_merge_kept _
  have hFobs : Measure.Obs F 2 := by
    rw [hFdef]
    exact ⟨hf'.meas.comp hmm, fun u₀ ↦ hf'.bd _⟩
  have hΓw : Measure.Weight Γ mg Mg := by
    rw [hΓdef]
    exact ⟨hg'obs.meas.comp hmm, hg.mpos, fun u₀ ↦ hg'lo _,
      fun u₀ ↦ le_trans (le_abs_self _) (hg'obs.bd _)⟩
  have hD2 : Measure.gibbs (probHaar SU2Group) W f =
      Measure.gibbs (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) F := by
    rw [← hE2a, htr hf' hf'cov, hFdef]
  have hD3 : Measure.gibbs (probHaar SU2Group) W g =
      Measure.gibbs (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) Γ := by
    rw [← hE3a, htr hg'obs hg'cov, hΓdef]
  have hfg' : Measure.Obs (fun U ↦ f' U * g' U) (2 * Mg) :=
    ⟨hf'.meas.mul hg'obs.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf'.bd ω) (hg'obs.bd ω) (abs_nonneg _) hf'.nonneg_K⟩
  have hfg'cov : ∀ e : Link4D N, IsCover e → Measure.Free (fun U ↦ f' U * g' U) e :=
    fun e hec ω x ↦ by
      change f' (Function.update ω e x) * g' (Function.update ω e x) = f' ω * g' ω
      rw [hf'cov e hec ω x, hg'cov e hec ω x]
  have hD1 : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group)
        (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) (fun u₀ ↦ F u₀ * Γ u₀) := by
    have e4 : (fun u₀ : KeptLink N → SU2Group ↦ F u₀ * Γ u₀) =
        fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀) * g' (merge (fun _ ↦ 1) u₀) :=
      funext fun u₀ ↦ by rw [hFval, hΓval]
    rw [hE1a, ← hE1b, htr hfg' hfg'cov, e4]
  -- the oscillation of the conditional mean, on the kept links
  have hla : lev k a ≤ 1 := by
    unfold lev Nat.dist
    omega
  obtain ⟨d, hddef⟩ : ∃ d : KeptLink N → ℝ,
      d = fun x ↦ if commonPlaq a x.1 = 0 then 0 else 4 := ⟨_, rfl⟩
  have hdval : ∀ x : KeptLink N, d x = if commonPlaq a x.1 = 0 then 0 else 4 := fun x ↦ by
    rw [hddef]
  have hFd : Measure.OscBound F d := by
    intro x u₀ v v'
    rw [hFval, hFval, merge_update_kept, merge_update_kept, hdval]
    by_cases hc : commonPlaq a x.1 = 0
    · rw [ite_eq_left hc]
      have hno : ∀ q : Plaquette4D N, a ∈ plaqBoundary q → x.1 ∉ plaqBoundary q := by
        intro q haq hxq
        have hpos : 0 < commonPlaq a x.1 :=
          Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haq, hxq⟩⟩
        omega
      have hfr := hf'free x.1 fun _ ↦ hno
      have e : f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v) =
          f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v') := (hfr _ v).trans (hfr _ v').symm
      have e0 : |f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v) -
          f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v')| = 0 := by
        rw [e, sub_self, abs_zero]
      exact le_of_eq e0
    · rw [ite_eq_right hc]
      have k1 := hf'.bd (Function.update (merge (fun _ ↦ 1) u₀) x.1 v)
      have k2 := hf'.bd (Function.update (merge (fun _ ↦ 1) u₀) x.1 v')
      have k3 := abs_sub (f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v))
        (f' (Function.update (merge (fun _ ↦ 1) u₀) x.1 v'))
      linarith
  have hdsum : ∑ x : KeptLink N, d x ≤ 4 * (Fintype.card (KeptLink N) : ℝ) := by
    have k1 : ∑ x : KeptLink N, d x ≤ ∑ _x : KeptLink N, (4 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by
        rw [hdval]
        split_ifs <;> norm_num
    have k2 : (∑ _x : KeptLink N, (4 : ℝ)) = 4 * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hdlev : ∀ x : KeptLink N, 1 < lev k x.1 / 2 → d x = 0 := fun x hx ↦ by
    have hc : commonPlaq a x.1 = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      have k1 := lev_le_of_common_even hN0 hq.1 hq.2
      omega
    rw [hdval, ite_eq_left hc]
  -- the swept function of the cut, on the kept links
  have hΓfree : ∀ x : KeptLink N,
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) →
      ∀ ω v, Γ (Function.update ω x v) = Γ ω := fun x hx ω v ↦ by
    rw [hΓval, hΓval, merge_update_kept]
    exact hg'far x.1 hx _ v
  have hreads : ∀ x : KeptLink N, lev k x.1 / 2 < 1 + j →
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) := by
    intro x hx h
    unfold lev Nat.dist at hx
    omega
  -- the comparison theorem on the kept links
  have hrow : ∀ x : KeptLink N, ∑ y : KeptLink N, decimC t x y ≤ q := fun x ↦
    le_trans (decimC_row_le h2 hE ht x) ht1
  obtain ⟨mD, MD, hWD⟩ : ∃ mD MD : ℝ, Measure.Weight
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) mD MD :=
    ⟨_, _, decimated_weight hχ su2_abs_charPlaq_le t⟩
  have hcov := Measure.cov_le (μ := probHaar SU2Group) hWD (decimC t)
    (fun x y ↦ decimC_nonneg ht x y) (su2_decimated_interdep h3 hE ht) (q)
    hq hq1 hrow (fun x : KeptLink N ↦ lev k x.1 / 2)
    (rangeOne_decimC hN0 t) hFobs d hFd 1 j hdlev hΓw
    (fun x : KeptLink N ↦
      linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨ linkTime x.1 = 1)
    hΓfree hreads
  rw [← hD1, ← hD2, ← hD3] at hcov
  have hα0 : (0 : ℝ) ≤ q := hq
  have h1α : (0 : ℝ) < 1 - q := sub_pos.mpr hq1
  have hsr : (∑ x : KeptLink N,
      if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) then (1 : ℝ) else 0) ≤ (Fintype.card (KeptLink N) : ℝ) := by
    have hle : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (1 : ℝ) else 0) ≤ ∑ _x : KeptLink N, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _x : KeptLink N, (1 : ℝ)) = (Fintype.card (KeptLink N) : ℝ) := by simp
    linarith
  have hd0 : 0 ≤ ∑ x : KeptLink N, d x :=
    Finset.sum_nonneg fun x _ ↦ Measure.oscBound_nonneg hFd x
  have hB : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (1 : ℝ) else 0) * (∑ x : KeptLink N, d x) *
        q ^ j / (1 - q) ≤
      (Fintype.card (KeptLink N) : ℝ) * (4 * (Fintype.card (KeptLink N) : ℝ)) *
        q ^ j / (1 - q) := by
    rw [div_le_div_iff_of_pos_right h1α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsr hdsum hd0 (Nat.cast_nonneg _))
      (pow_nonneg hα0 _)
  have hgpos : 0 ≤ Measure.gibbs (probHaar SU2Group) W g :=
    le_trans hg.mpos.le (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  subst hfdef
  exact le_trans hcov (mul_le_mul_of_nonneg_left hB hgpos)

end Covariance

/-! ## Part E. GATE: the local shift, the slope and the bound, on a box of time extent
`4 j + 8` -/

section Gateway

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- Real arithmetic: from the unwrapping identity and a covariance bound to a bound of the
difference of two means. -/
private lemma abs_le_of_mul_cov_dec {x y z B B' S : ℝ} (hS : 0 < S)
    (hUW : (x - y) * S = x * S - z) (hcov : |z - x * S| ≤ S * B') (hB : B' ≤ B) :
    |x - y| ≤ B := by
  have e1 : |x - y| * S = |(x - y) * S| := by rw [abs_mul, abs_of_pos hS]
  have h2 : |x - y| * S ≤ B * S := by
    rw [e1, hUW, abs_sub_comm]
    refine le_trans hcov ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB hS.le
  exact le_of_mul_le_mul_right h2 hS

/-- **GATE 1, THE LOCAL SHIFT FROM THE DECIMATED ROW.** SU(2) at a coupling `t ≥ 0 with alphaD t ≤ q < 1`,
on the torus of time extent `4 j + 8` and on the torus of twice that time extent, with every
side of space even and at least three: the means of a plaquette at a site of time `2 j + 3`
differ by at most four times the square of the number of links times
`(q)^j / (1 - q)`. -/
theorem abs_plaquette_shift_le_decimated_row (hMs : ∀ a, 3 ≤ Ms a) (hMsE : ∀ a, Even (Ms a))
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hq1 : q < 1) (ht1 : alphaD t ≤ q)
    (p : Plaquette4D (cons4 (4 * j + 7 + 1) Ms)) (hp : (p.1 0).val = 2 * j + 3) :
    |ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U p)) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
          (fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V) p))| ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        q ^ j / (1 - q) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  have hN0 : cons4 (4 * j + 7 + 1) Ms 0 = 2 * (2 * j + 3) + 2 := by
    rw [cons4_zero]
    omega
  have h3 : ∀ μ : Fin 4, 3 ≤ cons4 (4 * j + 7 + 1) Ms μ := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · rw [cons4_zero]
      omega
    · rw [cons4_succ]
      exact hMs a
  have hE : ∀ μ : Fin 4, Even (cons4 (4 * j + 7 + 1) Ms μ) := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · rw [cons4_zero]
      exact ⟨2 * j + 4, by omega⟩
    · rw [cons4_succ]
      exact hMsE a
  obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 4 * j + 7) hχ t
  have hgfree : ∀ e : Link4D (cons4 (4 * j + 7 + 1) Ms), linkTime e ≠ 0 →
      linkTime e ≠ 2 * (2 * j + 3) + 1 →
      Measure.Free (swapInner χ t Ms (4 * j + 7)) e := fun e h0 hm ω x ↦
    swapInner_update_of_inner χ t ω h0 (fun h ↦ hm (by omega)) x
  have hcov := decimated_cov_le_row h3 hE hN0 rfl ht hq hq1 ht1 p hp hg hgfree
  have hcov' : |ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
        (fun U ↦ χ (plaquetteHolonomy4D U p) * swapInner χ t Ms (4 * j + 7) U) -
      ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U p)) *
        swapMean χ t Ms (4 * j + 7)| ≤
      swapMean χ t Ms (4 * j + 7) *
        ((Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
          (4 * (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
          q ^ j / (1 - q)) := hcov
  have hUW := unwrap_covariance hχ t Ms (4 * j + 7)
    (φ := fun U ↦ χ (plaquetteHolonomy4D U p))
    (hχ.comp (continuous_plaquetteHolonomy4D SU2Group p))
  have hpos := swapMean_pos hχ t Ms (4 * j + 7)
  have hcard : (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le _
  have hc0 : (0 : ℝ) ≤ (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) :=
    Nat.cast_nonneg _
  have h1α : (0 : ℝ) < 1 - q := sub_pos.mpr hq1
  have hB : (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (KeptLink (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        q ^ j / (1 - q) ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        q ^ j / (1 - q) := by
    rw [div_le_div_iff_of_pos_right h1α]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq _)
    exact mul_le_mul hcard (by linarith) (by linarith) (Nat.cast_nonneg _)
  exact abs_le_of_mul_cov_dec hpos hUW hcov' hB

/-- **GATE 2, THE SLOPE FROM THE DECIMATED ROW.** The derivative of the defect of the two tori
of time extents `4 j + 8` and `2 (4 j + 8)`. -/
theorem abs_defectSlope_cons_le_decimated_row (hMs : ∀ a, 3 ≤ Ms a) (hMsE : ∀ a, Even (Ms a))
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hq1 : q < 1) (ht1 : alphaD t ≤ q) :
    |2 * ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms) (plaqSum χ) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms) (plaqSum χ)| ≤
      2 * (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) * 6 *
        ((Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
          (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
          q ^ j / (1 - q)) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨jj, hjj⟩ : ∃ jj : Fin (4 * j + 7), jj.val = 2 * j + 3 :=
    ⟨⟨2 * j + 3, by omega⟩, rfl⟩
  have h1 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
    (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
  have h2 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
    (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
  have hcardN : Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) =
      2 * Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) := by
    rw [card_site4D_cons4, card_site4D_cons4]
    ring
  have hcard : (Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) : ℝ) =
      2 * (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) := by
    exact_mod_cast hcardN
  have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      |ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
          (fun V ↦ χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)))| ≤
      (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        q ^ j / (1 - q) := by
    intro pq
    have hfb : (fun V : Link4D (cons4 (2 * (4 * j + 7 + 1)) Ms) → SU2Group ↦
        χ (plaquetteHolonomy4D V
          (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) =
        fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V)
          (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)) :=
      funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
    rw [hfb]
    refine abs_plaquette_shift_le_decimated_row hMs hMsE j ht hq hq1 ht1 _ ?_
    change (timeOf (4 * j + 7) jj.castSucc).val = 2 * j + 3
    rw [timeOf_val, Fin.val_castSucc, hjj]
  rw [h1, h2, hcard]
  have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
      (ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) Ms)
          (fun U ↦ χ (plaquetteHolonomy4D U
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
          (fun V ↦ χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))))| ≤
      6 * ((Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) *
        (4 * (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ)) *
        q ^ j / (1 - q)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_orientedPlanes4D]
    norm_num
  rw [Finset.sum_sub_distrib] at hsum
  have heq : ∀ a A B : ℝ, 2 * (a * A) - 2 * a * B = 2 * a * (A - B) := fun a A B ↦ by ring
  have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) Ms)) : ℝ) := by
    positivity
  rw [heq, abs_mul, abs_of_nonneg h2c]
  nlinarith [mul_le_mul_of_nonneg_left hsum h2c]

end Gateway

section Defect

/-- **GATE 3, THE BOUND FROM THE DECIMATED ROW.** SU(2) with its fundamental character, at every
coupling `β ≥ 0 with alphaD β ≤ q < 1`: the swap defect of the side `4 j + 8` is at most
`β * (393216 (4 j + 8)^12 ((q)^j / (1 - q)))`. -/
theorem swapDefect4D_le_decimated_row (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q < 1) (hβ1 : alphaD β ≤ q) :
    swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤
      β * (393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        (q ^ j / (1 - q))) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  have hcSN : Fintype.card (Site4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) =
      8 * (4 * j + 8) ^ 4 := by
    rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hcLN : Fintype.card (Link4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) =
      32 * (4 * j + 8) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]
    ring
  have hcS : (Fintype.card (Site4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) : ℝ) =
      8 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]
    push_cast
    ring
  have hcL : (Fintype.card (Link4D (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))) : ℝ) =
      32 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]
    push_cast
    ring
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D SU2Group χ t (cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7)))
            (plaqSum χ) -
        ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) (spaceSides (4 * j + 7)))
          (plaqSum χ)| ≤
      393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (q ^ j / (1 - q)) := by
    intro t ht
    have hMs : ∀ a : Fin 3, 3 ≤ spaceSides (4 * j + 7) a := fun a ↦ by
      change 3 ≤ 2 * (4 * j + 7 + 1)
      omega
    have hMsE : ∀ a : Fin 3, Even (spaceSides (4 * j + 7) a) := fun a ↦ by
      change Even (2 * (4 * j + 7 + 1))
      exact even_two_mul _
    refine le_trans (abs_defectSlope_cons_le_decimated_row hMs hMsE j ht.1 hq hq1 (le_trans (alphaD_mono ht.1 ht.2) hβ1)) ?_
    rw [hcS, hcL]
    refine le_of_eq ?_
    ring
  exact swapDefect4D_le_of_slope_bound hχ hβ (4 * j + 7) hslope

end Defect

theorem cold_window_of_row {b : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q < 1)
    (hrow : alphaD b ≤ q) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ β : ℝ, 0 ≤ β → β ≤ b →
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80 := by
  obtain ⟨j, hj⟩ := exists_decBound_le (A := b * 393216) (α := q)
    (by positivity) hq hq1
  refine ⟨32 * (4 * j + 7 + 1), fun N hN β hβ hβ' ↦ ?_⟩
  have hside : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (4 * j + 7 + 1) ≤
      1 / 80 := by
    have h := swapDefect4D_le_decimated_row j hβ hq hq1 ((alphaD_mono hβ hβ').trans hrow)
    have hC : (0 : ℝ) ≤ 393216 * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        (q ^ j / (1 - q)) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 12))
        (div_nonneg (pow_nonneg hq j) (sub_nonneg.mpr hq1.le))
    have k2 := mul_le_mul_of_nonneg_right hβ' hC
    linarith
  have hfar := carrier_far su2GaugeCarrier β (N := 4 * j + 7 + 1) (by omega) hside (M := N) hN
  exact hfar.1.trans hside

end Aperanton.SU2DecimatedInterval
