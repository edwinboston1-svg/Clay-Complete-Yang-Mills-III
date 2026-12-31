/-
# One time lag of the Wilson moments
-/
import Aperanton.TheOsterwalderSchraderDatumOfTheOutsideLimitIsNotTheVacuumAlone4D
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D

set_option linter.style.header false
set_option autoImplicit false

/-!
For each positive-time separated tensor compare its centred reflected moments on the
finite tori at times `τ` and `2τ`. A common factor `0 < q < 1` on arbitrarily fine
cutoffs suffices. Different tensors may use different cutoffs. No estimates between
distinct tensors, bounds on prefactors, or estimates at a sequence of increasing
physical lags are required. Reflection positivity pulls the contraction back one step.
Translation and the span argument then give the exact rate `-log q / τ` for the
whole orthogonal complement of the vacuum.

The strict contraction is an input. The doubling estimate of root 2459 gives a
separate route via the swap defect. A box with defect below `21/200` at bounded
physical size on arbitrarily fine cutoffs suffices. The nonzero two-point function
of the outside limit forces all boxes below this threshold to have physical side
bounded below at all sufficiently fine cutoffs. In lattice units the side eventually
exceeds `exp(c β)` for each `c < 6 π² / 11`, where `β` is the library coupling.
-/

namespace Aperanton.OneTimeWilson

open Filter Topology Set
open YangMills YangMills.Wilson
open Aperanton.OutsideGap Aperanton.OutsideTimeGap Aperanton.OutsideDatum
open Aperanton.OutsidePairing Aperanton.OutsideNonTrivial Aperanton.W4Bridge
open Aperanton.OutsideAnchor Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold

noncomputable section

section Correlation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)

/-- Centred reflection form at lag `t`. -/
def corr (x : E) (t : ℝ) := D.S x (D.shift t x) - D.S x D.u0 ^ 2

theorem corr_nonneg (x : E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ corr D x t :=
  cluster_nonneg D ht x

theorem corr_shift (x : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    corr D (D.shift s x) t = corr D x (2 * s + t) := by
  unfold corr
  rw [D.shift_symm hs x D.u0, D.shift_u0 hs, D.shift_symm hs,
    ← D.shift_add ht hs, ← D.shift_add hs (add_nonneg ht hs)]
  rw [show s + (t + s) = 2 * s + t by ring]

theorem corr_anti (x : E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    corr D x t ≤ corr D x s := by
  have hd : 0 ≤ (t - s) / 2 := by linarith
  unfold corr
  rw [cluster_eq D (hs.trans hst), cluster_eq D hs,
    show t / 2 = (t - s) / 2 + s / 2 by ring,
    D.shift_add hd (show 0 ≤ s / 2 by positivity)]
  exact os_shift_contraction D hd _

theorem corr_log_convex (x : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    corr D x τ ^ 2 ≤ corr D x 0 * corr D x (2 * τ) := by
  have h := os_cauchy_schwarz D (centre D x) (D.shift τ (centre D x))
  rw [os_shift_self_eq D hτ, form_centre_shift D hτ,
    form_centre_shift D (show 0 ≤ 2 * τ by positivity), form_centre_self] at h
  unfold corr
  rw [D.shift_zero]
  simpa only [sq] using h

/-- The later comparison implies the earlier one, including zero covariance. -/
theorem corr_pullback (x : E) {τ q : ℝ} (hτ : 0 ≤ τ) (hq : 0 ≤ q)
    (h : corr D x (2 * τ) ≤ q * corr D x τ) :
    corr D x τ ≤ q * corr D x 0 := by
  have h0 := corr_nonneg D x le_rfl
  rcases (corr_nonneg D x hτ).eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg hq h0
  apply le_of_mul_le_mul_right _ hp
  calc
    corr D x τ * corr D x τ = corr D x τ ^ 2 := (sq _).symm
    _ ≤ corr D x 0 * corr D x (2 * τ) := corr_log_convex D x hτ
    _ ≤ corr D x 0 * (q * corr D x τ) := mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

/-- A single lag on the translates of one vector gives clustering of this vector. -/
theorem clusters_of_one_lag (x : E) {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) (hq1 : q < 1)
    (h : ∀ s : ℝ, 0 ≤ s →
      corr D (D.shift s x) (2 * τ) ≤ q * corr D (D.shift s x) τ) :
    Clusters D (-Real.log q / τ) x := by
  let Δ := -Real.log q / τ
  have hΔ : 0 < Δ := div_pos (neg_pos.mpr (Real.log_neg hq hq1)) hτ
  have hstep : ∀ t : ℝ, 0 ≤ t → corr D x (t + τ) ≤ q * corr D x t := by
    intro t ht
    have ht' : 0 ≤ t / 2 := by positivity
    have hu := corr_pullback D _ hτ.le hq.le (h (t / 2) ht')
    rw [corr_shift D _ ht' hτ.le, corr_shift D _ ht' le_rfl, add_zero,
      show 2 * (t / 2) = t by ring] at hu
    exact hu
  have hgrid : ∀ n : ℕ, corr D x (n * τ) ≤ corr D x 0 * Real.exp (-Δ * (n * τ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he : Real.exp (-Δ * τ) = q := by
        rw [show -Δ * τ = Real.log q by unfold Δ; rw [neg_div, neg_neg, div_mul_cancel₀ _ hτ.ne']]
        exact Real.exp_log hq
      rw [Nat.cast_succ, add_mul, one_mul, mul_add (-Δ), Real.exp_add, he]
      exact (hstep (n * τ) (by positivity)).trans <| (mul_le_mul_of_nonneg_left ih hq.le).trans_eq
        (by ring)
  refine ⟨corr D x 0 * Real.exp (Δ * τ), fun t ht => ?_⟩
  let n := ⌊t / τ⌋₊
  have hn : n * τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht hτ.le))
  have hn' : t < (n + 1 : ℝ) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
  change |corr D x t| ≤ _ * Real.exp (-Δ * t)
  rw [abs_of_nonneg (corr_nonneg D x ht), mul_assoc, ← Real.exp_add]
  refine (corr_anti D x (show 0 ≤ (n : ℝ) * τ by positivity) hn).trans ((hgrid n).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (corr_nonneg D x le_rfl)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_lt_mul_of_pos_left hn' hΔ]

end Correlation

variable {S : WilsonOS.Family}

theorem gap_of_generator_contraction (hS : WilsonOS.EuclideanAxioms S)
    {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) (hq1 : q < 1)
    (h : ∀ {n : ℕ} (f : Fin n → Point → ℝ) (hf : Separated f)
      (hp : ∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}),
      corr (outsideOSData hS) (gen f hf hp) (2 * τ) ≤
        q * corr (outsideOSData hS) (gen f hf hp) τ) :
    OSHasMassGap (outsideOSData hS) (-Real.log q / τ) := by
  let D := outsideOSData hS
  let Δ := -Real.log q / τ
  have hΔ : 0 < Δ := div_pos (neg_pos.mpr (Real.log_neg hq hq1)) hτ
  have hall : ∀ x : Vec, Clusters D Δ x := by
    rintro ⟨Φ, hΦ⟩
    refine Submodule.span_induction (p := fun Φ hΦ => Clusters D Δ ⟨Φ, hΦ⟩)
      ?_ (clusters_zero D Δ) ?_ ?_ hΦ
    · rintro _ ⟨n, f, hf, hp, rfl⟩
      apply clusters_of_one_lag D (gen f hf hp) hτ hq hq1
      intro s hs
      change corr D (shiftVec s (gen f hf hp)) (2 * τ) ≤ q * corr D (shiftVec s (gen f hf hp)) τ
      rw [shiftVec_gen hs]
      exact h _ _ _
    · intro x y hx hy h₁ h₂
      exact clusters_add D (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h₁ h₂
    · intro a x hx h₁
      exact clusters_smul D a (x := ⟨x, hx⟩) h₁
  choose K hK using hall
  exact osHasMassGap_of_cluster D hΔ K fun x {t} ht => hK x t ht


/-! ## The finite Wilson test -/

variable {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}

/-- The actual centred product on the diagonal sequence of finite Wilson tori.
The square subtracts the product's vacuum part in the limit. -/
def wilsonCorr (L M : ℕ+) (g₀ : ℝ) (K m : ℕ → ℕ+) {n : ℕ}
    (f : Fin n → Point → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  let G := specialUnitary 2
  let β := ((bareCoupling G L M (K j) g₀) ^ 2)⁻¹
  centeredMoment G L (m j) (K j) β
    (Fin.append (fun i x => f i (WilsonOS.reflect x)) (moved f t)) -
    centeredMoment G L (m j) (K j) β f ^ 2

theorem wilsonCorr_tendsto (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    (hS : WilsonOS.EuclideanAxioms S) {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f)
    (hp : ∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (wilsonCorr L M g₀ K m f t) atTop
      (𝓝 (corr (outsideOSData hS) (gen f hf hp) t)) := by
  obtain ⟨-, -, -, -, -, hconv, -⟩ := hD
  have hsep : Separated (Fin.append (fun i x => f i (WilsonOS.reflect x)) (moved f t)) := by
    refine separated_append (separated_comp_homeo hf reflectHomeo contDiff_reflect)
      (moved_separated hf t) ?_
    intro i j
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x ∈ tsupport ((f i) ∘ reflectHomeo) at hx
    rw [tsupport_comp_eq_preimage (f i) reflectHomeo] at hx
    have hl : 0 < WilsonOS.reflect x 3 := hp i hx
    have hr : 0 < x 3 := moved_pos hp ht j hy
    rw [reflect_three] at hl
    linarith
  obtain ⟨_, -, -, hpair⟩ := hconv _ _ hsep
  obtain ⟨_, -, -, hsingle⟩ := hconv _ _ hf
  rw [tensor_append_reflect] at hpair
  change Tendsto _ _ (𝓝 (formVec hS (gen f hf hp) (shiftVec t (gen f hf hp)) -
    formVec hS (gen f hf hp) vac ^ 2))
  rw [shiftVec_gen ht, formVec_gen, formVec_gen_vac]
  exact (tendsto_re_of_tendsto_ofReal hpair).sub ((tendsto_re_of_tendsto_ofReal hsingle).pow 2)

/-- With the limit clauses alone the finite-torus comparison holds asymptotically
at factor one. The open improvement is a common factor strictly below one. -/
theorem wilsonCorr_eventually_le (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f)
    (hp : ∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}) {s t ε : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hε : 0 < ε) :
    ∀ᶠ j in atTop, wilsonCorr L M g₀ K m f t j < wilsonCorr L M g₀ K m f s j + ε := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hS, -⟩ := hD'
  have h := (wilsonCorr_tendsto hD hS hf hp (hs.trans hst)).sub
    (wilsonCorr_tendsto hD hS hf hp hs)
  have hle := corr_anti (outsideOSData hS) (gen f hf hp) hs hst
  filter_upwards [h.eventually_lt_const ((sub_nonpos.mpr hle).trans_lt hε)] with j hj
  exact (sub_lt_iff_lt_add'.mp hj)

/-- The two finite-torus observations need only be comparable along arbitrarily fine cutoffs
for each test and each tolerance. The conclusion concerns every Hilbert space excitation. -/
theorem massGap_of_wilsonCorr (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    (hS : WilsonOS.EuclideanAxioms S) {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) (hq1 : q < 1)
    (h : ∀ {n : ℕ} (f : Fin n → Point → ℝ), Separated f →
      (∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}) →
      ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
        wilsonCorr L M g₀ K m f (2 * τ) j ≤ q * wilsonCorr L M g₀ K m f τ j + ε) :
    OSHasMassGap (outsideOSData hS) (-Real.log q / τ) := by
  refine gap_of_generator_contraction hS hτ hq hq1 fun f hf hp => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto_of_tendsto_of_frequently
    (wilsonCorr_tendsto hD hS hf hp (show 0 ≤ 2 * τ by positivity))
    (((wilsonCorr_tendsto hD hS hf hp hτ.le).const_mul q).add_const ε)
    (h f hf hp ε hε)

/-- If the proposed rate fails, one fixed finite product detects it at every
sufficiently fine cutoff, with a strictly positive denominator and additive margin. -/
theorem slow_tensor_of_failed_rate
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    (hS : WilsonOS.EuclideanAxioms S) {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) (hq1 : q < 1)
    (hfail : ¬ OSHasMassGap (outsideOSData hS) (-Real.log q / τ)) :
    ∃ (n : ℕ) (f : Fin n → Point → ℝ), Separated f ∧
      (∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε < wilsonCorr L M g₀ K m f τ j ∧
        q * wilsonCorr L M g₀ K m f τ j + ε < wilsonCorr L M g₀ K m f (2 * τ) j := by
  have h := mt (massGap_of_wilsonCorr hD hS hτ hq hq1) hfail
  push Not at h
  obtain ⟨n, f, hf, hp, δ, hδ, hbad⟩ := h
  refine ⟨n, f, hf, hp, δ / 2, by positivity, ?_⟩
  have hle := wilsonCorr_eventually_le hD hf hp hτ.le (show τ ≤ 2 * τ by linarith)
    (show 0 < δ / 2 by positivity)
  filter_upwards [hle, hbad] with j hj hb
  constructor
  · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hq1.le)
    nlinarith [mul_pos hq hδ]
  · linarith

/-! ## The limit forces a nonzero physical size -/

/-- Each compactly supported positive-time tensor may be shifted back a little. -/
theorem generator_shift_preimage {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f)
    (hp : ∀ i, tsupport (f i) ⊆ {x : Point | 0 < x 3}) :
    ∃ s : ℝ, 0 < s ∧ ∃ y : Vec, shiftVec s y = gen f hf hp := by
  let A := ⋃ i, tsupport (f i)
  have hA : IsCompact A := isCompact_iUnion fun i => (hf.1 i).2
  have hpos : ∀ x ∈ A, 0 < x 3 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hp i hi
  obtain ⟨s, hs, hsmall⟩ : ∃ s : ℝ, 0 < s ∧ ∀ x ∈ A, s < x 3 := by
    rcases A.eq_empty_or_nonempty with hem | hne
    · exact ⟨1, one_pos, by simp [hem]⟩
    obtain ⟨x, hx, hmin⟩ := hA.exists_isMinOn hne (continuous_apply 3).continuousOn
    have hx0 := hpos x hx
    refine ⟨x 3 / 2, by positivity, fun z hz => ?_⟩
    exact (half_lt_self hx0).trans_le (hmin hz)
  have hback : ∀ i, tsupport (moved f (-s) i) ⊆ {x : Point | 0 < x 3} := by
    intro i x hx
    change x ∈ tsupport ((f i) ∘ Homeomorph.subRight (Pi.single 3 (-s) : Point)) at hx
    rw [tsupport_comp_eq_preimage (f i) (Homeomorph.subRight (Pi.single 3 (-s) : Point))] at hx
    have h := hsmall (x - Pi.single 3 (-s)) (mem_iUnion.mpr ⟨i, hx⟩)
    simp only [Pi.sub_apply, Pi.single_eq_same] at h
    change 0 < x 3
    linarith
  refine ⟨s, hs, gen (moved f (-s)) (moved_separated hf _) hback, ?_⟩
  rw [shiftVec_gen hs.le]
  apply Subtype.ext
  rw [gen_coe, gen_coe]
  have he : moved (moved f (-s)) s = f := by
    funext i x
    simp [moved, Pi.single_neg]
  rw [he]

/-- Finite sums still have positive time clearance. No strong continuity at zero is assumed. -/
theorem shift_preimage (x : Vec) :
    ∃ s : ℝ, 0 < s ∧ ∃ y : Vec, shiftVec s y = x := by
  obtain ⟨Φ, hΦ⟩ := x
  refine Submodule.span_induction (p := fun Φ h =>
    ∃ s : ℝ, 0 < s ∧ ∃ y : Vec, shiftVec s y = ⟨Φ, h⟩) ?_ ?_ ?_ ?_ hΦ
  · rintro _ ⟨n, f, hf, hp, rfl⟩
    exact generator_shift_preimage hf hp
  · exact ⟨1, one_pos, 0, map_zero _⟩
  · rintro x y hx hy ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
    let u := min s t
    have hu : 0 < u := lt_min hs ht
    have hus : 0 ≤ s - u := sub_nonneg.mpr (min_le_left _ _)
    have hut : 0 ≤ t - u := sub_nonneg.mpr (min_le_right _ _)
    refine ⟨u, hu, shiftVec (s - u) a + shiftVec (t - u) b, ?_⟩
    rw [map_add, ← shiftVec_add hu.le hus, ← shiftVec_add hu.le hut,
      show u + (s - u) = s by ring, show u + (t - u) = t by ring]
    exact congrArg₂ (· + ·) ha hb
  · rintro c x hx ⟨s, hs, a, ha⟩
    refine ⟨s, hs, c • a, ?_⟩
    rw [map_smul]
    exact congrArg (c • ·) ha

/-- A positive two-point function prevents arbitrarily high rates on this same limit. -/
theorem upper_bound_on_gap (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    (hS : WilsonOS.EuclideanAxioms S) :
    ∃ B : ℝ, 0 < B ∧ ∀ Δ : ℝ, OSHasMassGap (outsideOSData hS) Δ → Δ ≤ B := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, -, -, h2, -⟩ := hD'
  obtain ⟨x, hx, hxx⟩ := exists_orthogonal_vector hS (fun _ hf => onePoint_eq_zero hD hf) h2
  let D := outsideOSData hS
  have h0 : 0 < corr D x 0 := by
    unfold corr
    rw [D.shift_zero]
    change 0 < formVec hS x x - formVec hS x vac ^ 2
    simpa [hx] using hxx
  obtain ⟨s, hs, y, hy⟩ := shift_preimage x
  have hpos : 0 < corr D y (2 * s) := by
    have he := corr_shift D y hs.le (le_refl (0 : ℝ))
    change corr D (shiftVec s y) _ = _ at he
    rw [hy, add_zero] at he
    exact he ▸ h0
  have hvar : 0 < corr D y 0 := hpos.trans_le (corr_anti D y le_rfl (by positivity))
  refine ⟨corr D y 0 / (2 * s * corr D y (2 * s)), by positivity, ?_⟩
  intro Δ hgap
  have h := cluster_of_massGap D hgap (show 0 ≤ 2 * s by positivity) y y
  have hvar' : 0 ≤ D.S y y - D.S y D.u0 ^ 2 := by
    simpa only [corr, D.shift_zero] using hvar.le
  rw [Real.mul_self_sqrt hvar', neg_mul, Real.exp_neg, inv_mul_eq_div,
    ← sq (D.S y D.u0)] at h
  change |corr D y (2 * s)| ≤ _ at h
  rw [abs_of_pos hpos, le_div_iff₀ (Real.exp_pos _)] at h
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    Δ * (2 * s * corr D y (2 * s)) = corr D y (2 * s) * (Δ * (2 * s)) := by ring
    _ ≤ corr D y (2 * s) * Real.exp (Δ * (2 * s)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Δ * (2 * s))]) hpos.le
    _ ≤ corr D y 0 := by simpa only [corr, D.shift_zero] using h


/-- Ten doublings carry the whole open interval below `21/200` to `1/80`.
The normalized comparison starts below `399/400` and squares at each step. -/
theorem cold_after_ten_doublings (β : ℝ) (N : ℕ)
    (h : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N < 21 / 200) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (1024 * N) ≤ 1 / 80 := by
  let A (k : ℕ) := swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (2 ^ k * N)
  have hA : ∀ k : ℕ, A k < 21 / 200 ∧ 19 / 2 * A k ≤ (399 / 400 : ℝ) ^ 2 ^ k := by
    intro k
    induction k with
    | zero =>
      have hz : A 0 < 21 / 200 := by simpa [A] using h
      refine ⟨hz, ?_⟩
      rw [pow_zero, pow_one]
      linarith
    | succ k ih =>
      have h0 : 0 ≤ A k := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg β _
      have hs : A (k + 1) ≤ 19 / 2 * A k ^ 2 := by
        unfold A
        rw [pow_succ', mul_assoc]
        exact FifteenDoubles4D.swapDefect4D_double_le SU2Group su2GaugeCarrier.rep β _ ih.1
      refine ⟨hs.trans_lt ?_, ?_⟩
      · nlinarith [ih.1]
      calc
        19 / 2 * A (k + 1) ≤ 19 / 2 * (19 / 2 * A k ^ 2) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = (19 / 2 * A k) ^ 2 := by ring
        _ ≤ ((399 / 400 : ℝ) ^ 2 ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) ih.2 2
        _ = _ := by rw [← pow_mul, pow_succ]
  have h32 : (399 / 400 : ℝ) ^ 32 ≤ 93 / 100 := by norm_num
  have h64 : (93 / 100 : ℝ) ^ 32 ≤ 19 / 160 := by norm_num
  have hf := (hA 10).2
  rw [show (2 : ℕ) ^ 10 = 32 * 32 by norm_num, pow_mul] at hf
  have hu := hf.trans ((pow_le_pow_left₀ (by positivity) h32 32).trans h64)
  change A 10 ≤ 1 / 80
  linarith

/-- The defect may approach `21/200` from below, and the good cutoff indices
may be arbitrarily sparse. The rate is in the physical units of the same limit. -/
theorem massGap_of_frequent_small_defect
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    (hS : WilsonOS.EuclideanAxioms S) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hfreq : ∃ᶠ j in atTop, ∃ N : ℕ, 0 < N ∧
      (N : ℝ) ≤ ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N < 21 / 200) :
    OSHasMassGap (outsideOSData hS) (Real.log 2 / (64 * (1024 * ℓ))) := by
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsub := outsideLimitData_subseq hD hφ
  have hlen : 0 < 1024 * ℓ := by positivity
  have hc : ColdAlong L M g₀ (fun i => K (φ i)) (1024 * ℓ) := by
    refine Filter.Eventually.of_forall fun i => ?_
    obtain ⟨N, hN, hs, h⟩ := hP i
    refine ⟨1024 * N, by positivity, ?_, cold_after_ten_doublings _ N h⟩
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hzero := gap_of_outsideLimitData _ _ _ _ _ _ _ hsub hlen hc
  exact outsideOSData_hasMassGap hS hlen (gapAlongTimeAxis_of_gapAlongAxisZero hS hzero)

/-- From the outside limit alone, every box below `21/200` at a sufficiently fine cutoff
has side strictly greater than a fixed positive length in physical units.
Even a sparse subsequence shrinking to zero would contradict the two-point function. -/
theorem physical_size_floor (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ᶠ j in atTop, ∀ N : ℕ, 0 < N →
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N < 21 / 200 →
      ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) < (N : ℝ) := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, hS, -⟩ := hD'
  obtain ⟨B, hB, hup⟩ := upper_bound_on_gap hD hS
  let ℓ := Real.log 2 / (64 * 1024 * (B + 1))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ : 0 < ℓ := by unfold ℓ; positivity
  refine ⟨ℓ, hℓ, ?_⟩
  by_contra hn
  have hfreq : ∃ᶠ j in atTop, ∃ N : ℕ, 0 < N ∧
      (N : ℝ) ≤ ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N < 21 / 200 := by
    apply Filter.not_eventually.mp at hn
    refine hn.mono fun j hj => ?_
    push Not at hj
    obtain ⟨N, hN, hc, hs⟩ := hj
    exact ⟨N, hN, hs, hc⟩
  have hbad := hup _ (massGap_of_frequent_small_defect hD hS hℓ hfreq)
  have he : Real.log 2 / (64 * (1024 * ℓ)) = B + 1 := by
    unfold ℓ
    field_simp
  rw [he] at hbad
  linarith

/-- The one-loop coefficient fixes a lower exponential growth rate in lattice units.
The conclusion is uniform over the cold sides at each sufficiently fine cutoff. -/
theorem cold_size_exponential_floor
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) (hL : 2 ≤ (L : ℕ))
    {c : ℝ} (hc : c < 6 * Real.pi ^ 2 / 11) :
    ∀ᶠ j in atTop, ∀ N : ℕ, 0 < N →
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
        (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N < 21 / 200 →
      Real.exp (c * (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2)) < N := by
  obtain ⟨ℓ, hℓ, hfloor⟩ := physical_size_floor hD
  have hAF := asymptoticFreedom_in_kernel_units L M g₀ K m v S hD
  have hK : StrictMono fun j => ((K j : ℕ)) := by
    obtain ⟨h, -⟩ := hD
    exact fun a b hab => by exact_mod_cast h hab
  have hKt : Tendsto (fun j => ((K j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK.tendsto_atTop
  have hL1 : (1 : ℝ) < ((L : ℕ) : ℝ) := by exact_mod_cast hL
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr := div_pos (Real.log_pos hL1) h2
  have hden := hKt.atTop_mul_const hr
  have ha := (hAF.const_mul c).sub ((tendsto_const_nhds (x := Real.log ℓ)).div_atTop hden)
  have hlt : c * Klitys.su2OneLoopStep - 0 < Real.log 2 := by
    rw [sub_zero, Klitys.su2OneLoopStep_eq, ← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 11)).mp hc) h2]
  filter_upwards [hfloor, ha.eventually (gt_mem_nhds hlt)] with j hj h
  intro N hN hbox
  refine lt_trans ?_ (hj N hN hbox)
  have hKj : (0 : ℝ) < ((K j : ℕ) : ℝ) := by exact_mod_cast (K j).pos
  have hL0 := zero_lt_one.trans hL1
  change c * ((((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) /
      (((K j : ℕ) : ℝ) * (Real.log ((L : ℕ) : ℝ) / Real.log 2))) -
      Real.log ℓ / (((K j : ℕ) : ℝ) * (Real.log ((L : ℕ) : ℝ) / Real.log 2)) < Real.log 2 at h
  rw [← mul_div_assoc, ← sub_div, div_lt_iff₀ (mul_pos hKj hr)] at h
  rw [← Real.lt_log_iff_exp_lt (by positivity), Real.log_mul hℓ.ne'
    (pow_pos hL0 _).ne', Real.log_pow]
  rw [show Real.log 2 * (((K j : ℕ) : ℝ) * (Real.log ((L : ℕ) : ℝ) / Real.log 2)) =
    ((K j : ℕ) : ℝ) * Real.log ((L : ℕ) : ℝ) by field_simp] at h
  linarith

/-- The outside continuum statement by itself requires arbitrarily high couplings
at which *every* positive side up to the indicated exponential size misses the
open threshold. This is a restriction on a proposed uniform cold scale. -/
theorem hot_up_to_exponential_size (hOut : ContinuumLimitFor (specialUnitary 2))
    {c : ℝ} (hc : c < 6 * Real.pi ^ 2 / 11) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ ∀ N : ℕ, 0 < N → (N : ℝ) ≤ Real.exp (c * β) →
      21 / 200 ≤ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N := by
  obtain ⟨L₀, h⟩ := outsideLimitData_of_continuumLimitFor hOut
  let L : ℕ+ := ⟨2 * L₀ + 3, by omega⟩
  have hodd : Odd (L : ℕ) := ⟨L₀ + 1, by change 2 * L₀ + 3 = 2 * (L₀ + 1) + 1; omega⟩
  have hge : L₀ ≤ (L : ℕ) := by change L₀ ≤ 2 * L₀ + 3; omega
  have h2 : 2 ≤ (L : ℕ) := by change 2 ≤ 2 * L₀ + 3; omega
  obtain ⟨M, δ, -, hδ, hmain⟩ := h L hodd hge
  obtain ⟨K, m, v, S, hD⟩ := hmain (δ / 2) ⟨by positivity, by linarith⟩
  have hβ := outside_couplings_tendsto_atTop L M (δ / 2) K m v S hD h2
  obtain ⟨j, hj, hN⟩ := ((hβ.eventually_ge_atTop B).and
    (cold_size_exponential_floor hD h2 hc)).exists
  exact ⟨_, hj, fun N hn hs => le_of_not_gt fun ha => (hN N hn ha).not_ge hs⟩

end

end Aperanton.OneTimeWilson

