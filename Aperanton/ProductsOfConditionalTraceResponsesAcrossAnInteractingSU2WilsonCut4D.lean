/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
import Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Mean square of products of conditional responses on a Wilson cut

Each link is tested in two trace directions depending continuously on the whole
configuration. To integrate their product, charge all incident plaquettes at once.
A normal link uses six faces. A shared face carries two charges in the same
reflection-plane exponential moment. The mean square decays by a factor
3/5 per link at all nonnegative couplings and by 49/1250 at couplings
at least 72. The final estimate retains a signed observable inside the
same expectation.
-/
set_option autoImplicit false

namespace Aperanton.WilsonConditionalResponse

open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe (ymExpect4D_sum ymExpect4D_const)
open Aperanton.BondMoveDecimation4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_mono ymExpect4D_const_mul ymExpect4D_add)

noncomputable section

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {β : ℝ}
local notation "X" => (Link4D N → G)
local notation "E" => ymExpect4D G χ β N

/-- Half the coupling times the conditional variance of the displaced trace.
The second character is the square of the trace minus one. -/
def response (β : ℝ) (e : Link4D N) (U : X) (w : G) : ℝ :=
  β / 2 * (1 + second (bond β e U) w - first (bond β e U) w ^ 2)

def energy (β : ℝ) (e : Link4D N) (U : X) : ℝ :=
  β * (12 - stapleEnergy χ U e (U e))

theorem response_cont (β : ℝ) (e : Link4D N) {w : X → G} (hw : Continuous w) :
    Continuous (fun U ↦ response β e U (w U)) := by
  have ha : Continuous (fun U ↦ first (bond β e U) (w U)) :=
    continuous_integral_compact μH _ ((bond_cont β e).mul
      (continuous_chi.comp ((hw.comp continuous_fst).mul continuous_snd)))
  have hb : Continuous (fun U ↦ second (bond β e U) (w U)) :=
    continuous_integral_compact μH _ ((bond_cont β e).mul
      (adj_cont.comp ((hw.comp continuous_fst).mul continuous_snd)))
  exact continuous_const.mul ((continuous_const.add hb).sub (ha.pow 2))

/-- The heat-bath response on every exterior, including zero staple. -/
theorem local_estimate (hN : ∀ i, 2 ≤ N i) (hβ : 0 ≤ β)
    (e : Link4D N) (U : X) (w : G) :
    0 ≤ response β e U w ∧ response β e U w ≤ β / 2 ∧
      0 ≤ energy β e U ∧
      β * (12 * response β e U w - 2) ≤ energy β e U * response β e U w := by
  obtain ⟨r,v,hr,hr',hp⟩ := staple_pole hN U e
  have he : bond β e U = shifted (β * r) v := by
    funext g
    have ha (y : G) : Real.exp (β * stapleEnergy χ U e y) = weight (β * r) (v * y) := by
      rw [hp, weight, mul_assoc]
    unfold bond
    rw [cond_eq]
    simp_rw [ha]
    rw [integral_mul_left_eq_self]
    rfl
  let z := 2 * (β * r)
  have hz : 0 ≤ z := by unfold z; positivity
  have hq := vq_pos z
  obtain ⟨h1, _, h2, _⟩ := normalised_bounds hz
  have hm : vm z ≤ 1 := by nlinarith only [h1, hq, sq_nonneg (vm z - 1)]
  have hs : stapleEnergy χ U e (U e) ≤ 2 * r := by
    rw [hp, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (su2_abs_charPlaq_le_two _)) hr
  have hv : response β e U w =
      β / 2 * (4 * vq z + (1 - 4 * vq z - vm z ^ 2) * χ (w * v⁻¹) ^ 2) := by
    have h := shifted_pair (β * r) v
    rw [response, he, h.one, h.two, spin_one_exact, spin_two_exact, adj]
    unfold vm vq z
    ring
  have hh := sq_le_sq.mpr ((su2_abs_charPlaq_le_two (w * v⁻¹)).trans (le_abs_self _))
  have h0 : 0 ≤ response β e U w := by
    rw [hv]
    apply mul_nonneg (by positivity)
    linarith only [h1, mul_le_mul_of_nonpos_left hh h2]
  have hx : response β e U w ≤ β / 2 * (4 * vq z) := by
    rw [hv]
    exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _))) (by positivity)
  have hxr := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * r by positivity)
  rw [vm_eq] at hm
  unfold z at hxr hm
  have hu : 2 * r * response β e U w ≤ 2 := by linarith only [hm, hxr]
  refine ⟨h0, hx.trans (mul_le_of_le_one_right (by positivity)
    (by linarith only [vq_le z])), mul_nonneg hβ (by linarith only [hs, hr']), ?_⟩
  unfold energy
  have he' := (mul_le_mul_of_nonneg_right hs h0).trans hu
  linarith only [mul_le_mul_of_nonneg_left he' hβ]

private def faces (e : Link4D N) :=
  Finset.univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p)

private lemma six (hN : ∀ i, 2 ≤ N i) (e : Link4D N) : (faces e).card = 6 := by
  rw [show faces e = linkStaplePlaquettes N e by
    ext p
    simp only [faces, mem_filter, mem_univ, true_and, mem_linkStaplePlaquettes_iff]]
  exact card_linkStaplePlaquettes hN e

private def cost (β : ℝ) (p : Plaquette4D N) (U : X) :=
  β * (2 - χ (plaquetteHolonomy4D U p))

omit [∀ i, NeZero (N i)] in
private lemma cost_cont (β : ℝ) (p : Plaquette4D N) : Continuous (cost β p) :=
  continuous_const.mul (continuous_const.sub
    (continuous_chi.comp (continuous_plaquetteHolonomy4D G p)))

private lemma energy_eq (hN : ∀ i, 2 ≤ N i) (β : ℝ) (e : Link4D N) :
    energy β e = fun U ↦ ∑ p ∈ faces e, cost β p U := by
  funext U
  simp only [energy, cost, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, six hN, nsmul_eq_mul, Nat.cast_ofNat, stapleEnergy,
    Function.update_eq_self]
  unfold faces
  ring

private lemma energy_cont (hN : ∀ i, 2 ≤ N i) (β : ℝ) (e : Link4D N) :
    Continuous (energy β e) := by
  rw [energy_eq hN]
  exact continuous_finsetSum _ (fun i _ ↦ cost_cont β i)

variable {m : Fin 4 → ℕ}

omit [∀ i, NeZero (N i)] in
private lemma two (hN : ∀ i, N i = 2 * m i) (hm : ∀ i, 2 ≤ m i) :
    ∀ i, 2 ≤ N i := by
  intro i
  rw [hN i]
  have := hm i
  omega

private lemma moment_bounds (hN : ∀ i, N i = 2 * m i) (hm : ∀ i, 2 ≤ m i)
    (hβ : 0 < β) (e : Link4D N) :
    E (energy β e) ≤ 12 ∧ E (fun U ↦ energy β e U ^ 2) ≤ 324 := by
  have ht := two hN hm
  have h1 (p : Plaquette4D N) : E (cost β p) ≤ 2 :=
    su2_plaquette_deficit_mean_le_two_4D (p := p) p.2.1.1 (Or.inl rfl)
      (hN _) (hm _) hβ
  have h2 (p : Plaquette4D N) : E (fun U ↦ cost β p U ^ 2) ≤ 9 := by
    refine (su2_plaquette_moment_bound_4D (p := p) p.2.1.1 (Or.inl rfl)
      (hN _) (hm _) hβ 2).trans ?_
    norm_num
    have he := Real.exp_one_gt_d9
    have hx : 4 / Real.exp 1 ≤ 3 / 2 :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [he])
    linarith only [pow_le_pow_left₀ (by positivity) hx 2]
  constructor
  · rw [energy_eq ht, ymExpect4D_sum continuous_chi β _ _ (fun p _ ↦ cost_cont β p)]
    refine (Finset.sum_le_sum (fun p (_ : p ∈ faces e) ↦ h1 p)).trans ?_
    norm_num [six ht]
  · let F := fun (p : Plaquette4D N) (U : X) ↦ cost β p U ^ 2
    have hc : Continuous (fun U ↦ ∑ p ∈ faces e, F p U) :=
      continuous_finsetSum _ (fun p _ ↦ (cost_cont β p).pow 2)
    have hx (U : X) : energy β e U ^ 2 ≤ 6 * ∑ p ∈ faces e, F p U := by
      rw [energy_eq ht]
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
        six ht, Nat.cast_ofNat, mul_one, F] using
        Finset.sum_mul_sq_le_sq_mul_sq (faces e) (fun _ ↦ (1 : ℝ)) (fun p ↦ cost β p U)
    refine (ymExpect4D_mono G continuous_chi β N
      (F' := fun U ↦ 6 * ∑ p ∈ faces e, F p U) ((energy_cont ht β e).pow 2)
      (continuous_const.mul hc) hx).trans ?_
    rw [ymExpect4D_const_mul, ymExpect4D_sum continuous_chi β _ F (fun p _ ↦ (cost_cont β p).pow 2)]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      (fun p (_ : p ∈ faces e) ↦ h2 p)) (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
    norm_num [six ht]

private lemma average_quadratic (hN : ∀ i, N i = 2 * m i) (hm : ∀ i, 2 ≤ m i)
    (hβ : 0 < β) (e : Link4D N) {F : X → ℝ} (hF : Continuous F)
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hle : ∀ U, F U ≤ a + (b * energy β e U + c * energy β e U ^ 2)) :
    E F ≤ a + (b * 12 + c * 324) := by
  have hd := energy_cont (two hN hm) β e
  have h₁ : Continuous (fun U ↦ b * energy β e U) := continuous_const.mul hd
  have h₂ : Continuous (fun U ↦ c * energy β e U ^ 2) := continuous_const.mul (hd.pow 2)
  refine (ymExpect4D_mono G continuous_chi β N hF (continuous_const.add (h₁.add h₂)) hle).trans ?_
  change E (fun U ↦ a + (b * energy β e U + c * energy β e U ^ 2)) ≤ _
  rw [ymExpect4D_add G continuous_chi β N
    (F' := fun U ↦ b * energy β e U + c * energy β e U ^ 2) continuous_const (h₁.add h₂),
    ymExpect4D_const continuous_chi β, ymExpect4D_add G continuous_chi β N h₁ h₂,
    ymExpect4D_const_mul, ymExpect4D_const_mul]
  obtain ⟨h1, h2⟩ := moment_bounds hN hm hβ e
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h1 hb)
    (mul_le_mul_of_nonneg_left h2 hc))

theorem wilson_response (hN : ∀ i, N i = 2 * m i) (hm : ∀ i, 2 ≤ m i)
    (hβ : 0 < β) (e : Link4D N) {w : X → G} (hw : Continuous w) :
    E (fun U ↦ response β e U (w U)) ≤ 2 / 3 ∧
    β * (E (fun U ↦ response β e U (w U)) - 1 / 6) ≤ 31 / 24 ∧
    E (fun U ↦ response β e U (w U) ^ 2) ≤ 109 / 144 := by
  have ht := two hN hm
  have hx (U : X) : response β e U (w U) ≤ 1 / 6 + (1 / 24) * energy β e U := by
    obtain ⟨_, hx, hd, hd'⟩ := local_estimate ht hβ.le e U (w U)
    apply le_of_mul_le_mul_left _ hβ
    linarith only [hd', mul_le_mul_of_nonneg_left hx hd]
  have hf := response_cont β e hw
  refine ⟨?_, ?_, ?_⟩
  · refine (average_quadratic hN hm hβ e hf (a := 1 / 6) (b := 1 / 24) (c := 0)
      (by norm_num) le_rfl (fun U ↦ by simpa only [zero_mul, add_zero] using hx U)).trans ?_
    norm_num
  · have h := average_quadratic hN hm hβ e (F := fun U ↦ β * response β e U (w U))
      (continuous_const.mul hf) (a := β / 6) (b := 1 / 72) (c := 1 / 288)
      (by norm_num) (by norm_num) fun U ↦ by
        obtain ⟨_, _, hd, hd'⟩ := local_estimate ht hβ.le e U (w U)
        linarith only [hd', mul_le_mul_of_nonneg_left (hx U) hd]
    rw [ymExpect4D_const_mul] at h
    linarith only [h]
  · refine (average_quadratic hN hm hβ e (hf.pow 2) (a := 1 / 36)
      (b := 1 / 72) (c := 1 / 576) (by norm_num) (by norm_num) ?_).trans (by norm_num)
    intro U
    refine (pow_le_pow_left₀ (local_estimate ht hβ.le e U (w U)).1 (hx U) 2).trans_eq ?_
    ring

/-- The trace after its actual conditional mean is subtracted. -/
def centered (f : G → ℝ) (w g : G) := χ (w * g) - first f w

theorem response_eq (β : ℝ) (e : Link4D N) (U : X) (w : G) :
    response β e U w = β / 2 *
      ∫ g, bond β e U g * centered (bond β e U) w g ^ 2 ∂μH := by
  let f := bond β e U
  let a := first f w
  have hf : Density f := bond_density β e U
  have ha : Integrable (fun g ↦ f g * adj (w * g)) μH :=
    integrable_haar (hf.cont.mul (adj_cont.comp (continuous_const_mul w)))
  have hb : Integrable (fun g ↦ f g * χ (w * g)) μH :=
    integrable_haar (hf.cont.mul (continuous_chi.comp (continuous_const_mul w)))
  have hc := (integrable_haar hf.cont).const_mul (1 + a ^ 2)
  have h (g : G) : f g * centered f w g ^ 2 =
      f g * adj (w * g) - (2 * a) * (f g * χ (w * g)) + (1 + a ^ 2) * f g := by
    unfold centered adj a
    ring
  change β / 2 * (1 + second f w - a ^ 2) = β / 2 * ∫ g, f g * centered f w g ^ 2 ∂μH
  simp_rw [h]
  have hab : Integrable (fun g ↦ f g * adj (w * g) -
      (2 * a) * (f g * χ (w * g))) μH := ha.sub (hb.const_mul (2 * a))
  rw [integral_add hab hc, integral_sub ha (hb.const_mul (2 * a)),
    integral_const_mul, integral_const_mul, hf.one]
  change β / 2 * (1 + second f w - a ^ 2) =
    β / 2 * (second f w - 2 * a * a + (1 + a ^ 2) * 1)
  ring

/-- The covariance of the two displaced traces in the conditional law, scaled
by half the coupling. -/
def mixed (β : ℝ) (e : Link4D N) (U : X) (w v : G) :=
  β / 2 * ∫ g, bond β e U g * (centered (bond β e U) w g * centered (bond β e U) v g) ∂μH

theorem mixed_cont (β : ℝ) (e : Link4D N) {w v : X → G} (hw : Continuous w)
    (hv : Continuous v) : Continuous (fun U ↦ mixed β e U (w U) (v U)) := by
  have hc {u : X → G} (hu : Continuous u) :
      Continuous (fun p : X × G ↦ centered (bond β e p.1) (u p.1) p.2) := by
    have hd : Continuous (fun U ↦ first (bond β e U) (u U)) :=
      continuous_integral_compact μH _ ((bond_cont β e).mul
        (continuous_chi.comp ((hu.comp continuous_fst).mul continuous_snd)))
    exact (continuous_chi.comp ((hu.comp continuous_fst).mul continuous_snd)).sub
      (hd.comp continuous_fst)
  exact continuous_const.mul (continuous_integral_compact μH _
    ((bond_cont β e).mul ((hc hw).mul (hc hv))))

theorem mixed_le (hβ : 0 ≤ β) (e : Link4D N) (U : X) (w v : G) :
    2 * |mixed β e U w v| ≤ response β e U w + response β e U v := by
  let f := bond β e U
  have hf : Density f := bond_density β e U
  have hc (u : G) : Continuous (centered f u) :=
    (continuous_chi.comp (continuous_const_mul u)).sub continuous_const
  have hi (u : G) : Integrable (fun g ↦ f g * centered f u g ^ 2) μH :=
    integrable_haar (hf.cont.mul ((hc u).pow 2))
  have hj : Integrable (fun g ↦ f g * (centered f w g * centered f v g)) μH :=
    integrable_haar (hf.cont.mul ((hc w).mul (hc v)))
  have hx : 2 * |∫ g, f g * (centered f w g * centered f v g) ∂μH| ≤
      (∫ g, f g * centered f w g ^ 2 ∂μH) + (∫ g, f g * centered f v g ^ 2 ∂μH) := by
    refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (μ := μH)
      (f := fun g ↦ f g * (centered f w g * centered f v g))) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [← integral_const_mul, ← integral_add (hi w) (hi v)]
    apply integral_mono (hj.abs.const_mul _) ((hi w).add (hi v))
    intro g
    simp only [Pi.add_apply, abs_mul, abs_of_nonneg (hf.nn g)]
    rw [mul_left_comm, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hf.nn g)
    nlinarith only [sq_nonneg (|centered f w g| - |centered f v g|),
      sq_abs (centered f w g), sq_abs (centered f v g)]
  rw [response_eq, response_eq, mixed, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / 2)]
  rw [mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

/-- A uniform square bound on the actual mixed conditional response, averaged
over the Wilson measure, with arbitrary continuously varying test directions. -/
theorem wilson_mixed_square (hN : ∀ i, N i = 2 * m i) (hm : ∀ i, 2 ≤ m i)
    (hβ : 0 < β) (e : Link4D N) {w v : X → G} (hw : Continuous w) (hv : Continuous v) :
    E (fun U ↦ mixed β e U (w U) (v U) ^ 2) ≤ 109 / 144 := by
  have hx (U : X) : 2 * mixed β e U (w U) (v U) ^ 2 ≤
      response β e U (w U) ^ 2 + response β e U (v U) ^ 2 := by
    have h := mixed_le hβ.le e U (w U) (v U)
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, sq_abs] at h'
    linarith only [h', sq_nonneg (response β e U (w U) - response β e U (v U))]
  have h := ymExpect4D_mono G continuous_chi β N
    (F := fun U ↦ 2 * mixed β e U (w U) (v U) ^ 2)
    (F' := fun U ↦ response β e U (w U) ^ 2 + response β e U (v U) ^ 2)
    (continuous_const.mul ((mixed_cont β e hw hv).pow 2))
    (((response_cont β e hw).pow 2).add ((response_cont β e hv).pow 2)) hx
  rw [ymExpect4D_const_mul, ymExpect4D_add G continuous_chi β N
    (F := fun U ↦ response β e U (w U) ^ 2)
    (F' := fun U ↦ response β e U (v U) ^ 2)
    ((response_cont β e hw).pow 2) ((response_cont β e hv).pow 2)] at h
  linarith only [h, (wilson_response hN hm hβ e hw).2.2, (wilson_response hN hm hβ e hv).2.2]


open private wilson_modified_layer_mgf_of_embedding continuous_su2QuatEmbed
  su2QuatEmbed_dist_sq_eq from Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

/-- Links normal to the reflection plane at the midpoint of axis μ. -/
def normalCut (μ : Fin 4) (l : ℕ) (e : Link4D N) : Prop :=
  e.2 = μ ∧ (e.1 μ).val = l - 1

private def useCount (T : Finset (Link4D N)) (p : Plaquette4D N) : ℕ :=
  (T.filter fun e ↦ e ∈ plaqBoundary p).card

private lemma cut_count {μ : Fin 4} {l : ℕ} {T : Finset (Link4D N)}
    (hT : ∀ e ∈ T, normalCut μ l e) (p : Plaquette4D N) :
    useCount T p ≤ 2 ∧ (¬isCrossPlaqPi4D μ l p → useCount T p = 0) := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hn : a ≠ b := ne_of_lt hab
  let R : Finset (Link4D N) :=
    {(x, μ), (shiftSite4D x (if a = μ then b else a), μ)}
  have he (e : Link4D N) (ht : e ∈ T)
      (hp : e ∈ plaqBoundary (x, ⟨(a,b), hab⟩)) :
      e ∈ R ∧ ((a = μ ∨ b = μ) ∧ (x μ).val = l - 1) := by
    have ⟨hu, hv⟩ := hT e ht
    simp only [plaqBoundary, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change a = μ at hu
      subst μ
      exact ⟨by simp [R], Or.inl rfl, hv⟩
    · change b = μ at hu
      subst μ
      refine ⟨by simp [R, hn], Or.inr rfl, ?_⟩
      simpa only [shiftSite4D, Function.update_of_ne hn.symm] using hv
    · change a = μ at hu
      subst μ
      refine ⟨by simp [R], Or.inl rfl, ?_⟩
      simpa only [shiftSite4D, Function.update_of_ne hn] using hv
    · change b = μ at hu
      subst μ
      exact ⟨by simp [R], Or.inr rfl, hv⟩
  constructor
  · refine (card_le_card (t := R) ?_).trans ?_
    · intro e h
      exact (he e (mem_filter.mp h).1 (mem_filter.mp h).2).1
    · exact (card_insert_le _ _).trans (by simp)
  · intro h
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun e he' ↦
      h (he e (mem_filter.mp he').1 (mem_filter.mp he').2).2

private lemma sum_uses (T : Finset (Link4D N)) (g : Plaquette4D N → ℝ) :
    ∑ p, (useCount T p : ℝ) * g p = ∑ e ∈ T, ∑ p ∈ faces e, g p := by
  have hu (p : Plaquette4D N) :
      (useCount T p : ℝ) * g p = ∑ e ∈ T, if e ∈ plaqBoundary p then g p else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [hu]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ (sum_filter _ _).symm

private lemma total_uses (h : ∀ i, 2 ≤ N i) (T : Finset (Link4D N)) :
    ∑ p, useCount T p = 6 * T.card := by
  have hu := sum_uses T (fun _ ↦ 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, six h, Nat.cast_ofNat] at hu
  rw [mul_comm]
  exact_mod_cast hu

private lemma count_price (k : ℕ) (hk : k ≤ 2) :
    ((1 - (k : ℝ) / 12) ^ 2)⁻¹ ≤ (6 / 5 : ℝ) ^ k := by
  interval_cases k <;> norm_num

/-- The same plaquette may be charged by two adjacent links. Its moment parameter
is the number of charges divided by d. The proof uses one joint Wilson integral. -/
private lemma cut_energy_price (h : ∀ i, 2 ≤ N i) {μ : Fin 4} {l : ℕ}
    (hN : N μ = 2 * l) (hl : 2 ≤ l) (hβ : 0 ≤ β) (T : Finset (Link4D N))
    (hT : ∀ e ∈ T, normalCut μ l e) {d price : ℝ} (hd : 2 < d)
    (hprice : ∀ k : ℕ, k ≤ 2 → ((1 - (k : ℝ) / d) ^ 2)⁻¹ ≤ price ^ k) :
    E (fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / d)) ≤
      (price ^ 6) ^ T.card := by
  classical
  have hd0 : 0 < d := by linarith
  let C := Finset.univ.filter (isCrossPlaqPi4D (N := N) μ l)
  let θ (p : Plaquette4D N) := (useCount T p : ℝ) / d
  have he (p : Plaquette4D N) (hp : p ∉ C) : useCount T p = 0 :=
    (cut_count hT p).2 fun hc ↦ hp (mem_filter.mpr ⟨mem_univ _, hc⟩)
  have hm := wilson_modified_layer_mgf_of_embedding μ hN hl continuous_chi
    (charPlaq_conj G su2FundRep) (charPlaq_inv G su2FundRep)
    (r := 2) su2QuatEmbed continuous_su2QuatEmbed su2QuatEmbed_dist_sq_eq
    β (fun _ ↦ β) (fun _ ↦ hβ) θ
    (fun p _ ↦ by unfold θ; positivity) (fun p _ ↦ by
      have hk : (useCount T p : ℝ) ≤ 2 := by exact_mod_cast (cut_count hT p).1
      unfold θ
      exact (div_lt_one hd0).mpr (hk.trans_lt hd))
  have h1 : χ 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hs (U : X) : ∑ p ∈ C, θ p * (β * (χ 1 - χ (plaquetteHolonomy4D U p))) =
      (∑ e ∈ T, energy β e U) / d := by
    rw [h1, Finset.sum_subset (subset_univ C) (fun p _ hp ↦ by simp [θ, he p hp])]
    calc
      _ = (∑ p, (useCount T p : ℝ) * cost β p U) / d := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun p _ ↦ ?_
        unfold θ cost
        ring
      _ = _ := by rw [sum_uses T (fun p ↦ cost β p U)]; simp only [energy_eq h]
  dsimp only at hm
  simp only [ite_self, ← Finset.mul_sum] at hm
  change E (fun U ↦ Real.exp (∑ p ∈ C, θ p * (β * (χ 1 - χ (plaquetteHolonomy4D U p))))) ≤
    ∏ p ∈ C, ((1 - θ p) ^ 2)⁻¹ at hm
  simp_rw [hs] at hm
  apply hm.trans
  refine (prod_le_prod₀ (s := C) (g := fun p ↦ price ^ useCount T p)
    (f := fun p ↦ ((1 - θ p) ^ 2)⁻¹) (fun p _ ↦ by positivity)
    (fun p _ ↦ hprice _ (cut_count hT p).1)).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, sum_subset (subset_univ C) (fun p _ hp ↦ he p hp),
    total_uses h, pow_mul]


private lemma mixed_exp (h : ∀ i, 2 ≤ N i) (hβ : 0 ≤ β) (e : Link4D N)
    (U : X) (w v : G) :
    mixed β e U w v ^ 2 ≤ Real.exp (-(5 / 3)) * Real.exp (energy β e U / 12) := by
  have he (z : G) : response β e U z ≤ 1 / 6 + energy β e U / 24 := by
    obtain ⟨_, hx, hd, hd'⟩ := local_estimate h hβ e U z
    rcases hβ.eq_or_lt with hb | hb
    · linarith only [hb, hx, hd]
    apply le_of_mul_le_mul_left _ hb
    linarith only [hd', mul_le_mul_of_nonneg_left hx hd]
  have hm : |mixed β e U w v| ≤ Real.exp (energy β e U / 24 - 5 / 6) := by
    linarith only [mixed_le hβ e U w v, he w, he v,
      Real.add_one_le_exp (energy β e U / 24 - 5 / 6)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, sq (Real.exp _), ← Real.exp_add] at hsq
  rw [← Real.exp_add]
  exact hsq.trans_eq (congrArg Real.exp (by ring))

private lemma small_price :
    Real.exp (-(5 / 3)) * (6 / 5 : ℝ) ^ 6 ≤ 3 / 5 := by
  have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (5 / 96) + 1)
    (Real.add_one_le_exp (5 / 96)) 32
  rw [← Real.exp_nat_mul, show (32 : ℕ) * (5 / 96 : ℝ) = 5 / 3 by norm_num] at hb
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith only [hb]

private lemma mixed_exp_large (h : ∀ i, 2 ≤ N i) (hb : 72 ≤ β) (e : Link4D N)
    (U : X) (w v : G) :
    mixed β e U w v ^ 2 ≤ 1 / 36 * Real.exp (energy β e U / 36) := by
  have hβ : 0 ≤ β := by linarith
  have he (z : G) : response β e U z ≤ 1 / 6 * Real.exp (energy β e U / 72) := by
    obtain ⟨hr, hx, hd, hd'⟩ := local_estimate h hβ e U z
    by_cases hh : energy β e U ≤ 6 * β
    · have hr' : response β e U z ≤ 1 / 3 := by
        apply le_of_mul_le_mul_left _ (by linarith : 0 < β)
        linarith only [hd', mul_le_mul_of_nonneg_right hh hr]
      have hv : response β e U z ≤ 1 / 6 + energy β e U / 432 := by
        apply le_of_mul_le_mul_left _ (by linarith : 0 < β)
        linarith only [hd', hd, mul_le_mul_of_nonneg_left hr' hd,
          mul_le_mul_of_nonneg_right hb hd]
      linarith only [hv, Real.add_one_le_exp (energy β e U / 72)]
    · have h6 : 216 ≤ Real.exp 6 := by
        have hg := pow_le_pow_left₀ (by positivity) (Real.exp_one_gt_d9.le) 6
        rw [← Real.exp_nat_mul] at hg
        norm_num at hg
        linarith only [hg]
      have hu := mul_le_mul h6 (Real.add_one_le_exp (energy β e U / 72 - 6))
        (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add, show 6 + (energy β e U / 72 - 6) = energy β e U / 72 by ring] at hu
      linarith only [hu, hx, hh, hb]
  have hm : |mixed β e U w v| ≤ 1 / 6 * Real.exp (energy β e U / 72) := by
    linarith only [mixed_le hβ e U w v, he w, he v]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs, mul_pow, sq (Real.exp _), ← Real.exp_add] at hsq
  exact hsq.trans_eq (by rw [show energy β e U / 72 + energy β e U / 72 =
    energy β e U / 36 by ring]; norm_num)

private lemma mixed_product (h : ∀ i, 2 ≤ N i) {μ : Fin 4} {l : ℕ}
    (hN : N μ = 2 * l) (hl : 2 ≤ l) (hβ : 0 ≤ β) (T : Finset (Link4D N))
    (hT : ∀ e ∈ T, normalCut μ l e)
    (w v : Link4D N → X → G) (hw : ∀ e, Continuous (w e)) (hv : ∀ e, Continuous (v e))
    {a d price : ℝ} (ha : 0 ≤ a) (hd : 2 < d)
    (hprice : ∀ k : ℕ, k ≤ 2 → ((1 - (k : ℝ) / d) ^ 2)⁻¹ ≤ price ^ k)
    (hexp : ∀ e : Link4D N, ∀ U : X, ∀ w v : G,
      mixed β e U w v ^ 2 ≤ a * Real.exp (energy β e U / d)) :
    E (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2) ≤ (a * price ^ 6) ^ T.card := by
  have hf : Continuous (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2) :=
    (continuous_finsetProd _ fun e _ ↦ mixed_cont β e (hw e) (hv e)).pow 2
  have hg : Continuous (fun U ↦ Real.exp ((∑ e ∈ T, energy β e U) / d)) :=
    ((continuous_finsetSum _ fun e _ ↦ energy_cont h β e).div_const _).rexp
  have he (U : X) :
      (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2 ≤
      a ^ T.card * Real.exp ((∑ e ∈ T, energy β e U) / d) := by
    rw [← prod_pow, sum_div, Real.exp_sum, ← Finset.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun e _ ↦ sq_nonneg _) (fun e _ ↦ hexp e U _ _)
  have hu := ymExpect4D_mono G continuous_chi β N
    (F' := fun U ↦ a ^ T.card * Real.exp ((∑ e ∈ T, energy β e U) / d))
    hf (continuous_const.mul hg) he
  rw [ymExpect4D_const_mul] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (cut_energy_price h hN hl hβ T hT hd hprice)
    (pow_nonneg ha T.card)).trans ?_)
  exact (mul_pow _ _ _).symm.le

/-- A block of arbitrary distinct normal links, including nearest neighbours.
The two closing directions at each link may depend on every link of the box.
The product stays inside one expectation throughout the comparison. -/
theorem wilson_cut_contraction (h : ∀ i, 2 ≤ N i) {μ : Fin 4} {l : ℕ}
    (hN : N μ = 2 * l) (hl : 2 ≤ l) (hβ : 0 ≤ β) (T : Finset (Link4D N))
    (hT : ∀ e ∈ T, normalCut μ l e)
    (w v : Link4D N → X → G) (hw : ∀ e, Continuous (w e)) (hv : ∀ e, Continuous (v e)) :
    E (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2) ≤ (3 / 5) ^ T.card := by
  refine (mixed_product h hN hl hβ T hT w v hw hv (Real.exp_pos _).le
    (by norm_num : (2 : ℝ) < 12) count_price (mixed_exp h hβ)).trans ?_
  exact pow_le_pow_left₀ (by positivity) small_price _

/-- At large coupling the square coefficient is strictly below 1/25 per link.
This estimate allows charges on both sides of the same plaquette. -/
theorem wilson_cut_large (h : ∀ i, 2 ≤ N i) {μ : Fin 4} {l : ℕ}
    (hN : N μ = 2 * l) (hl : 2 ≤ l) (hβ : 72 ≤ β) (T : Finset (Link4D N))
    (hT : ∀ e ∈ T, normalCut μ l e)
    (w v : Link4D N → X → G) (hw : ∀ e, Continuous (w e)) (hv : ∀ e, Continuous (v e)) :
    E (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) ^ 2) ≤ (49 / 1250) ^ T.card := by
  have hp (k : ℕ) (hk : k ≤ 2) :
      ((1 - (k : ℝ) / 36) ^ 2)⁻¹ ≤ (18 / 17 : ℝ) ^ k := by
    interval_cases k <;> norm_num
  refine (mixed_product h hN hl (by linarith : 0 ≤ β) T hT w v hw hv
    (by norm_num : (0 : ℝ) ≤ 1 / 36) (by norm_num : (2 : ℝ) < 36) hp
    (mixed_exp_large h hβ)).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- The other factor can be an arbitrary signed continuous observable of the same
configuration. Cauchy–Schwarz applies after assembling the entire product. -/
theorem signed_cut_pairing (h : ∀ i, 2 ≤ N i) {μ : Fin 4} {l : ℕ}
    (hN : N μ = 2 * l) (hl : 2 ≤ l) (hβ : 0 ≤ β) (T : Finset (Link4D N))
    (hT : ∀ e ∈ T, normalCut μ l e)
    (w v : Link4D N → X → G) (hw : ∀ e, Continuous (w e)) (hv : ∀ e, Continuous (v e))
    {F : X → ℝ} (hF : Continuous F) :
    E (fun U ↦ (∏ e ∈ T, mixed β e U (w e U) (v e U)) * F U) ^ 2 ≤
      (if 72 ≤ β then 49 / 1250 else 3 / 5) ^ T.card * E (fun U ↦ F U ^ 2) := by
  have hp : Continuous (fun U ↦ ∏ e ∈ T, mixed β e U (w e U) (v e U)) :=
    continuous_finsetProd _ fun e _ ↦ mixed_cont β e (hw e) (hv e)
  have hu := IdentityCoverBallCondOPETaylorAndWardAnomaly4D.ymExpect4D_cauchy_schwarz_sq
    continuous_chi β hp hF
  refine hu.trans (mul_le_mul_of_nonneg_right ?_
    (WilsonTimeSymmetries4D.ymExpect4D_nonneg G continuous_chi β N (fun _ ↦ sq_nonneg _)))
  split
  · exact wilson_cut_large h hN hl (by assumption) T hT w v hw hv
  · exact wilson_cut_contraction h hN hl hβ T hT w v hw hv

end
end Aperanton.WilsonConditionalResponse
