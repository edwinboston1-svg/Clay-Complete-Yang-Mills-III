import Aperanton.WilsonStressBoxAndRetention4D

/-!
# Finite Haar contractions with signed insertions

The face shift here is two in the fundamental representation. The absolute
approximation is charged to the original shifted partition on the whole torus.
-/

namespace Aperanton.FiniteHaarPriceForSignedWilsonPairs4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D (ax)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

def cut (D : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (D+1), x^k / (k.factorial : ℝ)

set_option maxHeartbeats 1000000 in
-- Convert the complex Taylor remainder and normalize both powers of the exponential.
theorem tail_bound {D : ℕ} {x : ℝ} (h : 0 ≤ x) (hd : 2 * Real.exp 1 * x ≤ D) :
    Real.exp x - cut D x ≤ (1/2 : ℝ)^D * Real.exp x := by
  let n := D+1
  have hn : 2 * Real.exp 1 * x ≤ (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith
  have h₀ : |x| / (n.succ : ℝ) ≤ 1/2 := by
    rw [abs_of_nonneg h, div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le h]
  have hc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1/2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h₀
  have hr : |Real.exp x - cut D x| ≤ |x|^n / (n.factorial : ℝ) * 2 := by
    unfold cut
    have hc' := Complex.exp_bound' hc
    rw [← Complex.ofReal_exp] at hc'
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hc'
  rw [abs_of_nonneg h] at hr
  have hs := Real.pow_div_factorial_le_exp (2 * Real.exp 1 * x) (by positivity) n
  have he : Real.exp (2 * Real.exp 1 * x) ≤ (Real.exp 1)^n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr hn
  have ht := hs.trans he
  rw [mul_pow, mul_pow, mul_assoc, mul_div_assoc] at ht
  have hu : 2^n * (x^n / (n.factorial : ℝ)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (Real.exp 1)^n by positivity)
    convert ht using 1 <;> ring
  have hv : x^n / (n.factorial : ℝ) ≤ (1/2 : ℝ)^n := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm]
    exact hu
  refine (le_abs_self _).trans (hr.trans ?_)
  calc
    _ ≤ (1/2 : ℝ)^n * 2 := mul_le_mul_of_nonneg_right hv (by norm_num)
    _ = (1/2 : ℝ)^D := by dsimp [n]; rw [pow_succ]; ring
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr h)

theorem product_error {ι : Type*} (s : Finset ι) (x : ι → ℝ) {D : ℕ}
    (hx : ∀ i, 0 ≤ x i) (hd : ∀ i, 2 * Real.exp 1 * x i ≤ D) :
    let a := ∏ i ∈ s, Real.exp (x i)
    let b := ∏ i ∈ s, cut D (x i)
    0 ≤ b ∧ b ≤ a ∧ a-b ≤ (s.card : ℝ) * (1/2 : ℝ)^D * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    have h₁ : 0 ≤ cut D (x i) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg (hx i) _) (Nat.cast_nonneg _)
    have h₂ : cut D (x i) ≤ Real.exp (x i) := Real.sum_le_exp_of_nonneg (hx i) _
    refine ⟨mul_nonneg h₁ ih.1, mul_le_mul h₂ ih.2.1 ih.1 (Real.exp_pos _).le, ?_⟩
    have h₃ := mul_le_mul_of_nonneg_right (tail_bound (hx i) (hd i)) ih.1
    have h₄ := mul_le_mul_of_nonneg_left ih.2.2 (Real.exp_pos (x i)).le
    have h₅ := mul_le_mul_of_nonneg_left ih.2.1
      (show 0 ≤ (1/2 : ℝ)^D * Real.exp (x i) by positivity)
    linarith only [h₃,h₄,h₅]

variable {N : ℕ} [NeZero N]
local notation "Ω" => (Link4D (cube4 N) → G₂)

def arg (β : ℝ) (U : Ω) (p : Plaquette4D (cube4 N)) :=
  β * (2 + χ (plaquetteHolonomy4D U p))

def density (D : ℕ) (β : ℝ) (U : Ω) := ∏ p, cut D (arg β U p)

def faces (M : ℕ) [NeZero M] := Fintype.card (Plaquette4D (cube4 M))

def shiftedZ (M : ℕ) [NeZero M] (β : ℝ) :=
  Real.exp (β * (faces M * 2)) * wilsonPartition4D G₂ χ β (cube4 M)

def full (β : ℝ) (U : Ω) := Real.exp (β * (faces N * 2)) * wilsonBoltzmann4D χ β U

theorem full_prod (β : ℝ) (U : Ω) :
    full β U = ∏ p, Real.exp (arg β U p) := by
  unfold full wilsonBoltzmann4D wilsonAction4D arg faces
  rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]

theorem density_bound (U : Ω) {β : ℝ} (hb : 0 ≤ β) {D : ℕ}
    (hd : 8 * Real.exp 1 * β ≤ D) :
    |full β U - density D β U| ≤ (faces N : ℝ) * (1/2 : ℝ)^D * full β U := by
  have h (p : Plaquette4D (cube4 N)) : |χ (plaquetteHolonomy4D U p)| ≤ 2 := by
    simpa using abs_charPlaq_le_dim G₂ su2FundRep (plaquetteHolonomy4D U p)
  have h₁ (p) : 0 ≤ arg β U p :=
    mul_nonneg hb (by linarith [(abs_le.mp (h p)).1])
  have h₂ (p) : 2 * Real.exp 1 * arg β U p ≤ D := by
    have ht : arg β U p ≤ β*4 :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h p)).2]) hb
    linarith only [hd, mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * Real.exp 1 by positivity)]
  obtain ⟨_,hu,he⟩ := product_error Finset.univ _ h₁ h₂
  rw [full_prod, density, abs_of_nonneg (sub_nonneg.mpr hu)]
  rw [Finset.card_univ] at he
  exact he

def Q (D : ℕ) (β : ℝ) (F : Ω → ℝ) : ℝ :=
  ∫ U, density D β U * F U ∂linkHaar4D G₂ (cube4 N)

theorem shiftedZ_pos (M : ℕ) [NeZero M] (β : ℝ) : 0 < shiftedZ M β :=
  mul_pos (Real.exp_pos _)
    (wilsonPartition4D_pos G₂ (continuous_charPlaq G₂ su2FundRep) β _)

set_option maxHeartbeats 1000000 in
-- Elaborate the common Haar integrability proofs and both partition normalizations.
theorem haar_price {β C : ℝ} (hb : 0 ≤ β) {D : ℕ} (hd : 8 * Real.exp 1 * β ≤ D)
    {F : Ω → ℝ} (hf : Continuous F) (hC : ∀ U, |F U| ≤ C) :
    |ymExpect4D G₂ χ β (cube4 N) F - Q D β F / shiftedZ N β| ≤
      C * (faces N : ℝ) * (1/2 : ℝ)^D := by
  have hw : Continuous (full (N := N) β) :=
    continuous_const.mul (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β)
  have hp : Continuous (density (N := N) D β) := by
    unfold density cut arg
    refine continuous_finsetProd _ fun p _ ↦ continuous_finsetSum _ fun k _ ↦ ?_
    have ht := (continuous_charPlaq G₂ su2FundRep).comp (continuous_plaquetteHolonomy4D G₂ p)
    exact ((continuous_const.mul (continuous_const.add ht)).pow k).div_const _
  let μ := linkHaar4D G₂ (cube4 N)
  have hwz : (∫ U : Ω, full β U ∂μ) = shiftedZ N β := by
    unfold full shiftedZ wilsonPartition4D
    rw [integral_const_mul]
  have hie : ymExpect4D G₂ χ β (cube4 N) F = (∫ U, full β U * F U ∂μ) / shiftedZ N β := by
    unfold ymExpect4D full shiftedZ
    simp_rw [mul_assoc]
    rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have iw : Integrable (fun U : Ω ↦ full β U * F U) μ :=
    integrable_continuous_linkHaar4D G₂ (hw.mul hf)
  have ip : Integrable (fun U : Ω ↦ density D β U * F U) μ :=
    integrable_continuous_linkHaar4D G₂ (hp.mul hf)
  rw [hie, Q, ← sub_div, abs_div, abs_of_pos (shiftedZ_pos N β),
    div_le_iff₀ (shiftedZ_pos N β),
    ← integral_sub iw ip, ← hwz, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (iw.sub ip).abs
    ((integrable_continuous_linkHaar4D G₂ hw).const_mul _) ?_)
  intro U
  change |full β U * F U - density D β U * F U| ≤ _ * full β U
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul (density_bound U hb hd) (hC U) (abs_nonneg _)
    ((abs_nonneg _).trans (density_bound U hb hd))).trans_eq (by ring)

omit [NeZero N] in
theorem mark_bound (o : Channel) (z : Site4D (cube4 N)) (U : Ω) : |mark o z U| ≤ 1 := by
  have h₀ : χ 1 = 2 := by
    unfold charPlaq ContUnitaryRep.char su2FundRep
    simp [Matrix.trace, Matrix.diag]
  have hc : ∀ g, |χ g| ≤ χ 1 := by
    intro g
    rw [h₀]
    simpa using abs_charPlaq_le_dim G₂ su2FundRep g
  cases o with
  | pseudo => exact abs_plaqDualPseudoscalarField_le χ hc (by rw [h₀]; norm_num) z U
  | stress =>
    let a (e : Fin 4 → Bool) (i : Fin 4) :=
      curvBilinear χ (orientedCornerPlaq U z e 0 i) (orientedCornerPlaq U z e 1 i)
    have ha (e : Fin 4 → Bool) (i : Fin 4) : |a e i| ≤ 4 := by
      have h := abs_curvBilinear_le χ hc (orientedCornerPlaq U z e 0 i)
        (orientedCornerPlaq U z e 1 i)
      rw [h₀] at h
      exact h.trans (by norm_num)
    have he (e : Fin 4 → Bool) : |∑ i, a e i| ≤ 8 := by
      have h1 : a e 0 = 0 := by simp [a]
      have h2 : a e 1 = 0 := by
        unfold a
        rw [orientedCornerPlaq_self, curvBilinear_one_right χ (charPlaq_inv G₂ su2FundRep)]
      rw [Fin.sum_univ_four,h1,h2,zero_add,zero_add]
      exact (abs_add_le _ _).trans ((add_le_add (ha e 2) (ha e 3)).trans (by norm_num))
    change |plaqStressTensorField χ 0 1 z U| ≤ 1
    rw [plaqStressTensorField, ite_eq_right (by decide : (0 : Fin 4) ≠ 1), h₀, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 64*2), div_le_one (by norm_num)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun e _ ↦ he e)).trans ?_)
    norm_num [Finset.sum_const, Fintype.card_fun]

omit [NeZero N] in
theorem mark_cont (o : Channel) (z : Site4D (cube4 N)) : Continuous (mark o z) := by
  cases o with
  | pseudo => exact continuous_plaqDualPseudoscalarField (continuous_charPlaq G₂ su2FundRep) z
  | stress => exact continuous_plaqStressTensorField (continuous_charPlaq G₂ su2FundRep) 0 1 z

def pairQ (D : ℕ) (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (x : SiteZ4) :=
  -Q D β (fun U ↦ mark o z U * mark o (atSite z x) U)

theorem price_pair (o : Channel) (z : Site4D (cube4 N)) (x : SiteZ4)
    {β : ℝ} (hb : 0 ≤ β) {D : ℕ} (hd : 8 * Real.exp 1 * β ≤ D) :
    |signal o β z x - β^2 * pairQ D o β z x / shiftedZ N β| ≤
      β^2 * (faces N : ℝ) * (1/2 : ℝ)^D := by
  have hp (U : Ω) : |mark o z U * mark o (atSite z x) U| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mark_bound _ _ _)).trans (mark_bound _ _ _)
  have h := haar_price hb hd ((mark_cont o z).mul (mark_cont o (atSite z x))) hp
  unfold signal pairQ
  rw [mul_neg, neg_div, neg_sub_neg, abs_sub_comm, mul_div_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  convert mul_le_mul_of_nonneg_left h (sq_nonneg β) using 1
  ring

def lateQ (D : ℕ) (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (w : ℕ) :=
  (∑ i ∈ Finset.range w, pairQ D o β z (ax (↑(264*w+2*i+1 : ℕ)))) / w

/-- Same degree and shifted normalizer in every row. -/
theorem price_late (o : Channel) (z : Site4D (cube4 N)) {w : ℕ} (hw : 0 < w)
    {β : ℝ} (hb : 0 ≤ β) {D : ℕ} (hd : 8 * Real.exp 1 * β ≤ D) :
    |late o β z w - β^2 * lateQ D o β z w / shiftedZ N β| ≤
      β^2 * (faces N : ℝ) * (1/2 : ℝ)^D := by
  let d (i : ℕ) := ax (↑(264*w+2*i+1 : ℕ))
  have h := Finset.sum_le_sum (s := Finset.range w) (fun i _ ↦ price_pair o z (d i) hb hd)
  have h' := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h'
  unfold late lateQ
  rw [← mul_div_assoc, div_right_comm (β^2 * _) (w : ℝ), ← sub_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < w), div_le_iff₀ (by positivity), mul_comm _ (w : ℝ)]
  exact h'

open Aperanton.WilsonStressBoxAndRetention4D
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le sq_infNorm_le_normSq)

def priced (D : ℕ) (o : Channel) (β : ℝ) (z : Site4D (cube4 N)) (x : SiteZ4) :=
  β^2 * pairQ D o β z x / shiftedZ N β

def allowance (M D w : ℕ) [NeZero M] (β : ℝ) :=
  (1024 * (w : ℝ))^8 * (β^2 * (faces M : ℝ) * (1/2 : ℝ)^D)

theorem perturb {a x y c B E δ : ℝ} (ha : 0 ≤ a) (hb : a ≤ B)
    (hx : |a * x - c| ≤ δ) (hy : |x - y| ≤ E) :
    |a*y-c| ≤ δ + B * E := by
  rw [show a*y-c = (a*x-c) - a*(x-y) by ring]
  refine (abs_sub _ _).trans (add_le_add hx ?_)
  rw [abs_mul, abs_of_nonneg ha]
  exact mul_le_mul hb hy (abs_nonneg _) (ha.trans hb)

/-- A single degree works for all the selected comparisons. The bound is on
the signed contractions themselves. Only the old width enters the error price. -/
theorem finite_retained (o : Channel) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ T : ℕ, ∀ {M m w D : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 0 < w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ ε/2 * coeff o →
      ∀ z : Site4D (cube4 M), 0 < lateQ D o β z w ∧
        (1-ε) * lateQ D o β z w ≤ 256 * (1+ε) * lateQ D o β z (2*w) := by
  obtain ⟨T,hT⟩ := axial o (show 0 < ε/2 by positivity)
  refine ⟨T, ?_⟩
  intro M m w D _ β hM hm hw ht hs hb hd heD z
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h (r : ℕ) (hr : 0 < r) (h₁ : 128*w ≤ r) (h₂ : r+1 ≤ 8*(128*w)) :
      |(r : ℝ)^8 * priced D o β z (ax r) - coeff o| ≤ ε * coeff o := by
    have hu : (r : ℝ) ≤ 1024 * (w : ℝ) := by exact_mod_cast (by omega : r ≤ 1024*w)
    have h₃ := perturb (by positivity) (pow_le_pow_left₀ (by positivity) hu 8)
      (hT hM hm ht hs hb z r hr h₁ h₂) (price_pair o z (ax r) hp.le hd)
    unfold allowance at heD
    exact h₃.trans (by linarith only [heD])
  have hq (b : ℕ) : oddRow (priced D o β z) b = (β^2 / shiftedZ M β) * lateQ D o β z b := by
    unfold oddRow priced lateQ
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  obtain ⟨hu,hv⟩ := retain_of he he' (coeff_pos o) hw (priced D o β z) h
  rw [hq] at hu
  rw [hq, hq] at hv
  have hn := div_pos (pow_pos hp 2) (shiftedZ_pos M β)
  refine ⟨pos_of_mul_pos_right hu hn.le, le_of_mul_le_mul_left ?_ hn⟩
  linarith only [hv]

def contracts (D : ℕ) (o : Channel) (βs : ℕ → ℝ) (m w : ℕ)
    (z : Site4D (cube4 N)) (i : ℕ) := lateQ D o (βs m) z (2^i*w)

theorem finite_mask (o : Channel) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ T : ℕ, ∀ {M l m j w D : ℕ} [NeZero M] (βs : ℕ → ℝ) (z : Site4D (cube4 M))
      (A : Finset ℕ), M = 2*l → 2 ≤ l → 0 < w → A ⊆ Finset.range (m-j) →
      8 * Real.exp 1 * βs m ≤ D →
      (∀ i ∈ A, T ≤ 128*(2^i*w) ∧ 16*(128*(2^i*w))^36 ≤ M ∧
        ((128*(2^i*w) : ℕ) : ℝ)^300 ≤ βs m ∧
        allowance M D (2^i*w) (βs m) ≤ ε/2 * coeff o) →
      (∀ i ∈ A, 1/2 ≤ drift o βs m i * (1-ε) / (1+ε)) →
      (∀ i ∈ A, 1/2 ≤ ratio (contracts D o βs m w z) (drift o βs m) i) ∧
      (∏ i ∈ A, contracts D o βs m w z i) ≤
        (∏ i ∈ A, ((1+ε)/(drift o βs m i * (1-ε)))) *
        ∏ i ∈ A, (256 * drift o βs m i * contracts D o βs m w z (i+1)) := by
  obtain ⟨T,hT⟩ := finite_retained o he he'
  refine ⟨T, ?_⟩
  intro M l m j w D _ βs z A hM hl hw _ hd hpow hc
  have h (i : ℕ) (hi : i ∈ A) :=
    hT hM hl (by positivity : 0 < 2^i*w) (hpow i hi).1 (hpow i hi).2.1
      (hpow i hi).2.2.1 hd (hpow i hi).2.2.2 z
  refine masked (u := contracts D o βs m w z) (g := drift o βs m) (e := fun _ ↦ ε) A
    (fun i hi ↦ (h i hi).1) ?_ (fun _ _ ↦ he.le) ?_ hc
  · intro i _
    cases o <;> simp only [drift] <;> positivity
  · intro i hi
    unfold contracts
    rw [pow_succ', mul_assoc 2]
    exact (h i hi).2

set_option maxHeartbeats 1000000 in
-- The tensor comparison uses fourth powers of two bounds on the lattice norm.
/-- Exact early-row box with each pair multiplied by the same positive β²/Z₊.
The 1/100 pays the 1/96 comparison, including the two in the predictor loss. -/
theorem finite_stress :
    ∃ T : ℕ, ∀ {M m w D : ℕ} [NeZero M] {β : ℝ}, M = 2*m → 2 ≤ m → 0 < w →
      T ≤ 128*w → 16*(128*w)^36 ≤ M → ((128*w : ℕ) : ℝ)^300 ≤ β →
      8 * Real.exp 1 * β ≤ D → allowance M D w β ≤ coeff .stress / 20000 →
      ∀ z : Site4D (cube4 M), let F := priced D .stress β z
      0 < earlyOf F w ∧ earlyOf F w - displacedOf F w ≤ (1/100) * earlyOf F w ∧
        2 * (earlyOf F w - displacedOf F w) < earlyOf F w / 48 := by
  obtain ⟨T,hT⟩ := su2_offdiag_pair_law
    (show 0 < coeff .stress / 20000 from div_pos (coeff_pos _) (by norm_num))
  refine ⟨T, ?_⟩
  intro M m w D _ β hM hm hw ht hs hb hd heD z
  refine stress_rows_of hw (priced D .stress β z) ?_
  intro x hx hx'
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h₀ := hT hM hm ht hs hb z (by omega : 128*w ≤ infNormZ4 x) (by omega)
  have h₁ : (infNormZ4 x : ℝ) ≤ 256 * (w : ℝ) := by exact_mod_cast hx'
  have h₂ : 0 ≤ normSq x := (sq_nonneg _).trans (sq_infNorm_le_normSq x)
  have h₃ : normSq x ≤ (1024 * (w : ℝ))^2 := by
    linarith only [normSq_le x, pow_le_pow_left₀ (by positivity) h₁ 2, sq_nonneg (w : ℝ)]
  have h₄ : |-signal .stress β z x - -priced D .stress β z x| ≤
      β^2 * (faces M : ℝ) * (1/2 : ℝ)^D := by
    rw [neg_sub_neg, abs_sub_comm]
    exact price_pair .stress z x hp.le hd
  rw [signal_eq, neg_neg] at h₄
  have h₅ := pow_le_pow_left₀ h₂ h₃ 4
  rw [← pow_mul] at h₅
  refine (perturb (by positivity) h₅ h₀ h₄).trans ?_
  unfold allowance at heD
  norm_num only [Nat.reduceMul]
  linarith only [heD]

end
end Aperanton.FiniteHaarPriceForSignedWilsonPairs4D
