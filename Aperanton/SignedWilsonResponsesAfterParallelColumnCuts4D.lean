/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactCurvedWilsonHessianAndParamagneticSplit4D
import Aperanton.LinkForceSchwingerDyson4D
import Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D

/-!
# The two pinned Wilson responses after a family of column cuts

Use the same actual trial, fixed raw prefix and tilted source as root 2938.
For both child probabilities estimate the error from the product of the
column multipliers of the preceding module. Keep the inserted score fixed.
The estimate is about the change of two normalized integrals, including
the changed ordinary center. No derivative of a multiplier is taken.

The application to a geometry with free columns requires identifying its
Haar integrals with the line kernels. The bound below holds for arbitrary
continuous product multipliers made from the Wilson kernels, even when
their parameters are correlated through the rest of the retained field.
It leaves the size of the changed signed response open.
-/

namespace Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.Peristrophe
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.TheJointSeparatingLayerAtAWilsonPivot4D (W W_cont W_pos score score_cont)
open Aperanton.NormalizedWilsonColumnCutsAtOneTrial4D

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

section Child

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]

def likelihood (p q f : Y → ℝ) := mean μ q f - mean μ p f

def signed (p q X f : Y → ℝ) := covariance μ p f X - likelihood μ p q f

theorem response_change {p q r f X : Y → ℝ} {A B δ : ℝ}
    (cp : Continuous p) (cq : Continuous q) (cr : Continuous r)
    (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (hr : ∀ y, 0 < r y)
    (cf : Continuous f) (hf : ∀ y, |f y| ≤ A)
    (cx : Continuous X) (hx : ∀ y, |X y| ≤ B)
    (hc : ∀ y, |r y - 1| ≤ δ) :
    let p' := fun y ↦ p y * r y
    let q' := fun y ↦ q y * r y
    |likelihood μ p q f - likelihood μ p' q' f| ≤ 4 * δ * A ∧
    |signed μ p q X f - signed μ p' q' X f| ≤ (6 * B + 4) * δ * A := by
  intro p' q'
  have hl : |likelihood μ p q f - likelihood μ p' q' f| ≤ 4 * δ * A := by
    unfold likelihood
    rw [sub_sub_sub_comm]
    exact ((abs_sub _ _).trans (add_le_add (mean_change μ cq hq cr hr cf hf hc)
      (mean_change μ cp hp cr hr cf hf hc))).trans_eq (by ring)
  refine ⟨hl, ?_⟩
  unfold signed
  rw [sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add
    (covariance_change μ cp hp cr hr cf hf cx hx hc) hl)).trans_eq (by ring)

end Child

variable {M : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "G₂" => SU2Group
local notation "L" => Link4D N
local notation "Ω" => (L → G₂)
local notation "Λ" => Site4D N
local notation "π₀" => linkHaar4D G₂ N

open Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
open Aperanton.ParamagneticWholeField (plaqLink plaqLink_zero plaqLink_one plaqLink_two
  plaqLink_three card_plaqLink_fibre_le)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)

local notation "χ" => charPlaq G₂ su2FundRep

theorem trace_four (p q r s : G₂) :
    |(Matrix.trace (p.1.1 * q.1.1 * r.1.1 * s.1.1)).re| ≤ 2 :=
  su2_abs_charPlaq_le_two (p * q * r * s)

theorem rotation_at_quarter (a : Fin 3) :
    (su2PauliRot a (Real.pi / 2)).1.1 = Complex.I • su2PauliMat a := by
  rw [su2PauliRot_mat, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

set_option maxHeartbeats 1500000 in
-- Expand the four possible matrix insertions, including repeated links.
omit [NeZero M] in
/-- Count occurrences, even when a period is one. The inverse positions
carry the generator on the left and a minus sign. -/
theorem face_bound (e : L) (a : Fin 3) (p : Plaquette4D N) (U : Ω) :
    |su2PlaqLieDerivAt e a p 0 U| ≤ ∑ i : Fin 4, if plaqLink p i = e then (2 : ℝ) else 0 := by
  obtain ⟨x, ⟨⟨μ,ν⟩,h⟩⟩ := p
  let A : L := (x, μ)
  let B : L := (shiftSite4D x μ, ν)
  let C : L := (shiftSite4D x ν, μ)
  let D : L := (x, ν)
  let J := su2PauliRot a (Real.pi / 2)
  let P := fun l : L ↦ su2LinkPosDerivMat e l a 0 U
  let Q := fun l : L ↦ su2LinkInvDerivMat e l a 0 U
  let X := U A
  let Y := U B
  let Z := (U C)⁻¹
  let T := (U D)⁻¹
  have hp (l : L) : P l = if l = e then (U l * J).1.1 else 0 := by
    have hj : (U l * J).1.1 = (U l).1.1 * (Complex.I • su2PauliMat a) := by
      change (U l).1.1 * (su2PauliRot a (Real.pi / 2)).1.1 = _
      rw [rotation_at_quarter]
    rw [hj]
    simp [P, su2LinkPosDerivMat]
  have hq (l : L) : Q l = if l = e then -(J * (U l)⁻¹).1.1 else 0 := by
    have hj : (J * (U l)⁻¹).1.1 = (Complex.I • su2PauliMat a) * ((U l)⁻¹).1.1 := by
      change (su2PauliRot a (Real.pi / 2)).1.1 * ((U l)⁻¹).1.1 = _
      rw [rotation_at_quarter]
    rw [hj]
    simp [Q, su2LinkInvDerivMat]
  have ha : |(Matrix.trace (P A * Y.1.1 * Z.1.1 * T.1.1)).re| ≤
      if A = e then (2 : ℝ) else 0 := by
    rw [hp]
    split
    · exact trace_four _ _ _ _
    simp
  have hb : |(Matrix.trace (X.1.1 * P B * Z.1.1 * T.1.1)).re| ≤
      if B = e then (2 : ℝ) else 0 := by
    rw [hp]
    split
    · exact trace_four _ _ _ _
    simp
  have hc : |(Matrix.trace (X.1.1 * Y.1.1 * Q C * T.1.1)).re| ≤
      if C = e then (2 : ℝ) else 0 := by
    rw [hq]
    split
    · rw [mul_neg, neg_mul, Matrix.trace_neg, Complex.neg_re, abs_neg]
      exact trace_four _ _ _ _
    simp
  have hd : |(Matrix.trace (X.1.1 * Y.1.1 * Z.1.1 * Q D)).re| ≤
      if D = e then (2 : ℝ) else 0 := by
    rw [hq]
    split
    · rw [mul_neg, Matrix.trace_neg, Complex.neg_re, abs_neg]
      exact trace_four _ _ _ _
    simp
  simp only [su2PlaqLieDerivAt, su2PauliRot_zero, linkRightMul_one,
    add_mul, Matrix.trace_add, Complex.add_re, Fin.sum_univ_four, plaqLink_zero,
    plaqLink_one, plaqLink_two, plaqLink_three]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ha hb)) hc)) hd)

theorem force_bound {β : ℝ} (hβ : 0 ≤ β) (e : L) (a : Fin 3) (U : Ω) :
    |su2WilsonScore β e a U| ≤ 12 * β := by
  rw [su2WilsonScore, su2WilsonActionLieDerivAt, abs_mul, abs_of_nonneg hβ, mul_comm 12]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ
  refine (Finset.sum_le_sum (fun p _ ↦ face_bound e a p U)).trans ?_
  let f := fun q : Plaquette4D N × Fin 4 ↦ plaqLink q.1 q.2 = e
  have hc : ((Finset.univ.filter f).card : ℝ) ≤ 6 := by
    exact_mod_cast card_plaqLink_fibre_le e
  rw [← Fintype.sum_prod_type'
    (f := fun (p : Plaquette4D N) (i : Fin 4) ↦ if plaqLink p i = e then (2 : ℝ) else 0)]
  change (∑ q : Plaquette4D N × Fin 4, if f q then (2 : ℝ) else 0) ≤ 12
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  linarith only [hc]

open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear)

omit [NeZero M] in
theorem electric_bound (b : Bool) (x : Λ) (U : Ω) :
    |electricMagnetic b x U| ≤ 16 := by
  have hc (p q : G₂) : |2 * curvBilinear χ p q| ≤ 8 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (su2_abs_charPlaq_le_two (p⁻¹*q)) (su2_abs_charPlaq_le_two (p*q))))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    norm_num
  change |Aperanton.WilsonContactHead.raw (if b then 2 else 1) (if b then 3 else 2) x U| ≤ _
  rw [Aperanton.WilsonContactHead.raw_eq]
  exact ((abs_sub _ _).trans (add_le_add (hc _ _) (hc _ _))).trans (by norm_num)

theorem head_bound (β : ℝ) (b : Bool) (x : Λ) (U : Ω) :
    |centeredHead β b x U| ≤ 32 := by
  have hm : |ymExpect4D G₂ χ β N (electricMagnetic b 0)| ≤ 16 :=
    mean_abs π₀ (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β)
      (wilsonBoltzmann4D_pos χ β) (head_cont b 0) (electric_bound b 0)
  exact ((abs_sub _ _).trans (add_le_add (electric_bound b x U) hm)).trans (by norm_num)

def siteBudget {n : ℕ} (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool) :=
  32 * (((R / 2 + 1 : ℕ) : ℝ) ^ 4) * ∑ j, |amplitude R c b ε j|

theorem site_bound {n : ℕ} (β : ℝ) (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool)
    (x : Fin n → Λ) (U : Ω) :
    |site β R c b ε x U| ≤ siteBudget R c b ε := by
  rw [site, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (((R/2+1 : ℕ) : ℝ)^4))]
  have hh (j : Fin n) : |amplitude R c b ε j * centeredHead β (b j) (x j) U| ≤
      |amplitude R c b ε j| * 32 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (head_bound β _ _ U) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j _ ↦ hh j))) (by positivity)).trans_eq ?_
  rw [← Finset.sum_mul, siteBudget]
  ring

set_option maxHeartbeats 1200000 in
-- Expand both mass quotients and the full pinned score.
/-- Use the full pinned ordinary weight and a single joint exponential.
The left sides are the actual mass and flux quotients. -/
theorem pinned {n k : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (R : ℕ) (c : Bool → ℝ) (b ε : Fin n → Bool) (x : Fin n → Λ)
    (h : L → Option G₂) (e : L) (z : G₂) (i : Fin 3)
    (j : ℕ) (C : Ω → Fin k → Column)
    (hr : Continuous (fun U ↦ ratio β j (C U))) :
    let X := site β R c b ε x
    let T := fun U ↦ Real.exp (source β R c b ε x U)
    let a := mass β h e (fun _ ↦ 1) z
    let t := mass β h e T z
    let g := mass β h e X z
    let da := flux β h e (fun _ ↦ 1) z i
    let dt := flux β h e T z i
    let dg := flux β h e X z i
    let p' := fun U ↦ W β h e z U * ratio β j (C U)
    let q' := fun U ↦ W β h e z U * T (pin h e z U) * ratio β j (C U)
    let F := score β h e z i
    |likeCurrent a t da dt / (a^2 * t) - likelihood π₀ p' q' F| ≤
      4 * cost β j k * (12 * β) ∧
    |signedCurrent a t g da dt dg / (a^2 * t) -
      signed π₀ p' q' (fun U ↦ X (pin h e z U)) F| ≤
      (6 * siteBudget R c b ε + 4) * cost β j k * (12 * β) := by
  intro X T a t g da dt dg p' q' F
  let p := W β h e z
  let q := fun U ↦ p U * T (pin h e z U)
  let Y := fun U ↦ X (pin h e z U)
  have cp : Continuous p := W_cont β h e z
  have ct : Continuous T := Real.continuous_exp.comp (source_cont β R c b ε x)
  have cq : Continuous q := cp.mul (ct.comp (pin_cont h e z))
  have cy : Continuous Y := (site_cont β R c b ε x).comp (pin_cont h e z)
  have hp : ∀ U, 0 < p U := W_pos β h e z
  have hq : ∀ U, 0 < q U := fun U ↦ mul_pos (hp U) (Real.exp_pos _)
  have h1 : (∫ U, p U ∂π₀) = a := by
    change _ = ∫ U, p U * 1 ∂π₀
    simp only [mul_one]
  have h2 : (∫ U, q U ∂π₀) = t := rfl
  have h3 : (∫ U, p U * F U ∂π₀) = da := by
    change _ = ∫ U, p U * (F U * 1) ∂π₀
    simp only [mul_one]
  have h4 : (∫ U, q U * F U ∂π₀) = dt := by
    change _ = ∫ U, p U * (F U * T (pin h e z U)) ∂π₀
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    unfold q
    ring
  have h5 : (∫ U, p U * Y U ∂π₀) = g := rfl
  have h6 : (∫ U, p U * (F U * Y U) ∂π₀) = dg := rfl
  have ha : 0 < a := (den_pos π₀ cp hp).trans_eq h1
  have ht : 0 < t := (den_pos π₀ cq hq).trans_eq h2
  have lh : likeCurrent a t da dt / (a^2 * t) = likelihood π₀ p q F := by
    unfold likeCurrent likelihood mean
    rw [h3, h4, h1, h2]
    field_simp
  have sh : signedCurrent a t g da dt dg / (a^2 * t) = signed π₀ p q Y F := by
    unfold signedCurrent signed covariance
    rw [sub_div, lh]
    unfold mean
    rw [h6, h5, h3, h1]
    field_simp
  rw [lh, sh]
  exact response_change π₀ cp cq hr hp hq (fun U ↦ ratio_pos β j (C U))
    (score_cont β h e z i) (fun U ↦ force_bound hβ e i (pin h e z U)) cy
    (fun U ↦ site_bound β R c b ε x (pin h e z U)) (fun U ↦ ratio_le hβ j (C U))

open Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D

/-- The angular error is supplied componentwise by pinned. The polynomial
error in CG418 (13) is already a sum of three squares. -/
theorem combined_error {u v w : Fin 3 → ℝ} {d t : ℝ}
    (hc : ∀ i, |u i - v i| ≤ d) (ht : (∑ i, (w i - u i) ^ 2) ≤ t ^ 2) :
    (∑ i, (w i - v i) ^ 2) ≤ 2 * t^2 + 6 * d^2 := by
  have hh (i) : (w i - v i)^2 ≤ 2*(w i - u i)^2 + 2*d^2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    rw [sq_abs] at hu
    nlinarith only [hu, sq_nonneg (w i - u i - (u i - v i))]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith only [ht]

def price (κ t d P : ℝ) := (1+κ)*P + (1+1/κ)*(2 * t^2+6*d^2)

/-- One localized square. The vector supplied as v is already signed for
the second channel. There are no separate arguments for G and L. -/
theorem cut_gram {φ H : G₂ → ℝ} {J U V : G₂ → Fin 3 → ℝ}
    {κ t d P : ℝ} (hk : 0 < κ) (hh : ∀ z, 0 < H z)
    (hc : Continuous φ) (ch : Continuous H)
    (cj : ∀ i, Continuous fun z ↦ J z i)
    (cv : ∀ i, Continuous fun z ↦ V z i)
    (he : ∀ z i, |U z i - V z i| ≤ d)
    (ht : ∀ z, (∑ i, (J z i / H z - U z i) ^ 2) ≤ t ^ 2)
    (hp : (∫ z, square φ H z * ∑ i, V z i ^ 2 ∂probHaar G₂) ≤
      P * ∫ z, square φ H z ∂probHaar G₂) :
    gram φ J ≤ price κ t d P * ∫ z, square φ H z ∂probHaar G₂ := by
  have h0 : 0 ≤ 2 * t^2+6*d^2 := by positivity
  have hc' (z) : (∑ i, (J z i / H z - V z i) ^ 2) ≤ (Real.sqrt (2 * t^2+6*d^2))^2 := by
    rw [Real.sq_sqrt h0]
    exact combined_error (u := U z) (he z) (ht z)
  have hl := localized (U := V) (B := fun z ↦ ∑ i, V z i ^ 2) hk hh hc ch
    (continuous_finsetSum _ fun i _ ↦ (cv i).pow 2) cj (fun _ ↦ le_rfl) hc' hp
  rw [Real.sq_sqrt h0] at hl
  exact hl

/-- Nonuniform retained prices. Only the additive part uses the bound on
the length of the list. No common optimizing square or history is needed. -/
theorem list_price {ι : Type*} (I : Finset ι) {ω lP C : ι → ℝ} {κ t d e n R : ℝ}
    (hk : 0 < κ) (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1) :
    (∑ i ∈ I, (ω i * price κ t d (lP i) + (ω i)^2 * price κ t e (C i))) ≤
    (1+κ) * (∑ i ∈ I, (ω i * lP i + (ω i)^2 * C i)) +
      2304*n*R^4 * ((1+1/κ)*(4*t^2+6*d^2+6*e^2)) := by
  let a := (1+1/κ)*(4*t^2+6*d^2+6*e^2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hstep (i) (hi : i ∈ I) :
      ω i * price κ t d (lP i) + (ω i)^2 * price κ t e (C i) ≤
      (1+κ) * (ω i * lP i + (ω i)^2 * C i) + a := by
    obtain ⟨h0,h1⟩ := hw i hi
    have hd := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (1+1/κ)*(2 * t^2+6*d^2) by positivity)
    have he := mul_le_mul_of_nonneg_right (show (ω i)^2 ≤ 1 by nlinarith)
      (show 0 ≤ (1+1/κ)*(2 * t^2+6*e^2) by positivity)
    unfold price a
    linarith only [hd, he]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib (f := fun i ↦ (1+κ) * (ω i * lP i + (ω i)^2 * C i)),
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc ha)

end
end Aperanton.SignedWilsonResponsesAfterParallelColumnCuts4D
