import Aperanton.TheSignedWilsonWallEntropyAndTheHiddenVarianceOfBothElectricHeads4D

/-!
# Oscillation on the actual pinned fibers for both electric heads

An alternating field attains each of the two extrema at every core
site simultaneously. We keep every disclosed link and allow two
different exterior assignments. The comparison concerns the range
of the raw interpolation statistic, before projecting to the observed
walls. No lower estimate on the projected energy follows.
-/

namespace Aperanton.WilsonAlternatingHeads4D
open Aperanton.HeldOriginWilson4D (origin)
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary)
open Aperanton.CornerResponseWilson4D (firstDir lastDir)
open Aperanton.GaugeCurvatureDualAndStress4D (curvBilinear curvBilinear_inv_left
  curvBilinear_inv_right)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (icnrParTransSpatialPlaq)
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_negOne_mul charPlaq_one su2NegOne_eq_su2DiagI_sq)
open Aperanton.UVCompositeOperatorLocalization4D (torusInfDist_triangle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (coreBoxAt torusInfDist_le_of_mem_coreBoxAt)
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
  (card_coreBox)
open Filter Topology
open MeasureTheory hiding average
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.PinnedHeadTest4D
open Aperanton.WilsonAngularCurrentsAtOnePinnedTrial4D
open Aperanton.RescaledOffDiagShellBound4D (torusInfDist)
open Aperanton.Peristrophe (cube4)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (eventually_uvAnnulusRadius)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
  (integral_pos_cont integrable_cont)

noncomputable section
set_option autoImplicit false
variable {M : ℕ} [NeZero M]
local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "L" => Link4D (cube4 M)
local notation "Ω" => (L → G)
local notation "Λ" => Site4D (cube4 M)
local notation "I₁" => LatticeGaugeModel4D.su2DiagI

def color (hm : 2 ∣ M) (b : Bool) (x : Λ) : ZMod 2 :=
  ZMod.castHom hm (ZMod 2) (x 0) + ZMod.castHom hm (ZMod 2) (x (firstDir b))

omit [NeZero M] in
theorem color_shift (hm : 2 ∣ M) (b : Bool) (x : Λ) (j : Fin 4) :
    color hm b (shiftSite4D x j) = color hm b x +
      (if j = 0 ∨ j = firstDir b then 1 else 0) := by
  let f := ZMod.castHom hm (ZMod 2)
  have left (a d : ZMod M) : f (a + 1) + f d = f a + f d + 1 := by
    rw [map_add, map_one]
    abel
  have right (a d : ZMod M) : f a + f (d + 1) = f a + f d + 1 := by
    rw [map_add, map_one, add_assoc]
  cases b <;> fin_cases j
  · simpa [color, firstDir, shiftSite4D, Function.update, cube4, f] using! left (x 0) (x 1)
  · simpa [color, firstDir, shiftSite4D, Function.update, cube4, f] using! right (x 0) (x 1)
  · simp [color, firstDir, shiftSite4D, Function.update]
  · simp [color, firstDir, shiftSite4D, Function.update]
  · simpa [color, firstDir, shiftSite4D, Function.update, cube4, f] using! left (x 0) (x 2)
  · simp [color, firstDir, shiftSite4D, Function.update]
  · simpa [color, firstDir, shiftSite4D, Function.update, cube4, f] using! right (x 0) (x 2)
  · simp [color, firstDir, shiftSite4D, Function.update]

def spin (p : ZMod 2) : G := if p = 0 then 1 else I₁

def wave (hm : 2 ∣ M) (b τ : Bool) : Ω := fun l ↦
  let g := spin (color hm b l.1)
  if l.2 = 1 then g else if l.2 = lastDir b then (if τ then g⁻¹ else g) else 1

set_option maxHeartbeats 1800000 in
-- Expand the two orientations and both parities of the two heads.
omit [NeZero M] in
theorem simultaneous (hm : 2 ∣ M) (b τ : Bool) (x : Λ) :
    electricMagnetic b x (wave hm b τ) = if τ then 16 else -16 := by
  have hI : curvBilinear χ I₁ I₁ = 4 := by
    have hg := charPlaq_negOne_mul 1
    rw [mul_one,charPlaq_one,su2NegOne_eq_su2DiagI_sq,sq] at hg
    rw [curvBilinear,inv_mul_cancel,charPlaq_one,hg]
    norm_num
  have hJ := curvBilinear_inv_right χ (charPlaq_conj G su2FundRep) (charPlaq_inv G su2FundRep)
  change WilsonContactHead.raw (firstDir b) (lastDir b) x _ = _
  rw [WilsonContactHead.raw_eq]
  simp only [icnrParTransSpatialPlaq, orientedPlaqHolonomy4D, wave, color_shift,
    SU2StapledNormalizer4D.chi]
  have hp : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  rcases hp (color hm b x) with h|h <;> rw [h] <;> cases b <;> cases τ <;>
    norm_num [firstDir, lastDir, spin, show (1 : ZMod 2) + 1 = 0 by decide,
      show (2 : ZMod 2) = 0 by decide, curvBilinear_inv_left, hJ, hI, mul_assoc]

/-- Only change the field up to depth R / 2 + 2. -/
def insertWave (hm : 2 ∣ M) (z : Λ) (R : ℕ) (b τ : Bool) (U : Ω) : Ω :=
  fun l ↦ if torusInfDist M z l.1 ≤ R / 2 + 2 then wave hm b τ l else U l

theorem pair_value (hm : 2 ∣ M) (β : ℝ) (z : Λ) (R : ℕ) (b : Bool)
    (U : Ω) {y : Λ} (hy : y ∈ coreBoxAt M R z) :
    centeredHead β b y (insertWave hm z R b true U) -
      centeredHead β b y (insertWave hm z R b false U) = 32 := by
  have h (τ : Bool) : centeredHead β b y (insertWave hm z R b τ U) =
      centeredHead β b y (wave hm b τ) := by
    refine head_local β b y fun w j hw ↦ ?_
    have h₁ := torusInfDist_le_of_mem_coreBoxAt hy
    have h₂ := torusInfDist_triangle z y w
    exact ite_eq_left (by change torusInfDist M z w ≤ _; omega)
  rw [h,h]
  unfold centeredHead
  rw [sub_sub_sub_cancel_right,simultaneous,simultaneous]
  norm_num

/-- Full boundary term, including unequal assignments. Every varying
face has all of its bases strictly inside the free ball. -/
theorem unchanged {z : Λ} {R : ℕ} (hR : 128 ≤ R) {u v : L → Option G}
    (hu : throughRadius z (4 * R / 5) u) (hv : throughRadius z (4 * R / 5) v)
    (β : ℝ) (S : Ω → ℝ) (U V : Ω)
    (hs : ∀ l, R / 2 + 2 < torusInfDist M z l.1 → U l = V l) :
    mixed β S u v U - mixed β S u v V = S U - S V := by
  have h (p : Plaquette4D (cube4 M)) : edgeTerm u v U p = edgeTerm u v V p := by
    unfold edgeTerm
    by_cases hh : ∃ l ∈ plaqBoundary p, torusInfDist M z l.1 ≤ R / 2 + 2
    · obtain ⟨l,hl,h⟩ := hh
      have he (W : Ω) : plaquetteHolonomy4D (fill v W) p = plaquetteHolonomy4D (fill u W) p := by
        refine face_local _ _ _ fun k hk ↦ ?_
        have h₁ := torusInfDist_triangle z l.1 k.1
        have h₂ := face_dist p hl hk
        have h₃ : torusInfDist M z k.1 ≤ 4 * R / 5 := by omega
        rw [fill,fill,(hu k).mpr h₃,(hv k).mpr h₃]
      rw [he U,he V,sub_self,sub_self]
    have he (w : L → Option G) :
        plaquetteHolonomy4D (fill w U) p = plaquetteHolonomy4D (fill w V) p := by
      refine face_local _ _ _ fun l hl ↦ ?_
      simp only [fill,hs l (lt_of_not_ge fun h ↦ hh ⟨l,hl,h⟩)]
    rw [he u,he v]
  rw [face_sum,face_sum,Finset.sum_congr rfl (fun p _ ↦ h p),add_sub_add_right_eq_sub]

/-- Additional pins can include every link of all six pairs, in any order.
The two configurations leave their complete exterior unchanged. -/
theorem pinned (hm : 2 ∣ M) {z : Λ} {R : ℕ} (hR : 128 ≤ R) (hM : R / 2 < M)
    {u v w : L → Option G} (hu : throughRadius z (4 * R / 5) u)
    (hv : throughRadius z (4 * R / 5) v) (hw : ∀ l, torusInfDist M z l.1 ≤ R / 2 + 2 → w l = none)
    (β : ℝ) (c : Bool → ℝ) (b σ : Bool) (U : Ω) :
    let Y := origin β R c b σ z u v
    let W := fun τ ↦ insertWave hm z R b τ (fill w U)
    (∀ τ, fill w (W τ) = W τ) ∧
      |Y (W true) - Y (W false)| = countPrice R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) := by
  intro Y W
  refine ⟨?_,?_⟩
  · intro τ
    funext l
    by_cases hl : torusInfDist M z l.1 ≤ R / 2 + 2
    · simp only [fill,hw l hl,Option.getD_none]
    cases h : w l <;> simp [W,insertWave,hl,fill,h]
  have hsame (l : L) (h : R / 2 + 2 < torusInfDist M z l.1) : W true l = W false l := by
    simp [W,insertWave,not_le.mpr h]
  unfold Y origin
  rw [unchanged hR hu hv _ _ _ _ hsame]
  simp only [source,countPrice,Fin.sum_univ_one]
  rw [← mul_sub,← Finset.sum_sub_distrib]
  have he : ∀ y ∈ coreBoxAt M R z, centeredHead β b y (W true) -
      centeredHead β b y (W false) = 32 :=
    fun _ hy ↦ pair_value hm β z R b (fill w U) hy
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,coreBoxAt,Finset.card_map,
    card_coreBox hM,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (↑((R / 2 + 1)^4 : ℕ) : ℝ) * 32)]
  ring

theorem charge (R : ℕ) (c : Bool → ℝ) (b σ : Bool) :
    countPrice R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) =
      (1024 / |c b|) * R * (((R / 2 + 1 : ℕ) : ℝ)^4) := by
  cases σ <;> norm_num [countPrice, amplitude, abs_div, abs_mul] <;> ring

set_option maxHeartbeats 800000 in
-- The comparison keeps all rational coefficients through the logarithms.
/-- Even the fifth retained weight cannot pay a fifth power by range
alone. This uses an eventual upper bound on the schedule remainder. -/
theorem weighted_radius {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {P H : ℝ} (hp : 0 < P) (hH : 0 < H) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    H < q^4 * (R:ℝ)^5 := by
  let c := oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup
  have hc : 0 < c := (oneLoopSlope_and_dyadicStep_pos G su2IsCompactConnectedSimpleLieGroup).1
  have hc' : c ≤ 19/100 := by
    unfold c
    rw [oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [Real.pi_gt_d2]
  let D := δ * M₁ / (16*ℓ)
  have hD : 0 < D := div_pos (mul_pos hδ (Nat.cast_pos.mpr (NeZero.pos M₁))) (by positivity)
  let B := b₀ + c * (51/121) * (b₀/c/100 + Real.log 100) + A
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun m : ℕ ↦ (m:ℝ) * (Real.log 2 / 4)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hpow : Tendsto (fun m : ℕ ↦ D * (2:ℝ)^m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hD
  filter_upwards [ha, hpow.eventually (eventually_gt_atTop 2),
    hlim.eventually (eventually_gt_atTop
      (Real.log H - 4 * Real.log P - 17 * (Real.log D - Real.log 2) + 4 * (53899/2500) * B))]
    with m hm hm' ht
  intro R β q
  have hg : 2 ≤ b₀/c + (m:ℝ) * Real.log 2 :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G su2IsCompactConnectedSimpleLieGroup hb hd).1 m
  have hv₀ := Real.log_le_sub_one_of_pos (by linarith only [hg] :
    0 < (b₀/c + (m:ℝ) * Real.log 2)/100)
  rw [Real.log_div (by linarith only [hg]) (by norm_num)] at hv₀
  have hv := mul_le_mul_of_nonneg_left hv₀ (by positivity : 0 ≤ c * (51/121))
  have hu : β ≤ B + 193/1000 * ((m:ℝ) * Real.log 2) := by
    change b₀ + (m:ℝ) * (c * Real.log 2) + c * (51 / 121:ℝ) *
      Real.log (b₀/c + (m:ℝ) * Real.log 2) + db m ≤ _
    unfold B
    have h₁ := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (m:ℝ) * Real.log 2)
    linarith only [h₁,hm,hv,hc,show 0 ≤ (m:ℝ) * Real.log 2 by positivity]
  have hR : D * 2^m < (R:ℝ) + 1 := by
    have h : D * 2^m = δ/(16*twoLoopSpacing ℓ M₁ m) := by
      unfold D twoLoopSpacing dyadicConfBase
      push_cast
      field_simp
    rw [h]
    exact Nat.lt_floor_add_one _
  have hr : 0 < (R:ℝ) := by linarith only [hR,hm']
  have hh := Real.log_le_log (by positivity : 0 < D * 2^m)
    (by linarith only [hR,hm'] : D * 2^m ≤ 2 * (R:ℝ))
  rw [Real.log_mul hD.ne' (by positivity),Real.log_pow,Real.log_mul (by norm_num) hr.ne'] at hh
  have hq : 0 < q := by unfold q; positivity
  rw [← Real.log_lt_log_iff hH (by positivity)]
  unfold q
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_mul hp.ne' (by positivity),
    Real.log_pow]
  push_cast
  linarith only [ht,hu,hh,show 0 ≤ (m:ℝ) * Real.log 2 by positivity]

theorem fifth {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {P H : ℝ} (hp : 0 < P) (hH : 0 < H) (c : Bool → ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    ∀ b σ : Bool, c b ≠ 0 →
      H < q^4 * countPrice R c (fun _ : Fin 1 ↦ b) (fun _ ↦ σ) := by
  apply eventually_all.mpr
  intro b
  by_cases hc : c b = 0
  · exact Eventually.of_forall fun _ _ h ↦ (h hc).elim
  have hb' := abs_pos.mpr hc
  filter_upwards [weighted_radius (M₁ := M₁) hℓ hδ hb hd ha hp
    (show 0 < H * |c b| / 64 by positivity)] with m hm
  intro σ _
  rw [charge]
  let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
  let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
  let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
  have hh : (R:ℝ) ≤ 2 * ((R / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ 2 * (R / 2 + 1))
  have h₁ : H * |c b| / 64 < q^4 * (R:ℝ)^5 := hm
  change H < q^4 * (1024 / |c b| * (R:ℝ) * _)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg R) hh 4)
    (by positivity : 0 ≤ q^4 * R)
  field_simp
  linarith only [h₁,ht]

/-- At every physical origin, the actual signed statistic takes two
values differing by more than any fixed budget even after multiplication
by the last retained weight. Additional pins must extend the given
assignment and leave the core and its two-link margin free. -/
theorem physical {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) {M₁ : ℕ}
    [NeZero M₁] {b₀ : ℝ} {db : ℕ → ℝ}
    (hb : 2 * oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ b₀)
    (hd : ∀ m, -oneLoopBetaSlope4D G su2IsCompactConnectedSimpleLieGroup ≤ db m)
    {A : ℝ} (ha : ∀ᶠ m : ℕ in atTop, db m ≤ A)
    {P H : ℝ} (hp : 0 < P) (hH : 0 < H) (c : Bool → ℝ)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ m : ℕ in atTop,
    let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M₁ m)
    let β := twoLoopBetaSchedule G su2IsCompactConnectedSimpleLieGroup b₀ db m
    let M₂ := twoLoopTorusSide M₁ K m
    let q := P * (R:ℝ)^3 * Real.exp (-(β * (53899 / 2500)))
    ∀ (n : ℕ) (b σ : Fin n → Bool) (x : Fin n → Site4D (cube4 M₂)),
      (∀ i j, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ M₁ m * (torusInfDist M₂ (x i) (x j) : ℝ)) →
    ∀ (j : Fin n), c (b j) ≠ 0 →
    ∀ (u v w : Link4D (cube4 M₂) → Option G),
      throughRadius (x j) (4 * R / 5) u → throughRadius (x j) (4 * R / 5) v →
      (∀ l, u l ≠ none → w l = u l) →
      (∀ l, torusInfDist M₂ (x j) l.1 ≤ R / 2 + 2 → w l = none) →
      let Y := mixed β (source β R c b σ x) u v
      ∃ U V, fill w U = U ∧ fill w V = V ∧
        (∀ l, R / 2 + 2 < torusInfDist M₂ (x j) l.1 → U l = V l) ∧
        H < q^4 * |Y U - Y V| := by
  filter_upwards [fifth (M₁ := M₁) hℓ hδ hb hd ha hp hH c,
    eventually_uvAnnulusRadius (M₁ := M₁) hℓ hδ hK, eventually_ge_atTop 256] with m hm hz hm'
  intro R β M₂ q n b σ x hs j hne u v w hu hv he hw Y
  have h₀ : m + R / 2 ≤ R + 2 := hz.2.1
  have h₁ : R / 2 < M₂ := hz.2.2.1
  have hR : 128 ≤ R := by omega
  have sep (a d : Fin n) (h : a ≠ d) : 4 * R < torusInfDist M₂ (x a) (x d) :=
    hz.2.2.2 _ _ (hs a d h)
  have hM : 2 ∣ M₂ := dvd_mul_right _ _
  obtain ⟨a,ha'⟩ := HeldOriginWilson4D.selected β (by omega : 4 ≤ R) c b σ x sep j hu v
  let W := fun τ ↦ insertWave hM (x j) R (b j) τ (fill w 1)
  obtain ⟨hf,hdiff⟩ := pinned hM hR h₁ hu hv hw β c (b j) (σ j) 1
  have hf' (τ) : fill u (W τ) = W τ := by
    have aux : fill u (W τ) = fill w (W τ) := by
      conv => lhs; arg 2; rw [← show fill w (W τ) = W τ from hf τ]
      funext l
      cases h : u l with
      | none => simp [fill,h]
      | some z => simp [fill,h,he l (by simp [h])]
    exact aux.trans (hf τ)
  have hc (τ) : Y (W τ) = origin β R c (b j) (σ j) (x j) u v (W τ) + a := by
    simpa only [hf'] using ha' (W τ)
  refine ⟨W true,W false,hf true,hf false,fun l hl ↦ ?_,?_⟩
  · simp [W,insertWave,not_le.mpr hl]
  rw [hc,hc,add_sub_add_right_eq_sub,hdiff]
  exact hm (b j) (σ j) hne

end
end Aperanton.WilsonAlternatingHeads4D
