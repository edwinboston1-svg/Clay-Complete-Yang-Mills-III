import Aperanton.AllOrdersOfTheSharedWilsonLinkInTheConditionalCovariance4D

/-!
# A private link in a Wilson covariance

Subtract a full affine predictor on the other walk before exposing one link.
The variance floor is averaged with the true four-plaquette star, including
the two comparisons with the original per-face polynomial.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.PrivateBond
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

set_option maxHeartbeats 2000000 in
-- Last three rows in the needed columns only.
private lemma more_ballot :
    ballot 14 0 = 429 ∧ ballot 14 1 = 0 ∧ ballot 14 2 = 1001 ∧
    ballot 15 0 = 0 ∧ ballot 15 1 = 1430 ∧ ballot 15 2 = 0 ∧
    ballot 16 0 = 1430 ∧ ballot 16 1 = 0 ∧ ballot 16 2 = 3432 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

private lemma edge (κ : ℝ) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (m : ℕ) :
    |tiltB m κ - tiltPoly 17 m κ| ≤ 0.0001 := by
  refine (abs_tiltB_sub_le m (K := 17) (κ := κ)
        (by rw [abs_of_nonneg h0]; norm_num; linarith)).trans ?_
  rw [abs_of_nonneg h0]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 2 * κ ≤ 4 by linarith) 17)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  norm_num [Nat.factorial]

private lemma tangent (κ : ℝ) :
    0 ≤ (κ^2 - 1.75)^2 * (0.0514 + 0.0246 * κ^2 + 0.0042 * κ^4) := by
  positivity

set_option maxHeartbeats 8000000 in
-- The signed determinant has two negative low coefficients.
-- Remove a square times a positive quadratic in the squared tilt, then check every coefficient.
private lemma polynomials (κ : ℝ) (h0 : 0 ≤ κ) :
    let p := tiltPoly 17 0 κ
    let q := tiltPoly 17 1 κ
    let r := tiltPoly 17 2 κ
    0 ≤ 0.159*p^2 + 0.999*p*r + 0.249*κ*p*q - 1.001*q^2 ∧
    0 ≤ 0.47*p + 0.74*κ*q - r ∧ 1 ≤ p := by
  dsimp only
  constructor
  · refine (tangent κ).trans ?_
    rw [← sub_nonneg]
    norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,more_ballot,Nat.factorial]
    apply sub_nonneg.mp
    ring_nf
    positivity
  constructor
  · norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,more_ballot,Nat.factorial]
    apply sub_nonneg.mp
    ring_nf
    positivity
  refine le_trans (b := tiltPoly 17 0 0) ?_ (tiltPoly_mono _ _ le_rfl h0)
  norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,more_ballot,Nat.factorial]

private lemma move {x a b c p q r : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 2)
    (hp : 1 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : |a - p| ≤ 0.0001) (hb : |b - q| ≤ 0.0001) (hc : |c - r| ≤ 0.0001)
    (h : 0 ≤ 0.159 * p ^ 2 + 0.999 * p * r + 0.249 * x * p * q - 1.001 * q ^ 2)
    (ht : 0 ≤ 0.47 * p + 0.74 * x * q - r) :
    b^2 ≤ (0.16*a + c + x*b/4)*a ∧ c ≤ 0.48*a + 0.75*x*b := by
  obtain ⟨ha,_⟩ := abs_le.mp ha
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  obtain ⟨hc,hd⟩ := abs_le.mp hc
  have hy := mul_le_mul_of_nonneg_left hl h0
  have hn := mul_nonneg h0 hq
  refine ⟨?_,by linarith⟩
  have hs : b^2 ≤ 1.001*q^2 + 0.000011 := by
    have hw := sq_le_sq.mpr (show |b| ≤ |q+0.0001| by
      rw [abs_of_nonneg (by positivity : 0 ≤ q+0.0001)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [hw,sq_nonneg (q-0.1)]
  have h1 : 0.1597*p + r + x*q/4 ≤ 0.16*a + c + x*b/4 := by linarith
  have h2 : 0.9999*p ≤ a := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hz := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  linarith only [hs,hz,h,mul_nonneg hp0 hr,mul_nonneg hp0 hn,
    mul_self_le_mul_self (by norm_num) hp]

set_option maxHeartbeats 1600000 in
-- Clear the exact positive tilt denominator in both eigenspaces.
theorem tilt_floor (κ : ℝ) (h0 : 0 ≤ κ) (h2 : κ ≤ 2) :
    0.84 - 0.5 * (κ * spinLevel 1 κ) ≤ 1 - spinLevel 2 κ ∧
    0.84 - 0.5 * (κ * spinLevel 1 κ) ≤ 1 + 3 * spinLevel 2 κ - 4 * spinLevel 1 κ ^ 2 := by
  obtain ⟨hp,ht,ho⟩ := polynomials κ h0
  obtain ⟨hd,hc⟩ := move h0 h2 ho (tiltPoly_nonneg _ _ h0) (tiltPoly_nonneg _ _ h0)
    (edge κ h0 h2 0) (edge κ h0 h2 1) (edge κ h0 h2 2) hp ht
  rw [tiltB_zero] at hd hc
  have hz := lt_of_lt_of_le zero_lt_one (one_le_tiltZ κ)
  rw [spinLevel_eq,spinLevel_eq]
  push_cast
  constructor
  · field_simp
    linarith only [hc]
  · field_simp
    linarith only [hd]


open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.EndpointCycles (readsOnce)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (su2_link_tilt_staples)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (stapleSize stapleSize_eq_of_polar integral_stars_eq linkLev)
open private cInt sp_ct expSpatial compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private unroll positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
open Aperanton.SquareOfTheSlice4D (listInt listInt_const_mul listInt_add
  listInt_pos integral_listInt continuous_listInt)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starW starSet restW spatW_update_eq)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.SomeLinksOfASquare4D (word4 word4_tilted)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "μH" => probHaar SU2Group

private lemma read_held (e : E) (V : Ω) (X : Fin 4 → SU2Group) (i : Fin 4) :
    ∃ (t : ℝ) (u : SU2Group), 0 ≤ t ∧ t ≤ 2 ∧ t = endpoint * stapleSize e V ∧ ∀ k : ℕ,
      (∫ x, expSpatial (Function.update V e x) *
        spinChar k (word4 (Function.update X i x)) ∂μH) =
        listInt SU2Group [e] expSpatial V *
          (spinLevel k t * spinChar k (word4 (Function.update X i u))) := by
  obtain ⟨r,u,hr,hr4,hp,ht⟩ := su2_link_tilt_staples (M := Λ) (fun _ ↦ by norm_num)
    (endpoint : ℝ) e V
  let t := (endpoint : ℝ) * r
  have hw (x : SU2Group) : expSpatial (Function.update V e x) =
      restW W₀ {e} V * Real.exp (t * χ (x * u)) := by
    unfold expSpatial
    rw [spatW_update_eq SU2Group (fun _ ↦ by norm_num),ht x]
  have hm (k : ℕ) : (∫ x, expSpatial (Function.update V e x) *
        spinChar k (word4 (Function.update X i x)) ∂μH) =
      restW W₀ {e} V * (spinLevel k t * tiltZ χ t *
        spinChar k (word4 (Function.update X i u⁻¹))) := by
    simp only [hw,mul_assoc]
    rw [integral_const_mul,word4_tilted]
    ring
  have h0 := hm 0
  simp only [spinChar_zero,spinLevel_zero,mul_one,one_mul] at h0
  change listInt SU2Group [e] expSpatial V = _ at h0
  refine ⟨t,u⁻¹,mul_nonneg (by norm_num [endpoint]) hr,?_,?_,?_⟩
  · unfold t
    exact (mul_le_mul_of_nonneg_left hr4 (by norm_num [endpoint] :
      (0:ℝ) ≤ endpoint)).trans (by norm_num [endpoint])
  · exact congrArg ((endpoint : ℝ) * ·) (stapleSize_eq_of_polar hr hp).symm
  intro k
  rw [hm,h0]
  ring

open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (continuous_stapleSize continuous_linkLev)
open Aperanton.LevelAtMostHalfTheTilt4D (integral_square_le_second)

private def line (e : E) (V : Ω) :=
  0.84 - (endpoint : ℝ)/4 * (2 * (stapleSize e V * linkLev endpoint e V))

private lemma local_variance (t a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2) (s : SU2Group) :
    0.84 - 0.5 * (t * spinLevel 1 t) ≤
      1 + spinLevel 2 t * spinChar 2 s - 2 * a * (spinLevel 1 t * χ s) + a^2 := by
  obtain ⟨h1,h2⟩ := tilt_floor t ht ht'
  have hsq : spinChar 2 s = χ s ^ 2 - 1 := by
    simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 s
  have hχ : |χ s| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep s
  have hs := sq_le_sq.mpr (show |χ s| ≤ |(2:ℝ)| by simpa using hχ)
  have hw : 0 ≤ 4 - χ s ^ 2 := by linarith only [hs]
  rw [hsq]
  linarith only [mul_le_mul_of_nonneg_right h1 hw,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (χ s)),sq_nonneg (a - spinLevel 1 t * χ s)]

set_option maxHeartbeats 1800000 in
-- Both harmonic moments at the identical field, tilt and normalizer.
private lemma exposed (e : E) (V : Ω) {f : Ω → ℝ} (hf : Continuous f)
    (a : ℝ) (X : Fin 4 → SU2Group) (i : Fin 4)
    (h : ∀ x, f (Function.update V e x) = χ (word4 (Function.update X i x)) - a) :
    line e V ≤ condList SU2Group W₀ [e] (fun U ↦ f U ^ 2) V := by
  obtain ⟨t,u,ht,ht',htv,he⟩ := read_held e V X i
  let S := word4 (Function.update X i u)
  let Z := listInt SU2Group [e] expSpatial V
  have hz : 0 < Z := listInt_pos SU2Group [e] sp_ct.2 positive_exp V
  have hv (s : SU2Group) : spinChar 2 s = χ s ^ 2 - 1 := by
    simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 s
  have hid : listInt SU2Group [e] (fun U ↦ f U ^ 2 * expSpatial U) V =
      Z * (spinLevel 2 t * spinChar 2 S) + (-2*a) * (Z * (spinLevel 1 t * spinChar 1 S)) +
      (1 + a^2)*Z := by
    let L (U : Ω) := f U ^ 2 * expSpatial U
    let K (U : Ω) := (-2*a) * ((f U + a) * expSpatial U)
    let D (U : Ω) := (1+a^2) * expSpatial U
    have hD : Continuous D := continuous_const.mul sp_ct.2
    have hK : Continuous K := continuous_const.mul ((hf.add continuous_const).mul sp_ct.2)
    have hB : Continuous (fun U ↦ L U - D U - K U) :=
      (((hf.pow 2).mul sp_ct.2).sub hD).sub hK
    have eq : listInt SU2Group [e] K V = (-2*a) * (Z * (spinLevel 1 t * spinChar 1 S)) := by
      unfold Z S
      rw [← he 1,← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change K (Function.update V e x) = _
        simp only [K,h,spinChar_one]
        ring)
    have eq' : listInt SU2Group [e] (fun U ↦ L U - D U - K U) V =
        Z * (spinLevel 2 t * spinChar 2 S) := by
      unfold Z S
      rw [← he 2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change L (Function.update V e x) - D (Function.update V e x) - K (Function.update V e x) = _
        simp only [K,L,D,h,hv]
        ring)
    rw [← eq,← eq',show (1+a^2)*Z = listInt SU2Group [e] D V from
      (listInt_const_mul SU2Group [e] _ expSpatial V).symm,
      ← listInt_add SU2Group [e] hB hK,
      ← listInt_add SU2Group [e] (F := fun U ↦ L U - D U - K U + K U) (hB.add hK) hD]
    simp only [sub_add_cancel]
    rfl
  change line e V ≤ listInt SU2Group [e] (fun U ↦ f U ^ 2 * expSpatial U) V / Z
  rw [le_div_iff₀ hz,hid,spinChar_one]
  have hline : line e V = 0.84 - 0.5 * (t * spinLevel 1 t) := by
    rw [htv,line,linkLev]
    ring
  rw [hline]
  linarith only [mul_le_mul_of_nonneg_right (local_variance t a ht ht' S) hz.le]


private lemma even_side : ∀ i, 2 ∣ Λ i := fun _ ↦ ⟨2, rfl⟩

private lemma line_ct (e : E) : Continuous (line e) :=
  continuous_const.sub (continuous_const.mul (continuous_const.mul
    ((continuous_stapleSize e).mul (continuous_linkLev even_side (by norm_num [endpoint]) e))))

open Aperanton.SpinCharactersOfASquare4D (continuous_plaquetteHolonomy3D)
open Aperanton.BondMoveDecimation4D (spatW)

set_option maxHeartbeats 900000 in
-- The interior law retains the full partition function during this average.
private lemma average_line (e : E) :
    0.52938 * (∫ U, expSpatial U ∂μ₃) ≤ ∫ U, line e U * expSpatial U ∂μ₃ := by
  let Z := ∫ U, expSpatial U ∂μ₃
  have hz : 0 ≤ Z := integral_nonneg fun U ↦ (positive_exp U).le
  let T := starSet e
  let S (U : Ω) := 2 * (stapleSize e U * linkLev endpoint e U)
  have hs : Continuous S := continuous_const.mul
    ((continuous_stapleSize e).mul (continuous_linkLev even_side (by norm_num [endpoint]) e))
  have hc : (T.card : ℝ) ≤ 4 := by exact_mod_cast card_starSet_le e
  have ht : (∫ U, S U * expSpatial U ∂μ₃) ≤ 4 * (6353 / 10000 * Z) := by
    have he := integral_stars_eq even_side endpoint e
    refine he.symm.le.trans ?_
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum (starSet e) (fun p _ ↦ cInt μ₃
      (show Continuous (fun U ↦ χ (plaquetteHolonomy3D U p) * spatW SU2Group W₀ U) from
      (((continuous_charPlaq SU2Group su2FundRep).comp
        (continuous_plaquetteHolonomy3D SU2Group p)).mul sp_ct.2)))]
    refine (Finset.sum_le_sum (fun p _ ↦ integral_square_le_second even_side
      (fun _ ↦ by decide) (β := endpoint) (by norm_num [endpoint])
        (by norm_num [endpoint]) p)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by change 0 ≤ 6353 / 10000 * Z; positivity)
  have he (U : Ω) : line e U * expSpatial U =
      0.84 * expSpatial U - (endpoint : ℝ)/4 * (S U * expSpatial U) := by
    rw [line,sub_mul,mul_assoc]
  simp_rw [he]
  have hj : Integrable (fun U ↦ S U * expSpatial U) μ₃ := cInt μ₃ (hs.mul sp_ct.2)
  rw [integral_sub ((cInt μ₃ sp_ct.2).const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul]
  norm_num [endpoint]
  unfold Z at hz ht
  linarith only [ht,hz]

open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (exists_walkVal_update)
open Aperanton.CyclesFourSixOnTheTorus4D
open private read_ct from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D

set_option maxHeartbeats 1800000 in
-- The predictor is arbitrary off the single bond. No independence of exterior fields.
theorem prediction (d : Desc) (hd : goodD d = true) (e : E)
    (he : e ∈ (walkD d).map Prod.fst) {g : Ω → ℝ} (hg : Continuous g)
    (hfix : ∀ V x, g (Function.update V e x) = g V) :
    0.529 ≤ ∫ U, density U * (readWalk d U - g U)^2 ∂μ₃ := by
  let f := fun U ↦ readWalk d U - g U
  have hf : Continuous f := (read_ct d).sub hg
  have hc : Continuous (fun U ↦ f U ^ 2) := hf.pow 2
  let Z := ∫ U, expSpatial U ∂μ₃
  have hz : 0 ≤ Z := integral_nonneg fun U ↦ (positive_exp U).le
  have h₁ : sliceTotal ≤ 1.0000002 * Z := by
    unfold sliceTotal Z
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.1) (cInt _ (continuous_const.mul sp_ct.2))
      fun X ↦ (compare_sp X).2.1
  have h₂ : 0.52938 * Z ≤ ∫ U, f U ^ 2 * expSpatial U ∂μ₃ := by
    have hw := continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ)
    have hp : ∀ p x, 0 < W₀ p x := fun _ _ ↦ Real.exp_pos _
    have h := integral_condList SU2Group hw hp [e] hc
      (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
    simp only [mul_one] at h
    refine (average_line e).trans (?_ : _ ≤ ∫ U, f U ^ 2 * expSpatial U ∂μ₃)
    refine le_trans ?_ h.symm.le
    refine integral_mono (cInt _ ((line_ct e).mul sp_ct.2)) (cInt _
      ((continuous_condList SU2Group hw hp [e] hc).mul sp_ct.2)) fun V ↦ ?_
    apply mul_le_mul_of_nonneg_right _ (positive_exp V).le
    obtain ⟨rev,A,B,hy⟩ := exists_walkVal_update (G := SU2Group) (walkD d) (nodup_links_walkD hd) he
    obtain ⟨X,i,hX⟩ := unroll (walkVal A V) (walkVal B V) rev
    refine exposed e V hf (g V) X i fun x ↦ ?_
    simp only [f,hfix,readWalk,hy,hX]
  have h₃ : (∫ U, f U ^ 2 * expSpatial U ∂μ₃) ≤
      1.0000002 * (∫ U, spatial U * f U ^ 2 ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono (cInt _ (hc.mul sp_ct.2))
      (cInt _ (continuous_const.mul (sp_ct.1.mul hc))) fun X ↦ ?_
    rw [← mul_assoc, mul_comm (f X ^ 2)]
    exact mul_le_mul_of_nonneg_right (compare_sp X).2.2 (sq_nonneg _)
  change 0.529 ≤ ∫ U, density U * f U ^ 2 ∂μ₃
  simp only [density,div_mul_eq_mul_div,integral_div]
  refine (le_div_iff₀ (show 0 < sliceTotal from common_probability.1)).mpr ?_
  unfold sliceTotal at h₁ ⊢
  linarith only [h₁,h₂,h₃,hz]


open private fluctuation fluctuation_ct fluctuation_pair fluctuation_cost
  rootDensity rootDensity_sq from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)

set_option maxHeartbeats 1500000 in
-- Subtract an affine predictor with its actual intercept. It need only miss the one link.
theorem regression {d : Desc} (hd : goodD d = true) (e : E)
    (he : e ∈ (walkD d).map Prod.fst) {g : Ω → ℝ} (hg : Continuous g)
    (hfix : ∀ V x, g (Function.update V e x) = g V) (b : ℝ) :
    0.529 ≤ sliceVariance (readWalk d) -
      2*b*(∫ X, source (readWalk d) X * g X ∂μ₃) + b^2 * sliceVariance g := by
  let f := readWalk d
  let a := (∫ X, density X * f X ∂μ₃) - b*(∫ X, density X * g X ∂μ₃)
  let h := fun X ↦ a + b * g X
  have hh : Continuous h := continuous_const.add (continuous_const.mul hg)
  refine (prediction d hd e he hh (fun V x ↦ by simp only [h,hfix])).trans_eq ?_
  have hf := read_ct d
  have hx (X) : density X * (readWalk d X - h X)^2 =
      fluctuation f X * fluctuation f X -
      2*b*(fluctuation f X * fluctuation g X) + b^2*(fluctuation g X * fluctuation g X) := by
    have heq : rootDensity X ^ 2 = density X := rootDensity_sq X
    rw [← heq]
    unfold fluctuation h a f
    ring
  simp_rw [hx]
  unfold f
  have hi : Integrable (fun U ↦ fluctuation (readWalk d) U * fluctuation (readWalk d) U) μ₃ :=
    cInt μ₃ ((fluctuation_ct hf).mul (fluctuation_ct hf))
  have hj : Integrable (fun U ↦ 2*b*(fluctuation (readWalk d) U * fluctuation g U)) μ₃ :=
    (cInt μ₃ ((fluctuation_ct hf).mul (fluctuation_ct hg))).const_mul (2*b)
  have hk : Integrable (fun U ↦ b^2*(fluctuation g U * fluctuation g U)) μ₃ :=
    (cInt μ₃ ((fluctuation_ct hg).mul (fluctuation_ct hg))).const_mul (b^2)
  have hij : Integrable (fun U ↦ fluctuation (readWalk d) U * fluctuation (readWalk d) U -
      2*b*(fluctuation (readWalk d) U * fluctuation g U)) μ₃ := hi.sub hj
  rw [integral_add hij hk,integral_sub hi hj,integral_const_mul,integral_const_mul,
    fluctuation_cost hf,fluctuation_cost hg,fluctuation_pair hf hg]

private lemma regress {x y c : ℝ} (hy : 0 ≤ y) (hc : c ^ 2 ≤ x * y)
    (hx : x ≤ secondPrice 2) (h : ∀ b : ℝ, 0.529 ≤ x - 2*b*c + b^2*y) :
    c^2 ≤ 0.604 * (x*y) := by
  rcases hy.eq_or_lt with hy|hy
  · rw [← hy,mul_zero] at hc ⊢
    linarith
  have hb : 0.529*y ≤ x*y - c^2 := by
    have hi := mul_le_mul_of_nonneg_right (h (c/y)) hy.le
    refine hi.trans_eq ?_
    field_simp
    ring
  norm_num [secondPrice] at hx
  linarith only [hb,hy,mul_le_mul_of_nonneg_right hx hy.le]

theorem private_cost {d b : Desc} (hd : goodD d = true) (hl : 2 ≤ d.fr.length)
    {e : E} (he : e ∈ (walkD d).map Prod.fst) (ho : e ∉ (walkD b).map Prod.fst) :
    (∫ X, source (readWalk d) X * readWalk b X ∂μ₃)^2 ≤
      0.604 * (sliceVariance (readWalk d) * sliceVariance (readWalk b)) := by
  have hb : 0 ≤ sliceVariance (readWalk b) := by
    rw [← fluctuation_cost (read_ct b)]
    exact integral_nonneg fun X ↦ mul_self_nonneg _
  refine regress hb
    (signed_spatial_cauchy (read_ct d) (read_ct b)) ((walk_variance hd).2.trans ?_)
    (regression hd e he (read_ct b) ?_)
  · unfold secondPrice
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hl
  intro V x
  unfold readWalk
  rw [walkVal_update_of_not_mem ho V x]


open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open private support_J shape loss_count reverse_exchange from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private listed_witness from
  Aperanton.TheMinimumOverCompatibleFreeLinksInTheOrderedWilsonSquare4D
open Aperanton.HexagonsAndSteps4D (descChoice)
local notation "J" => descChoice 11

theorem losses {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles)
    (hex : exchange m n) :
    (degreeLoss m n = 2 ∧ degreeLoss n m = 2) ∨
    (degreeLoss m n = 1 ∧ degreeLoss n m = 3) ∨
    (degreeLoss m n = 3 ∧ degreeLoss n m = 1) := by
  have h := loss_count hex
  have k := loss_count (reverse_exchange hex)
  have hm' := (shape hm).2
  have hn' := (shape hn).2
  omega

def diagonalMean (m n : Pattern) := Real.sqrt (actualCell m m * actualCell n n)

private lemma mean_sq (m n : Pattern) :
    diagonalMean m n ^ 2 = actualCell m m * actualCell n n :=
  Real.sq_sqrt (mul_nonneg (actualCell_nonneg _ _) (actualCell_nonneg _ _))

set_option maxHeartbeats 1400000 in
-- The two assignment weights are kept in the geometric mean, with no division.
theorem discount {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles)
    (hex : exchange m n) : actualCell m n ≤ 0.604 * diagonalMean m n := by
  have hl := losses hm hn hex
  have hp : 0 < degreeLoss m n := by omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hp
  obtain ⟨d,rfl,gd,sd,ld⟩ := listed_witness hm
  obtain ⟨b,rfl,gb,sb,lb⟩ := listed_witness hn
  rw [support_J,support_J,Finset.mem_sdiff,List.mem_toFinset,List.mem_toFinset] at he
  have hc := private_cost gd ld he.1 he.2
  apply le_of_sq_le_sq _ (show 0 ≤ 0.604 * diagonalMean (J d) (J b) from
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [mul_pow,mean_sq,walk_cell gd gb sd sb,walk_cell gd gd sd sd,walk_cell gb gb sb sb,
    ← fluctuation_pair (read_ct d) (read_ct d),← fluctuation_pair (read_ct b) (read_ct b),
    fluctuation_cost (read_ct d),fluctuation_cost (read_ct b)]
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hc 2) (sq_nonneg _)).trans_eq ?_
  ring


open Aperanton.PairCeilingsFourSix4D (sHit)
open Aperanton.PairSumFourSix4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks sq_links_ne)
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel
open Aperanton.WilsonHaarContraction4D.WilsonLinkMoments
  (total table returnDifference table_total difference_eq total_eq)
open private joint exchanged reversal list_cover six_shape oct_entry toggle cover cover_six hits
  ticket twoBill oneBill lost_on in_eights eights eight_bound transferred from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D

private lemma mean_comm (m n : Pattern) : diagonalMean m n = diagonalMean n m := by
  rw [diagonalMean,diagonalMean,mul_comm]

-- Use twice the geometric diagonal product on the shorter row of a mixed pair.
-- The previous mixed debit held the actual off-diagonal entry.
private def upper_debit (m n : Pattern) : ℝ :=
  if (support m).card = (support n).card then actualCell m m
  else if (support m).card = 6 then 2 * diagonalMean m n else 0

private lemma upper_charged {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles) :
    2 * diagonalMean m n ≤ upper_debit m n + upper_debit n m := by
  have h : 2 * diagonalMean m n ≤ actualCell m m + actualCell n n := by
    have h₀ := actualCell_nonneg m m
    have h₁ := actualCell_nonneg n n
    apply le_of_sq_le_sq _ (add_nonneg h₀ h₁)
    nlinarith only [mean_sq m n,sq_nonneg (actualCell m m - actualCell n n)]
  rcases (shape hm).2 with ha|ha <;> rcases (shape hn).2 with hb|hb <;>
    norm_num [upper_debit,ha,hb] <;> first | exact h | rw [mean_comm]


private lemma upper_reverse_cost (S : Finset Pattern) :
    (∑ p ∈ joint S, upper_debit p.2 p.1) = ∑ p ∈ joint S, upper_debit p.1 p.2 := by
  exact Finset.sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) (reversal S) (reversal S)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def upper_row (m : Pattern) : ℝ := ∑ n ∈ neighbors m, upper_debit m n

open scoped Classical in
private lemma upper_price_on (S : Finset Pattern)
    (hS : ∀ {m n}, m ∈ S → n ∈ S → 2 * diagonalMean m n ≤ upper_debit m n + upper_debit n m) :
    (∑ p ∈ joint S, diagonalMean p.1 p.2) ≤
        ∑ m ∈ S, (∑ n ∈ S.filter (exchange m), upper_debit m n) := by
  have hc : (∑ p ∈ joint S, diagonalMean p.1 p.2) ≤ ∑ p ∈ joint S, upper_debit p.1 p.2 := by
    have hh := Finset.sum_le_sum (s := (joint S))
      (f := fun p ↦ 2 * diagonalMean p.1 p.2)
        (g := fun p ↦ upper_debit p.1 p.2 + upper_debit p.2 p.1)
      (fun p hp ↦ by
        have h := (exchanged S p.1 p.2).mp hp
        exact hS h.1 h.2.1)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,upper_reverse_cost] at hh
    linarith only [hh]
  refine hc.trans ?_
  unfold joint
  rw [Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  change (∑ n ∈ S, if exchange m n then upper_debit m n else 0) ≤ _
  rw [← Finset.sum_filter]

private lemma upper_price_rows :
    (∑ p ∈ exchanges, diagonalMean p.1 p.2) ≤ ∑ m ∈ listedCycles, upper_row m :=
  upper_price_on listedCycles upper_charged

private lemma upper_oct_row {m : Pattern} (hm : (support m).card = 8) :
    upper_row m ≤ 16 * actualCell m m := by
  classical
  have h : ∀ n ∈ neighbors m,
      2 * upper_debit m n ≤ (degreeLoss m n : ℝ) * actualCell m m := by
    intro n hn
    by_cases he : (support m).card = (support n).card
    · have ht := loss_count (Finset.mem_filter.mp hn).2
      simp only [upper_debit,ite_eq_left he,show degreeLoss m n = 2 by omega,Nat.cast_ofNat,le_refl]
    rw [upper_debit,ite_eq_right he,ite_eq_right (by omega),mul_zero]
    exact mul_nonneg (by positivity) (actualCell_nonneg _ _)
  have ht := Finset.sum_le_sum h
  rw [← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum] at ht
  have hi : (↑(∑ n ∈ neighbors m, degreeLoss m n) : ℝ) ≤ 32 := by
    have hh : (∑ n ∈ neighbors m, degreeLoss m n) ≤ 32 :=
      (lost_incidence m).trans (by rw [hm])
    exact_mod_cast hh
  unfold upper_row
  linarith only [ht,mul_le_mul_of_nonneg_right hi (actualCell_nonneg m m)]

private lemma upper_six_entry {d a : Desc} (hd : d ∈ descsH) (ha : a ∈ descsP)
    (hn : toggle (J d) a ∈ neighbors (J d)) :
    upper_debit (J d) (toggle (J d) a) ≤ (ticket d a : ℝ) * 0.000000000001 := by
  classical
  let n := toggle (J d) a
  obtain ⟨hg,hs,h6,hf⟩ := six_shape hd
  have hrow := JointDiagonal.single hg hs
  rw [h6] at hrow
  have hm : (support (J d)).card = 6 := by
    rw [support_J,List.toFinset_card_of_nodup (nodup_links_walkD hg),List.length_map,
      length_walkD,h6]
  have hu : degreeLoss (J d) n = sHit a d := by
    rw [hits ha hd,degreeLoss]
    congr 1
    dsimp only [n,toggle]
    rw [binary_support]
    exact lost_on _ _
  have he : n ∈ listedCycles ∧ exchange (J d) n := Finset.mem_filter.mp hn
  have hcount := loss_count he.2
  rw [hu,hm] at hcount
  change upper_debit (J d) n ≤ _
  rcases (shape he.1).2 with hc|hc
  · rw [upper_debit,hm,hc,ite_eq_left rfl,ticket,show sHit a d = 2 by omega,ite_eq_left rfl]
    refine hrow.trans ?_
    rcases hf with h|h|h <;> rw [h] <;> norm_num [price,secondPrice,twoBill]
  rw [upper_debit,hm,hc,ite_eq_right (by decide),ite_eq_left rfl,ticket,show sHit a d = 1 by omega,
    ite_eq_right (by decide),ite_eq_left rfl]
  have hpair := (mean_sq (J d) n).le.trans
    (mul_le_mul hrow (oct_entry (in_eights he.1 hc)) (actualCell_nonneg _ _) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hpair (sq_nonneg _)).trans ?_
  rcases hf with h|h|h <;> rw [h] <;> norm_num [price,secondPrice,oneBill]

private lemma upper_six_row {d : Desc} (hd : d ∈ descsH) :
    upper_row (J d) ≤ (faceCost d : ℝ) * 0.000000000001 :=
  list_cover descsP (toggle (J d)) (neighbors (J d)) (upper_debit (J d)) (ticket d)
    (cover (J d)) (fun _ ha hn ↦ upper_six_entry hd ha hn)

private lemma upper_six_rows :
    (∑ m ∈ listedCycles.filter (fun m ↦ (support m).card = 6), upper_row m) ≤
      0.000394813440 := by
  refine (list_cover descsH (descChoice 11) _ upper_row faceCost (fun m hm ↦ ?_)
    (fun _ hd _ ↦ upper_six_row hd)).trans ?_
  · obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hm
    exact cover_six m hl hc
  rw [six_total]
  norm_num

private lemma upper_oct_rows :
    (∑ m ∈ listedCycles.filter (fun m ↦ ¬(support m).card = 6), upper_row m) ≤
      16 * 0.000003864193 := by
  have hi (m) (hm : m ∈ listedCycles.filter (fun m ↦ ¬(support m).card = 6)) :
      (support m).card = 8 ∧ m ∈ eights := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hm
    have h := (shape hl).2.resolve_left hc
    exact ⟨h,in_eights hl h⟩
  refine (Finset.sum_le_sum fun m hm ↦ upper_oct_row (hi m hm).1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun m hm ↦ (hi m hm).2) (fun m _ _ ↦ actualCell_nonneg m m)).trans eight_bound)
    (by norm_num)

/-- The six by six, six by eight in both orders, and eight by eight
exchanges use one common assignment ledger. -/
theorem upper_exchange_bound :
    (∑ p ∈ exchanges, diagonalMean p.1 p.2) ≤ 0.000456640528 := by
  refine upper_price_rows.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not listedCycles (fun m ↦ (support m).card = 6) upper_row]
  linarith only [upper_six_rows,upper_oct_rows]

private lemma sum_discount (S : Finset Pattern) (hc : S ⊆ listedCycles) :
    (∑ p ∈ joint S, actualCell p.1 p.2) ≤
      0.604 * ∑ p ∈ joint S, diagonalMean p.1 p.2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have ht := (exchanged S p.1 p.2).mp hp
  exact discount (hc ht.1) (hc ht.2.1) ht.2.2

theorem improved_exchange :
    (∑ p ∈ changed, actualCell p.1 p.2) ≤ 0.000275810879 := by
  refine (transferred listedCycles distance_four_listed).le.trans
    ((sum_discount listedCycles (Finset.Subset.refl _)).trans ?_)
  exact (mul_le_mul_of_nonneg_left upper_exchange_bound (by norm_num :
    (0:ℝ) ≤ 0.604)).trans (by norm_num)

theorem joint_after_private :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (restCharge - 0.000410195620) := by
  refine joint_after_diagonal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [split_rest]
  linarith only [improved_exchange,split_price]

open Aperanton.WilsonHaarContraction4D.RefreshChoice (chosen untouched)

set_option maxHeartbeats 1500000 in
-- All remaining ordered cells and the signed difference use the same free link.
theorem signed_private (e : E) :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) ≤
    vacuum ^ 2 * (1.401 * (total e untouched + (∑ p ∈ chosen, table e p) -
        0.000410195620 * sliceTotal ^ 4) -
      returnDifference e 0.401) := by
  rw [← table_total,difference_eq,WilsonLinkMoments.total_eq]
  change _ ≤ vacuum ^ 2 * (1.401 * (sliceTotal ^ 4 * restCharge -
      0.000410195620 * sliceTotal ^ 4) - loss 0.401)
  linarith only [joint_after_private]

theorem endpoint_of_price (h : restCharge ≤ 0.000410195620) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_remainder
  rw [split_rest]
  linarith only [improved_exchange,split_price,h]

section Indicator
open Aperanton.WilsonHaarContraction4D.SixEightExchange
open Aperanton.WilsonHaarContraction4D.DirectedRows
open private sixAt six_valid from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private binary_changes from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private needed left_mem from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private face_of_tests from Aperanton.ThePriceOfDiagonalDominationWithTheWilsonParityZeros4D
open private covered from Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D

def strip := keys (sixAt 2)

private theorem strip_size : strip.card = 1152 := by
  have ph : descsH.Pairwise fun a b ↦
      Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD a) ≠
        Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD b) :=
    (List.pairwise_append.mp (List.pairwise_append.mp descs_pairwise).2.1).2.1
  have hn : ((sixAt 2).map (descChoice 11)).Nodup := by
    change ((sixAt 2).map (descChoice 11)).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    refine (ph.filter _).imp ?_
    intro d e h hde
    apply h
    have hx := congrArg support hde
    rw [support_J,support_J] at hx
    exact hx
  rw [strip,keys,List.toFinset_card_of_nodup hn,List.length_map]
  exact count_descsH_two

set_option maxHeartbeats 8000000 in
-- Unlike the four-free rows these descriptors have trivial center cuts.
private theorem null_flags (i : Fin 3) :
    (sixAt 2).all (fun d ↦ !(flag i d)) = true := by
  fin_cases i <;> decide +kernel

private theorem strip_member {m : Pattern} (hm : m ∈ strip) :
    m ∈ listedCycles ∧ labelDegree m = 6 ∧ 0.000000008 ≤ actualCell m m := by
  have hlist : m ∈ listedCycles := by
    unfold listedCycles
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,hs,hl,_⟩ := six_valid 2 d hd
  refine ⟨hlist,(walk_degree hg).trans hl,?_⟩
  rw [walk_cell hg hg hs hs,hl]
  have h : 0.529 ≤ ∫ X, source (readWalk d) X * readWalk d X ∂μ₃ := by
    rw [← fluctuation_pair (read_ct d) (read_ct d),fluctuation_cost (read_ct d)]
    have hne := walkD_ne_nil hg
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _
      (show (walkD d).map Prod.fst ≠ [] by simpa using hne)
    simpa using regression hg e he (show Continuous (fun _ : Ω ↦ (0:ℝ)) from continuous_const)
      (fun _ _ ↦ rfl) 0
  have hp := pow_le_pow_left₀ (by norm_num) fundamental_window.1 6
  have hb := mul_self_le_mul_self (by norm_num) hp
  have hc := mul_le_mul hb (pow_le_pow_left₀ (by norm_num) h 2)
    (by norm_num) (mul_self_nonneg _)
  exact le_trans (by norm_num) hc

private lemma no_cut {m : Pattern} (hm : m ∈ strip) (i : Fin 3) : Even (cutCount i m) := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have he := List.all_eq_true.mp (null_flags i) d hd
  exact Nat.not_odd_iff_even.mp fun ho ↦ by
    rw [(flag_iff (six_valid 2 d hd).1 i).mpr ho] at he
    cases he

private lemma not_both {m n : Pattern} (hm : m ∈ strip) : (m,n) ∉ doubleRows := by
  classical
  intro h
  obtain ⟨_,d,hd,b,_,he,_⟩ := Finset.mem_filter.mp h
  obtain ⟨i,hi⟩ := covered (m := m) (by
    rw [(Prod.mk.inj he).1]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩))
  exact Nat.not_odd_iff_even.mpr (no_cut hm i) (Finset.mem_filter.mp hi).2

private lemma strip_pair {m n : Pattern} (hm : m ∈ strip) (hn : n ∈ strip) :
    compatible (m, n) ∧ keepPair (m, n) := by
  have vi {a : Pattern} (ha : a ∈ strip) : viable a :=
    needed (m := a) (n := a) (ne_of_gt (lt_of_lt_of_le (by norm_num) (strip_member ha).2.2))
  exact ⟨⟨vi hm,vi hn,fun i ↦ (no_cut hm i).add (no_cut hn i)⟩,
    fun _ _ _ _ ↦ (vi hn).2.2.2 (strip_member hn).2.1,
    fun _ _ _ _ ↦ (vi hm).2.2.2 (strip_member hm).2.1⟩

private lemma support_size {m : Pattern} (hm : m ∈ strip) : (support m).card = 6 := by
  rw [← binary_degree,(shape (strip_member hm).1).1,(strip_member hm).2.1]
open scoped Classical in
/-- On this zero-cut set the listed omissions are one diagonal
and at most twelve distinct face exchanges per row. -/
private theorem deleted_row {m : Pattern} (hm : m ∈ strip) :
    (strip.filter (fun n ↦ (m, n) ∉ rest)).card ≤ 13 := by
  classical
  have am := hm
  have lm := (strip_member am).1
  let S := strip.filter fun n ↦ labelDistance m n = 4
  have ex {n} (hn : n ∈ S) : exchange m n := by
    obtain ⟨hn',hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := binary_changes lm (strip_member hn').1
    obtain ⟨p,hp⟩ := face_of_tests (strip_pair hm hn').1 (h₂.symm.trans hd)
    exact ⟨p,h₁.trans hp⟩
  have hsub : S ⊆ neighbors m := by
    intro n hn
    exact Finset.mem_filter.mpr
      ⟨(strip_member (Finset.mem_filter.mp hn).1).1,ex hn⟩
  have hcost : S.card * 2 ≤ (support m).card * 4 := by
    calc
      _ = ∑ _n ∈ S, (2 : ℕ) := by simp
      _ ≤ ∑ n ∈ S, degreeLoss m n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have h := loss_count (ex hn)
        rw [support_size am,support_size (Finset.mem_filter.mp hn).1] at h
        omega
      _ ≤ ∑ n ∈ neighbors m, degreeLoss m n := Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := lost_incidence m
  rw [support_size am] at hcost
  have sub : strip.filter (fun n ↦ (m, n) ∉ rest) ⊆ insert m S := by
    intro n hn
    obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hn
    have ln := (strip_member hb).1
    by_cases he : n = m
    · exact Finset.mem_insert.mpr (.inl he)
    by_cases hd : labelDistance m n = 4
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hb,hd⟩))
    obtain ⟨hc,hk⟩ := strip_pair hm hb
    exact False.elim (hx (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(left_mem m n).mpr
      ⟨⟨⟨⟨listed_band lm,listed_band ln⟩,fun h ↦ he h.2.symm⟩,hk⟩,
        fun h ↦ hd h.2⟩,hc⟩,not_both hm⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le m S).trans (by omega))

open scoped Classical in
private lemma indicator_row {m : Pattern} (hm : m ∈ strip) :
    443.739 ≤ ∑ n ∈ strip, ((if (m,n) ∈ rest then (1.401 : ℝ) else 0) - 1) := by
  classical
  have hx := deleted_row hm
  have h := Finset.card_filter_add_card_filter_not (s := strip) (fun n ↦ (m,n) ∈ rest)
  have hcount : (1139:ℝ) ≤ ((strip.filter (fun n ↦ (m,n) ∈ rest)).card : ℝ) := by
    rw [strip_size] at h
    exact_mod_cast (show 1139 ≤ (strip.filter (fun n ↦ (m,n) ∈ rest)).card by omega)
  let S := strip.filter fun n ↦ (m,n) ∈ rest
  have hi : (∑ x ∈ strip, if (m,x) ∈ rest then (1.401:ℝ) else 0) =
      ∑ _x ∈ S, (1.401:ℝ) := by
    refine Eq.trans (Finset.sum_subset
      (f := fun n ↦ if (m,n) ∈ rest then (1.401:ℝ) else 0) (Finset.filter_subset
      (fun n ↦ (m,n) ∈ rest) strip) ?_).symm ?_
    · intro n hn hx
      exact ite_eq_right (fun he ↦ hx (Finset.mem_filter.mpr ⟨hn,he⟩))
    · exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_filter.mp hn).2
  rw [Finset.sum_sub_distrib,hi,Finset.sum_const,Finset.sum_const,
    strip_size,nsmul_eq_mul,nsmul_eq_mul]
  unfold S
  push_cast
  linarith only [hcount]

open scoped Classical in
/-- Necessary indicator tests for diagonal domination of the signed mask
on the outside principal block. This already subtracts the entire outside
square from the 1.401-weighted residual. It tests a price, not the sign
of the Wilson integral. -/
theorem indicator_cost (D : Pattern → ℝ) (hd : ∀ m, 0 ≤ D m)
    (ht : ∀ S ⊆ middleList 194, (∑ m ∈ S, ∑ n ∈ S,
      ((if (m, n) ∈ rest then (1.401 : ℝ) else 0) - 1)) ≤ ∑ m ∈ S, D m) :
    0.004089498624 ≤ ∑ m ∈ middleList 194, D m * actualCell m m := by
  classical
  have hs : strip ⊆ middleList 194 := fun m hm ↦ listed_band (strip_member hm).1
  have h := (Finset.sum_le_sum (fun _ hm ↦ indicator_row hm)).trans (ht strip hs)
  rw [Finset.sum_const,strip_size,nsmul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 0.000000008)
  rw [Finset.sum_mul] at h'
  calc
    _ ≤ ∑ m ∈ strip, D m * 0.000000008 := by linarith only [h']
    _ ≤ ∑ m ∈ strip, D m * actualCell m m := Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (strip_member hm).2.2 (hd m)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs fun m _ _ ↦
      mul_nonneg (hd m) (actualCell_nonneg _ _)

end Indicator

section Signed
open Aperanton.WilsonHaarContraction4D.OffWalk
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (cenForm cenForm_self_nonneg cenForm_sum_sum cenForm_comm cenForm_const_mul_left)
open private part_ct part_symm from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private pair_swap from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

set_option maxHeartbeats 1200000 in
-- The Gram entries already contain both physical weights.
private lemma gram_value (a : Pattern → ℝ) :
    cenForm μ₃ spatial (fun X Y ↦ ∑ n, a n * kernelPart {n} X Y)
      (fun X Y ↦ ∑ n, a n * kernelPart {n} X Y) =
    sliceTotal^4 * ∑ m, ∑ n, a m * a n * actualCell m n := by
  let k (m : Pattern) (X Y : Ω) := a m * kernelPart {m} X Y
  have hk (m) : Continuous (fun p : Ω × Ω ↦ k m p.1 p.2) :=
    continuous_const.mul (part_ct {m})
  have he (m n) : cenForm μ₃ spatial (k m) (k n) =
      sliceTotal^4 * (a m * a n * actualCell m n) := by
    unfold k
    rw [cenForm_const_mul_left,cenForm_comm,cenForm_const_mul_left,cenForm_comm,pair_kernel]
    simp only [pairAmount,Finset.sum_singleton]
    ring
  rw [cenForm_sum_sum μ₃ sp_ct.1 k hk]
  simp_rw [he,← Finset.mul_sum]

theorem weighted_gram (a : Pattern → ℝ) :
    0 ≤ ∑ m, ∑ n, a m * a n * actualCell m n := by
  let k (m : Pattern) (X Y : Ω) := a m * kernelPart {m} X Y
  have hk (m) : Continuous (fun p : Ω × Ω ↦ k m p.1 p.2) :=
    continuous_const.mul (part_ct {m})
  let K (X Y : Ω) := ∑ m, k m X Y
  have hc : Continuous (fun p : Ω × Ω ↦ K p.1 p.2) := continuous_finsetSum _ (fun m _ ↦ hk m)
  have hs (X Y) : K X Y = K Y X := Finset.sum_congr rfl fun m _ ↦
    congrArg (a m * ·) (part_symm {m} X Y)
  have h := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le) K hc hs
  unfold K k at h
  rw [gram_value] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos common_probability.1 4)

open scoped Classical in
def contrast (m : Pattern) : ℝ := if m ∈ fourList then -0.401 else 1

open scoped Classical in
def mask (m n : Pattern) : ℝ :=
  (if (m,n) ∈ rest then 1.401 else 0) - contrast m * contrast n

private lemma split_contrast (f : Pattern → ℝ) :
    (∑ m, contrast m * f m) =
      (∑ m ∈ outside, f m) - 0.401 * ∑ m ∈ fourList, f m := by
  classical
  rw [← Finset.sum_sdiff (f := fun m ↦ contrast m * f m) (Finset.subset_univ fourList),
    sub_eq_add_neg,← neg_mul,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
    (Finset.sum_congr rfl fun m hm ↦ ?_)
  · rw [contrast,ite_eq_right (Finset.mem_sdiff.mp hm).2,one_mul]
  · rw [contrast,ite_eq_left hm]

private lemma rank_contrast (A : Finset Pattern) :
    (∑ m ∈ A, ∑ n, contrast n * actualCell m n) =
      pairAmount A outside - 0.401 * pairAmount A fourList := by
  simp_rw [split_contrast,Finset.sum_sub_distrib,← Finset.mul_sum]
  rfl

set_option maxHeartbeats 1200000 in
-- The two mixed rectangles have identical mass. The full fourth power
-- appears once outside the cell sum.
theorem signed_mask :
    sliceTotal^4 * (∑ m, ∑ n, mask m n * actualCell m n) =
      1.401 * sliceTotal^4 * restCharge - loss 0.401 := by
  classical
  have h : (∑ m, ∑ n, (if (m,n) ∈ rest then (1.401 : ℝ) else 0) * actualCell m n) =
      1.401 * restCharge := by
    rw [← Fintype.sum_prod_type' (fun m n ↦
      (if (m,n) ∈ rest then (1.401:ℝ) else 0) * actualCell m n)]
    simp only [ite_mul,zero_mul]
    change (∑ p : Pattern × Pattern, if p ∈ rest then 1.401 * actualCell p.1 p.2 else 0) = _
    rw [restCharge,Finset.mul_sum]
    let F (p : Pattern × Pattern) :=
      if p ∈ rest then 1.401 * actualCell p.1 p.2 else 0
    have hsub : ∑ p ∈ rest, F p = ∑ p, F p := Finset.sum_subset (Finset.subset_univ _)
      fun p _ hp ↦ ite_eq_right hp
    refine hsub.symm.trans ?_
    exact Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp
  simp only [mask,sub_mul,Finset.sum_sub_distrib,h]
  have ht : (∑ m, ∑ n, contrast m * contrast n * actualCell m n) =
      otherSquare - 2*0.401*mixed + 0.401^2*selected := by
    simp_rw [mul_assoc,← Finset.mul_sum]
    rw [split_contrast,rank_contrast,rank_contrast,pair_swap fourList outside,otherSquare_eq]
    unfold mixed selected
    ring
  rw [ht,loss_eq]
  ring

private lemma outside_label {m : Pattern} (h : m ∈ middleList 194) :
    contrast m = 1 := by
  have hl := (Finset.mem_filter.mp h).2.1
  have hn : m ∉ fourList := fun hm ↦ by rw [degree_walk_mem hm] at hl; omega
  rw [contrast,ite_eq_right hn]

/-- Even an exact trace, with no diagonal overestimate, is too expensive
for an indicator majorant of the entire signed matrix at this allowance.
The mismatch and four-period surplus are separate scalar credits. -/
theorem trace_test (D : Pattern → ℝ) (hd : ∀ m, 0 ≤ D m)
    (ht : ∀ S : Finset Pattern, (∑ m ∈ S, ∑ n ∈ S, mask m n) ≤ ∑ m ∈ S, D m) :
    1.401 * 0.000410195620 + 0.00351481456 <
      ∑ m, D m * actualCell m m := by
  classical
  have h : 0.004089498624 ≤ ∑ m ∈ middleList 194, D m * actualCell m m := by
    apply indicator_cost D hd
    intro S hs
    refine le_trans (le_of_eq ?_) (ht S)
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mask,outside_label (hs hm),outside_label (hs hn),mul_one]
  exact lt_of_lt_of_le (by norm_num : (1.401:ℝ) * 0.000410195620 +
    0.00351481456 < 0.004089498624) (h.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun m _ _ ↦ mul_nonneg (hd m) (actualCell_nonneg m m)))

section Compression
open private six_valid from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private block_join block_symm block_slice_ct physical_col averaged_read physical_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
  (rowMean wint dblInt cenForm_add_const_mul_self cenForm_sum_left)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (integral_charPlaq_walk_sq)

set_option maxHeartbeats 1000000 in
-- Use distinct-sector orthogonality inside the site integral.
private lemma off_block {m n : Pattern} (hmn : m ≠ n) (X Y : Ω) :
    readBlock (physicalBlock m X) n Y = 0 := by
  unfold readBlock
  simp_rw [mul_comm (blockKernel n Y _)]
  rw [averaged_read m X (block_slice_ct n Y)]
  have hh (A : Ω) : readBlock (blockKernel n Y) m A = 0 := by
    unfold readBlock
    simp_rw [block_symm n Y]
    exact (block_join m n A Y).trans (ite_eq_right hmn)
  simp_rw [hh]
  simp

private lemma off_haar {m n : Pattern} (hmn : m ≠ n) (X : Ω) :
    (∫ Y, physicalBlock n X Y * physicalBlock m X Y ∂μ₃) = 0 := by
  rw [averaged_read n X (physical_col m X)]
  simp_rw [off_block hmn]
  simp

-- This inverse appears in a dual test only. It is never bounded by a global supremum.
private def dual (m : Pattern) (X Y : Ω) :=
  physicalBlock m X Y / (spatial X * spatial Y)

private lemma dual_ct (m : Pattern) :
    Continuous (fun p : Ω × Ω ↦ dual m p.1 p.2) :=
  (physical_ct m).div ((sp_ct.1.comp continuous_fst).mul (sp_ct.1.comp continuous_snd))
    fun p ↦ (mul_pos (compare_sp p.1).1 (compare_sp p.2).1).ne'

private lemma dual_zero {m : Pattern} (hm : m ≠ 0) (X : Ω) :
    rowMean μ₃ spatial (dual m) X = 0 := by
  have h (Y) : dual m X Y * spatial Y = physicalBlock m X Y / spatial X := by
    unfold dual
    rw [← div_div,div_mul_cancel₀ _ (compare_sp Y).1.ne']
  unfold Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D.rowMean
  simp_rw [h]
  rw [integral_div,physical_haar_zero hm,zero_div]

private lemma strip_trace {m : Pattern} (hm : m ∈ strip) :
    (∫ X, physicalBlock m X X ∂μ₃) = 1 := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨hg,hs,_⟩ := six_valid 2 d hd
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _
    (show (walkD d).map Prod.fst ≠ [] by simpa using walkD_ne_nil hg)
  simp_rw [walk_projected hg hs]
  exact integral_charPlaq_walk_sq (nodup_links_walkD hg) he

set_option maxHeartbeats 1000000 in
-- Cancel the full spatial density on both slices.
private lemma dual_test (m n : Pattern) (hm : m ∈ strip) :
    cenForm μ₃ spatial (physicalBlock n) (dual m) =
      if n = m then sliceTotal^2 else 0 := by
  classical
  have hm0 : m ≠ 0 := by
    have hh := (strip_member hm).2.1
    intro h
    rw [h] at hh
    simp [labelDegree] at hh
  have step (X Y : Ω) :
      spatial Y * (physicalBlock n X Y * dual m X Y) =
        physicalBlock n X Y * physicalBlock m X Y / spatial X := by
    have hx := (compare_sp X).1
    have hy := (compare_sp Y).1
    unfold dual
    field_simp
  have clean (X : Ω) :
      spatial X * (∫ Y, spatial Y * (physicalBlock n X Y * dual m X Y) ∂μ₃) =
        ∫ Y, physicalBlock n X Y * physicalBlock m X Y ∂μ₃ := by
    simp_rw [step]
    rw [integral_div,mul_div_cancel₀ _ (compare_sp X).1.ne']
  unfold cenForm dblInt wint
  simp only [dual_zero hm0,clean,mul_zero,integral_zero,sub_zero,add_zero]
  by_cases e : n = m
  · subst n
    have h (X) : (∫ Y, physicalBlock m X Y * physicalBlock m X Y ∂μ₃) =
        physicalBlock m X X := by
      simp_rw [physical_symmetric m X]
      exact physical_reproduces m X X
    rw [ite_eq_left rfl]
    simp_rw [h]
    rw [strip_trace hm,mul_one,sliceTotal]
  · simp only [off_haar (Ne.symm e),ite_eq_right e,integral_zero,mul_zero]

private lemma zero_cross (x y : ℝ) (h : ∀ t : ℝ, 0 ≤ x + 2*t*y) : y = 0 := by
  by_contra hy
  have he : x + 2*((-1-x)/(2*y))*y = -1 := by field_simp; ring
  linarith only [h ((-1-x)/(2*y)),he]

set_option maxHeartbeats 1000000 in
-- Expand the common weighted kernel and isolate a single harmonic.
/-- No relation of the true Gram can have a nonzero entry on this strip.
The dual contraction cancels both spatial factors before using Haar
orthogonality. The coefficients outside this strip remain arbitrary. -/
theorem no_strip_relation (a : Pattern → ℝ)
    (h : (∑ m, ∑ n, a m * a n * actualCell m n) = 0) :
    ∀ m ∈ strip, a m = 0 := by
  intro m hm
  let K (X Y : Ω) := ∑ n, a n * kernelPart {n} X Y
  have hc : Continuous (fun p : Ω × Ω ↦ K p.1 p.2) :=
    continuous_finsetSum _ fun n _ ↦ continuous_const.mul (part_ct {n})
  have hs (X Y) : K X Y = K Y X := Finset.sum_congr rfl fun n _ ↦
    congrArg (a n * ·) (part_symm {n} X Y)
  have hz : cenForm μ₃ spatial K K = 0 := (gram_value a).trans (by rw [h,mul_zero])
  have hv : cenForm μ₃ spatial (dual m) K = 0 := by
    apply zero_cross (cenForm μ₃ spatial (dual m) (dual m))
    intro t
    have hh := cenForm_self_nonneg μ₃ sp_ct.1 (fun X ↦ (compare_sp X).1.le)
      (fun X Y ↦ dual m X Y + t * K X Y) ((dual_ct m).add (continuous_const.mul hc))
      (fun X Y ↦ by rw [dual,dual,physical_symmetric m X Y,mul_comm (spatial X),hs X Y])
    rw [cenForm_add_const_mul_self μ₃ sp_ct.1 _ _ (dual_ct m) hc,hz,mul_zero,add_zero] at hh
    exact hh
  have he (n : Pattern) : cenForm μ₃ spatial
      (fun X Y ↦ a n * kernelPart {n} X Y) (dual m) =
      a n * (assignmentWeight n * (if n = m then sliceTotal^2 else 0)) := by
    rw [cenForm_const_mul_left]
    have hk : kernelPart {n} = fun X Y ↦ assignmentWeight n * physicalBlock n X Y := by
      funext X Y
      simp only [kernelPart,Finset.sum_singleton]
    rw [hk,cenForm_const_mul_left,dual_test m n hm]
  rw [cenForm_comm] at hv
  unfold K at hv
  rw [cenForm_sum_left μ₃ sp_ct.1 _ (fun n X Y ↦ a n * kernelPart {n} X Y)
    (fun n ↦ continuous_const.mul (part_ct {n})) _ (dual_ct m),
    Finset.sum_eq_single_of_mem m (Finset.mem_univ _)] at hv
  · rw [he,ite_eq_left rfl] at hv
    have hw : 0 < assignmentWeight m := by
      obtain ⟨d,rfl,gd,_⟩ := listed_witness (strip_member hm).1
      rw [walk_weight gd]
      exact pow_pos (lt_of_lt_of_le (by norm_num) fundamental_window.1) _
    exact (mul_eq_zero.mp hv).resolve_right
      (mul_pos hw (pow_pos common_probability.1 2)).ne'
  · intro n _ hn
    rw [he,ite_eq_right hn,mul_zero,mul_zero]

set_option maxHeartbeats 1000000 in
-- Test a finite indicator against every Gram-null vector.
/-- A diagonal majorant tested only against indicators perpendicular to
the entire Gram nullspace still exceeds the allowance. -/
theorem compressed_trace (D : Pattern → ℝ) (hd : ∀ m, 0 ≤ D m)
    (ht : ∀ S : Finset Pattern,
      (∀ a : Pattern → ℝ, (∑ m, ∑ n, a m * a n * actualCell m n) = 0 →
        (∑ m ∈ S, a m) = 0) →
      (∑ m ∈ S, ∑ n ∈ S, mask m n) ≤ ∑ m ∈ S, D m) :
    0.004089498624 ≤ ∑ m ∈ strip, D m * actualCell m m := by
  classical
  have hS : ∀ m ∈ strip, contrast m = 1 :=
    fun _ hm ↦ outside_label (listed_band (strip_member hm).1)
  have h := ht strip (fun a ha ↦ Finset.sum_eq_zero (no_strip_relation a ha))
  have hr (m) (hm : m ∈ strip) : 443.739 ≤ ∑ n ∈ strip, mask m n := by
    refine (indicator_row hm).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
    rw [mask,hS m hm,hS n hn,mul_one]
  have hu := (Finset.sum_le_sum hr).trans h
  rw [Finset.sum_const,strip_size,nsmul_eq_mul] at hu
  have h' := mul_le_mul_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 0.000000008)
  rw [Finset.sum_mul] at h'
  refine le_trans ?_ (Finset.sum_le_sum (s := strip) (f := fun m ↦ D m * 0.000000008)
    (fun m hm ↦ mul_le_mul_of_nonneg_left (strip_member hm).2.2 (hd m)))
  linarith only [h']

end Compression

end Signed

end
end Aperanton.WilsonHaarContraction4D.PrivateBond
