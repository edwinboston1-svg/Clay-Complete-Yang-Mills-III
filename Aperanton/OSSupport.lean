import Aperanton.TwoWallsToClayMillennium4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-!
# The target structure of root 1373 has no inhabitant

Namespace `Aperanton.OSSupport`. The module imports root 1373 `TwoWallsToClayMillennium4D`.

* `Test n`: the tests `OffDiagSchwartzSubmodule n` of root 1373.
* `time_sq`, `time_bound`, `shifted_bound`: bounds on the time coordinate of a point of `ℝ⁴`
  and on a point moved in time.
* `shift s x`: the configuration `x` with its `i`-th point moved by `-timeVec4 (s i)`.
  `pull_shift`: a test composed with `shift s` is a test, when its points keep a positive
  distance after the move.
* `translate`: for a test `F` and a real `s`, the function `x ↦ F (x - timeVec4 s)` (every
  point moved by the same time) is a test.
* `invert`: for a test `F`, the function `x ↦ F (-x)` is a test.
* `separate`: for a test `F` of two points and every large `t`, the function
  `x ↦ F (x 0 - timeVec4 t, x 1 + timeVec4 t)` is a test.
* `invO`: the element `-1` of `O(4)`; `e4_inv`, `e4_shift`, `refl_neg`, `refl_sub`, `tv_neg`,
  `tv_double`, `time_zero`: the action of `-1` and of a translation, and rules for `timeRefl4`
  and `timeVec4`.
* `unrestricted_bridge_impossible`: from an inhabitant of `ClayMillenniumYangMills4D G D`
  follows `False`.
* `no_unrestricted_target`: `IsEmpty (ClayMillenniumYangMills4D G D)`, for every compact group
  `G` and every data `D`.
* `no_wall2_of_wall1`: where `Wall1ColdRoute4D D.swapDefect (oneLoopSlope D.c_R)` holds,
  `Wall2GroundedCorrelatorControl4D G D` has no inhabitant: no data meet both hypotheses of
  `two_walls_imply_clay_millennium_yang_mills_4D` of root 1373.

The proof of `unrestricted_bridge_impossible`. The field `hOS_time_bridge` of the structure
gives `⟨osState f, U_tube 0 (timeVec4 t) (osState g)⟩ = schwinger 2 (fg_t)` for all tests `f`,
`g` of one point, with no condition on the times of their supports. Take `f = f_var`, the test
`g` equal to `f` moved back in time by `t`, and `u` equal to `f` inverted. By the invariance of
`schwinger` under translations and under the inversion,
`⟨osState g, U_tube 0 (timeVec4 (2 t)) (osState g)⟩ = schwinger 2 f_var_pair`, and
`‖osState g‖² = ⟨osState u, U_tube 0 (timeVec4 (2 t)) (osState u)⟩`. The contraction bound
gives `Re (schwinger 2 f_var_pair) ≤ ‖osState g‖²`, and by the field `hvac_ergodic` the right
side tends to `‖schwinger 1 f_var‖²` as `t → ∞`. So
`Re (schwinger 2 f_var_pair) ≤ ‖schwinger 1 f_var‖²`, against the field `hPos_variance`.

Root `PositiveTimeMillennium4D` holds the assembly with the fields `osState`, `hOS_vac_inner`
and `hOS_time_bridge` on the tests supported at positive times.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Filter Set Topology
open Aperanton.TwoWallsToClayMillennium4D
namespace Aperanton.OSSupport
noncomputable section

abbrev Test (n : ℕ) := ↥(OffDiagSchwartzSubmodule n)

lemma time_sq (v : Spacetime4) : (v 0)^2 ≤ euclidNormSq4 v :=
  Finset.single_le_sum (f := fun i ↦ (v i)^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)

lemma time_bound {v : Spacetime4} {R : ℝ} (hR : 0 < R) (h : euclidNormSq4 v ≤ R^2) :
    -R ≤ v 0 ∧ v 0 ≤ R := by
  have ht := (time_sq v).trans h
  constructor <;> nlinarith

lemma shifted_bound (v : Spacetime4) (s R B : ℝ)
    (hR : 0 < R) (h : euclidNormSq4 (v - timeVec4 s) ≤ R^2) (hs : |s| ≤ B) :
    euclidNormSq4 v ≤ (R+B)^2 := by
  have hb := time_bound hR h
  have he : euclidNormSq4 v = euclidNormSq4 (v - timeVec4 s) + 2 * s * (v 0 - s) + s^2 := by
    simp [euclidNormSq4, Fin.sum_univ_four, timeVec4]
    ring
  rw [he]
  have hm : s * (v 0 - s) ≤ B*R := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hs (abs_le.mpr (by simpa [timeVec4] using hb)) (abs_nonneg _)
      ((abs_nonneg _).trans hs)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hsq
  nlinarith

def shift {n : ℕ} (s : Fin n → ℝ) (x : SpacetimeN n) : SpacetimeN n :=
  fun i ↦ x i - timeVec4 (s i)

lemma pull_shift {n : ℕ} (F : Test n) (s : Fin n → ℝ) (B δ : ℝ)
    (hb : 0 ≤ B) (hs : ∀ i, |s i| ≤ B) (hd : 0 < δ)
    (hsep : ∀ x : SpacetimeN n, F.1 (shift s x) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → δ^2 ≤ euclidNormSq4 (x i - x j)) :
    ∃ H : Test n, ∀ x, H.1 x = F.1 (shift s x) := by
  obtain ⟨_, R, _, hR, h⟩ := F.2
  let H := SchwartzMap.compSubConstCLM ℂ (fun i ↦ timeVec4 (s i)) F.1
  refine ⟨⟨H, δ, R+B, hd, by linarith, ?_⟩, fun _ ↦ rfl⟩
  intro x hx
  change F.1 (shift s x) ≠ 0 at hx
  exact ⟨fun i ↦ shifted_bound _ _ _ _ hR ((h _ hx).1 i) (hs i), hsep x hx⟩

lemma translate {n : ℕ} (F : Test n) (s : ℝ) :
    ∃ K : Test n, ∀ x, K.1 x = F.1 (fun i ↦ x i - timeVec4 s) := by
  obtain ⟨δ, _, hd, _, h⟩ := F.2
  apply pull_shift F (fun _ ↦ s) |s| δ (abs_nonneg _) (fun _ ↦ le_rfl) hd
  intro x hx i j hij
  simpa only [shift, sub_sub_sub_cancel_right] using (h _ hx).2 i j hij

lemma invert {n : ℕ} (F : Test n) :
    ∃ H : Test n, ∀ x, H.1 x = F.1 (fun i ↦ -x i) := by
  obtain ⟨δ, R, hd, hR, h⟩ := F.2
  let H := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := SpacetimeN n)).toContinuousLinearEquiv F.1
  refine ⟨⟨H, δ, R, hd, hR, ?_⟩, fun _ ↦ rfl⟩
  intro x hx
  have hh := h (-x) hx
  have hn (v : Spacetime4) : euclidNormSq4 (-v) = euclidNormSq4 v := by
    simp [euclidNormSq4]
  constructor
  · intro i
    simpa only [Pi.neg_apply, hn] using hh.1 i
  intro i j hij
  have he : (-x) i - (-x) j = -(x i - x j) := by simp only [Pi.neg_apply]; abel
  simpa only [he, hn] using hh.2 i j hij

lemma separate (F : Test 2) :
    ∀ᶠ t : ℝ in atTop, ∃ H : Test 2, ∀ x,
      H.1 x = F.1 (shift ![t,-t] x) := by
  obtain ⟨_, R, _, hR, h⟩ := F.2
  filter_upwards [eventually_ge_atTop (R + 1)] with t ht
  have ht' : 0 ≤ t := by linarith
  refine pull_shift F ![t,-t] t 1 ht' ?_ one_pos ?_
  · intro i
    fin_cases i <;> simp [abs_of_nonneg ht']
  intro x hx i j hij
  have h0 := (time_bound hR ((h _ hx).1 0)).1
  have h1 := (time_bound hR ((h _ hx).1 1)).2
  simp [shift, timeVec4] at h0 h1
  refine le_trans ?_ (time_sq _)
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | (simp; linarith [le_abs_self (x 0 0 - x 1 0), neg_le_abs (x 1 0 - x 0 0)])

def invO : O4Group := ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
lemma e4_inv (v x : Spacetime4) : e4Act (v, invO) x = v - x := by
  simp [e4Act, invO, Matrix.neg_mulVec, sub_eq_add_neg]
lemma e4_shift (v x : Spacetime4) : e4Act (v, 1) x = v + x := by
  change v + (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec x = _
  rw [Matrix.one_mulVec]

end
end Aperanton.OSSupport



/-! The OS time identity on tests of both time signs forces the specified
connected variance to be nonpositive. This concerns the unrestricted bridge
in TwoWallsToClayMillennium4D. It does not apply to a positive-time domain. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Set Topology
open Aperanton.TwoWallsToClayMillennium4D
namespace Aperanton.OSSupport
noncomputable section

lemma refl_neg (v : Spacetime4) : timeRefl4 (-v) = -timeRefl4 v := by
  ext i
  by_cases h : i = 0 <;> simp [timeRefl4, h]

lemma refl_sub (v : Spacetime4) (t : ℝ) :
    timeRefl4 (v - timeVec4 t) = timeRefl4 v - timeVec4 (-t) := by
  ext i
  by_cases h : i = 0 <;> simp [timeRefl4, timeVec4, h]
  ring

lemma tv_neg (t : ℝ) : timeVec4 (-t) = -timeVec4 t := by
  ext i
  by_cases h : i = 0 <;> simp [timeVec4,h]

lemma tv_double (t : ℝ) : timeVec4 (2*t) = timeVec4 t + timeVec4 t := by
  ext i
  by_cases h : i = 0 <;> simp [timeVec4, h, two_mul]

lemma time_zero : timeVec4 0 = 0 := by ext i; simp [timeVec4]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {D : CompactSimpleGaugeData4D G}

theorem unrestricted_bridge_impossible (T : ClayMillenniumYangMills4D G D) : False := by
  let f := T.f_var
  let F := T.f_var_pair
  obtain ⟨u, hu⟩ := invert f
  have hmean : T.schwinger 1 u = T.schwinger 1 f := by
    apply T.hSchwinger_E4 1 (0, invO) f u
    intro x
    simp only [hu, e4_inv, zero_sub]
  let v := T.osState u
  let c := inner ℂ T.Ω v
  have hc : c = T.schwinger 1 f := (T.hOS_vac_inner u).trans hmean
  have lim : Tendsto (fun t : ℝ ↦ ‖inner ℂ v (T.U_tube 0 (timeVec4 (2*t)) v)‖)
      atTop (𝓝 (‖T.schwinger 1 f‖^2)) := by
    have hv := (T.hvac_ergodic v).comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have h := ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hv).norm
    have he : ‖inner ℂ v (c • T.Ω)‖ = ‖T.schwinger 1 f‖^2 := by
      rw [inner_smul_right, norm_mul]
      have heq : ‖inner ℂ v T.Ω‖ = ‖c‖ := norm_inner_symm _ _
      rw [heq]
      change ‖c‖ * ‖c‖ = _
      rw [hc, sq]
    rw [← he]
    exact h
  have hle : (T.schwinger 2 F).re ≤ ‖T.schwinger 1 f‖^2 := by
    apply ge_of_tendsto lim
    filter_upwards [separate F, eventually_ge_atTop (0:ℝ)] with t h ht
    obtain ⟨H, hH⟩ := h
    obtain ⟨g, hg⟩ := translate f (-t)
    obtain ⟨K, hK⟩ := translate F t
    obtain ⟨J, hJ⟩ := translate H (-t)
    obtain ⟨L, hL⟩ := invert J
    have hs : T.schwinger 2 K = T.schwinger 2 F := by
      apply T.hSchwinger_E4 2 (-timeVec4 t, 1) F K
      intro x
      simp only [hK, e4_shift, sub_eq_add_neg, add_comm]
    have hi : T.schwinger 2 L = T.schwinger 2 H := by
      apply T.hSchwinger_E4 2 (timeVec4 t, invO) H L
      intro x
      simp only [hL, hJ, e4_inv, tv_neg, sub_eq_add_neg, add_comm, neg_neg]
    have hFK : inner ℂ (T.osState g) (T.U_tube 0 (timeVec4 (2*t)) (T.osState g)) =
        T.schwinger 2 F := by
      refine (T.hOS_time_bridge g g (2*t) K (by positivity) ?_).trans hs
      intro x
      rw [hK, hg, hg]
      unfold F
      rw [T.hf_var_pair]
      have he : x 1 - timeVec4 (2*t) - timeVec4 (-t) = x 1 - timeVec4 t := by
        rw [tv_double, tv_neg]; abel
      simp only [f, refl_sub, he]
    have hHG : inner ℂ (T.osState g) (T.osState g) = T.schwinger 2 H := by
      have hh := T.hOS_time_bridge g g 0 H le_rfl
      rw [time_zero, T.hTube_zero, ContinuousLinearMap.id_apply] at hh
      apply hh
      intro x
      rw [hH, hg, hg]
      unfold F
      rw [T.hf_var_pair]
      simp [f, shift, refl_sub]
    have hLU : inner ℂ v (T.U_tube 0 (timeVec4 (2*t)) v) = T.schwinger 2 H := by
      refine (T.hOS_time_bridge u u (2*t) L (by positivity) ?_).trans hi
      intro x
      rw [hL, hJ, hH, hu, hu]
      unfold F
      rw [T.hf_var_pair]
      have e0 : -x 0 - timeVec4 (-t) - timeVec4 t = -x 0 := by rw [tv_neg]; abel
      have e1 : -x 1 - timeVec4 (-t) - timeVec4 (-t) = -(x 1 - timeVec4 (2*t)) := by
        rw [tv_double, tv_neg]; abel
      simp only [f, shift, Matrix.cons_val_zero, Matrix.cons_val_one, e0, e1, refl_neg]
    calc
      _ ≤ ‖T.schwinger 2 F‖ := Complex.re_le_norm _
      _ ≤ ‖T.osState g‖ * ‖T.osState g‖ := by
        rw [← hFK]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (T.hTube_contr 0 _ (timeVec4_mem_closedForwardCone (by positivity)) _) (norm_nonneg _))
      _ = _ := by
        rw [hLU, ← hHG, inner_self_eq_norm_sq_to_K, ← sq]
        simp
  exact (not_lt_of_ge hle) (sub_pos.mp T.hPos_variance)

theorem no_unrestricted_target : IsEmpty (ClayMillenniumYangMills4D G D) :=
  ⟨unrestricted_bridge_impossible⟩

/-- No data meet both hypotheses of `two_walls_imply_clay_millennium_yang_mills_4D` of root
    1373: a `Wall1ColdRoute4D` and a `Wall2GroundedCorrelatorControl4D` give an inhabitant of
    the target structure, which has none. -/
theorem no_wall2_of_wall1 (hWall1 : Wall1ColdRoute4D D.swapDefect (oneLoopSlope D.c_R)) :
    IsEmpty (Wall2GroundedCorrelatorControl4D G D) := by
  refine ⟨fun hWall2 ↦ ?_⟩
  obtain ⟨_, T, _⟩ := two_walls_imply_clay_millennium_yang_mills_4D G D hWall1 hWall2
  exact unrestricted_bridge_impossible T

end
end Aperanton.OSSupport
