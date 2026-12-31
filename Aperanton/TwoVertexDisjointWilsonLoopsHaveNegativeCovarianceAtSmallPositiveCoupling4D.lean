import Aperanton.UnitQuaternionsAsSpecialUnitaryMatrices4D
import Aperanton.NegativeWeightOfBothTwistedWilsonStrips4D
import Aperanton.CentralSignOfAnArbitraryWilsonWord4D
import Aperanton.MatchingBothStripsToTheirPlaquetteProducts4D
import Aperanton.TheFirstNonzeroTermOfTwoDisjointWilsonLoops4D

/-!
# Two vertex-disjoint Wilson loops have negative covariance at small positive coupling

On the free box [0,4] × [0,1]³ use independent probability Haar links and
the ordinary trace in the two-dimensional representation of SU(2), modeled
by unit quaternions. The density is proportional to the exponential of half
the coupling times the sum of the 78 plaquette traces.

The two simple loops on opposite time slices have fourteen links each.
The coefficient of degree fifteen in their covariance is -1 / 2^30.
All functions, measures, incidences, and witnesses are fixed in this module
and its imports. The final theorem has no hypotheses. It addresses the sign
of an off-diagonal covariance on one finite lattice.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

noncomputable section

namespace WilsonStrip.Box

open MeasureTheory Link WilsonLoopFillings4D Aperanton.WilsonLoopLeadingTerm4D

abbrev Field := Fin 92 → Link

def plaquette (p : Face) (u : Field) : ℝ := traceWord (U u) (faceWord p)
def first (u : Field) : ℝ := traceWord (U u) loopWordX
def second (u : Field) : ℝ := traceWord (U u) loopWordY

def loopCovariance : ℝ → ℝ := covariance (productHaar 92) plaquette first second

theorem independent : IndependentTranslations (productHaar 92) U :=
  product_haar_translations

theorem continuous_walk (w : Word) : Continuous (fun u : Field => walk (U u) w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    simp only [walk_cons]
    apply Continuous.mul _ ih
    cases a with
    | mk n b =>
      cases b
      · exact continuous_U n
      · exact (continuous_U n).inv

theorem continuous_word (w : Word) : Continuous (fun u : Field => traceWord (U u) w) :=
  continuous_tr.comp (continuous_walk w)

theorem continuous_face (p : Face) : Continuous (plaquette p) := continuous_word _

theorem center_flips :
    ∃ flips : Flips (productHaar 92) plaquette signs,
      Transforms flips first targetX ∧ Transforms flips second targetY := by
  have hh (e : Edge) := independent.word_parity (edgeId e)
    (lt_trans (edgeId_lt e) (show 60 < 92 by decide))
  choose act hp h using hh
  have trans (e : Edge) (w : Word) (u : Field) :
      traceWord (U (act e u)) w =
        (if parity (edgeId e) w then (-1 : ℝ) else 1) * traceWord (U u) w := h e w u
  have hf (e : Edge) (p : Face) (u : Field) :
      plaquette p (act e u) = signs e p * plaquette p u := by
    rw [← faceParity]; exact trans e _ _
  refine ⟨⟨act, hp, signs_pm, hf⟩, ?_, ?_⟩
  · intro e u
    rw [← loopParityX]
    exact trans e _ _
  · intro e u
    rw [← loopParityY]
    exact trans e _ _

theorem weight_of_strip (fs : List Face) (nd : fs.Nodup)
    (hj : JointFilling (productHaar 92) (fun u => first u * second u *
      traces (U u) (fs.map faceWord)) 14) :
    rawWeight (productHaar 92) plaquette (fun u => first u * second u) fs.toFinset =
      -(1/65536) := by
  have eq (u : Field) :
      (∏ p ∈ fs.toFinset, plaquette p u) = traces (U u) (fs.map faceWord) := by
    rw [List.prod_toFinset _ nd, traces, List.map_map]
    rfl
  have hc : Continuous (fun u : Field => first u * second u *
      ∏ p ∈ fs.toFinset, plaquette p u) :=
    ((continuous_word loopWordX).mul (continuous_word loopWordY)).mul
      (continuous_finsetProd _ fun p _ => continuous_face p)
  unfold rawWeight
  simp_rw [eq] at hc ⊢
  rw [hj.integral (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  norm_num

theorem weightX :
    rawWeight (productHaar 92) plaquette (fun u => first u * second u) stripFacesX =
      -(1/65536) := by
  rw [← facesX_set]
  exact weight_of_strip facesX facesX_nodup (presentationX independent)

theorem weightY :
    rawWeight (productHaar 92) plaquette (fun u => first u * second u) stripFacesY =
      -(1/65536) := by
  rw [← facesY_set]
  exact weight_of_strip facesY facesY_nodup (presentationY independent)

/-- An exact factorization at every coupling with a coefficient continuous at zero. -/
theorem leading_term :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ g 0 = -(1 / 2 ^ 30) ∧
      ∀ t, loopCovariance t = t ^ 15 * g t := by
  obtain ⟨flips, hx, hy⟩ := center_flips
  exact order_fifteen flips continuous_face (continuous_word loopWordX) (continuous_word loopWordY)
    hx hy singleX_card singleY_card joint_card stripFaces_distinct joint_strips_iff weightX weightY

open Filter Topology in
theorem normalized_limit :
    Tendsto (fun t => loopCovariance t / t ^ 15) (𝓝[>] 0) (𝓝 (-(1 / 2 ^ 30))) := by
  obtain ⟨g, hg, hg0, eq⟩ := leading_term
  rw [← hg0]
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [eq, mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]

theorem negative_covariance :
    ∃ radius : ℝ, 0 < radius ∧ ∀ t, 0 < t → t < radius → loopCovariance t < 0 := by
  obtain ⟨g, hg, hg0, eq⟩ := leading_term
  exact negative_for_small_positive_coupling hg hg0 eq

/-- One explicit counterexample to the proposed same-sign rule for disjoint loops. -/
theorem two_disjoint_loops :
    simpleClosedWord loopWordX ∧ simpleClosedWord loopWordY ∧
    loopWordX.length = 14 ∧ loopWordY.length = 14 ∧
    List.Disjoint (loopWordX.map linkStart) (loopWordY.map linkStart) ∧
    List.Disjoint (loopWordX.map Prod.fst) (loopWordY.map Prod.fst) ∧
    ∃ radius : ℝ, 0 < radius ∧ ∀ t, 0 < t → t < radius →
      covariance (productHaar 92) plaquette first second t < 0 :=
  ⟨loopX_simple, loopY_simple, loopWordX_length, loopWordY_length,
    loopVerticesDisjoint, loopLinksDisjoint, negative_covariance⟩

end WilsonStrip.Box
