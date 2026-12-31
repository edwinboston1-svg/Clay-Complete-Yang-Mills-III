/-
  Aperanton.ClassLawBoundsCurvatureMultipliersByTheFigureEightLoop4D
  A necessary condition read off the class law of the seventh statement: the curvature multipliers
  of a tower are bounded by its figure-eight loop multiplier.
-/
import Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D

set_option linter.style.header false

/-!
# The class law bounds the curvature multipliers by the figure-eight loop multiplier

WHAT IT PROVES. For every tower with IsReflWiredRenormPackage4D, at every level, every curvature
multiplier plus its mixing weights is at most a fixed multiple of the figure-eight loop
multiplier, and of the spacing times the electric-magnetic loop multiplier. FROM WHICH HYPOTHESES:
the class law (L2) of the tower, and nothing else. ITS STRENGTH: a tool of the seventh statement;
it proves none of the thirteen clauses. It says that the class cannot scale a curvature channel up
without scaling the figure-eight channel, whose lattice field is the bare curvature bilinear, by
the same factor.

The kernel accepted this text on 2026-12-11 (the check `f9dc622aec3d`). `Target` is the
statement as it was fixed before the proof was read; `claim` is the proof.
-/

namespace Aperanton.ClassLawBoundsCurvatureMultipliersByTheFigureEightLoop4D

/-- The statement that was put to the kernel, which `claim` proves. -/
def Target : Prop :=
  (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d d_F : ℕ} (C :
    Aperanton.LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d) (R_aux :
    Aperanton.ContUnitaryRep G d_F) (M₁ : ℕ) (K : ℕ → ℕ) (a_lat : ℕ → ℝ) (base :
    Aperanton.MultiChannelWightmanAndEMT4D.CurvatureRenormTower4D) (p_uv :
    Aperanton.MultiChannelWightmanAndEMT4D.FullChannelIdx4D → ℕ) {Higher : Type} {higherRank :
    Higher → ℕ} (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
    (Aperanton.ClayCompleteJaffeWittenTarget4D.DisplacedPlaqMonomial4D ⊕
    Aperanton.ClayCompleteJaffeWittenTarget4D.ClosedLoopPoly4D ⊕
    Aperanton.ClayCompleteJaffeWittenTarget4D.ClosedLoopPoly4D)), (∀ m : ℕ, 0 < a_lat m) →
    Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.IsReflWiredRenormPackage4D C
    R_aux M₁ K a_lat base p_uv higherEmbed → (∃ κ : ℝ, 0 ≤ κ ∧ ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0
    → c ≠ 0 → d' ≠ 0 → ∀ (i j k l : Fin 4) (m : ℕ), |base.Z_curvQuad i j k l m| + (Finset.sum
    (Finset.univ : Finset (Fin 4)) fun i' : Fin 4 => Finset.sum (Finset.univ : Finset (Fin 4)) fun
    j' : Fin 4 => Finset.sum (Finset.univ : Finset (Fin 4)) fun k' : Fin 4 => Finset.sum
    (Finset.univ : Finset (Fin 4)) fun l' : Fin 4 => |base.curvQuadMix i j k l m i' j' k' l'|) ≤ κ
    * base.Z_loopPoly (Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.figEightHead a
    b c d') m) ∧ (∃ κ : ℝ, 0 ≤ κ ∧ ∀ (j' k' l' : Fin 4), j' ≠ 0 → k' ≠ 0 → l' ≠ 0 → ∀ (i j k l :
    Fin 4) (m : ℕ), |base.Z_curvQuad i j k l m| + (Finset.sum (Finset.univ : Finset (Fin 4)) fun
    i' : Fin 4 => Finset.sum (Finset.univ : Finset (Fin 4)) fun j'' : Fin 4 => Finset.sum
    (Finset.univ : Finset (Fin 4)) fun k'' : Fin 4 => Finset.sum (Finset.univ : Finset (Fin 4))
    fun l'' : Fin 4 => |base.curvQuadMix i j k l m i' j'' k'' l''|) ≤ κ * (a_lat m *
    base.Z_loopPoly (Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.emCovDerivHead
    j' k' l') m)))

theorem ratio_aux {P X Z B c : ℝ} (hP : 0 < P) (hB0 : 0 ≤ B) (hc : 0 < c)
    (h1 : P * X ≤ B) (h2 : c ≤ P * Z) : X ≤ B / c * Z := by
  have hZ : c / P ≤ Z := by
    rw [div_le_iff₀ hP]
    exact h2.trans_eq (mul_comm P Z)
  have hX : X ≤ B / P := by
    rw [le_div_iff₀ hP]
    exact (mul_comm X P).trans_le h1
  have hsplit : B / P = B / c * (c / P) := by
    have hc' : c ≠ 0 := hc.ne'
    rw [div_mul_div_comm, mul_comm B c, mul_div_mul_left _ _ hc']
  calc X ≤ B / P := hX
    _ = B / c * (c / P) := hsplit
    _ ≤ B / c * Z := mul_le_mul_of_nonneg_left hZ (div_nonneg hB0 hc.le)

theorem claim : Target := by
  unfold Target
  intro G _ _ _ _ _ _ _ _ d d_F C R_aux M₁ K a_lat base p_uv Higher higherRank higherEmbed ha hw
  obtain ⟨B, hB0, hB⟩ := hw.hcurv_bare_bdd
  obtain ⟨c, hc, hlo⟩ := hw.hfig8_bare_lo
  obtain ⟨ce, hce, hloe⟩ := hw.hem_bare_lo
  refine ⟨⟨B / c, div_nonneg hB0 hc.le, ?_⟩, ⟨B / ce, div_nonneg hB0 hce.le, ?_⟩⟩
  · intro a b c' d' ha0 hb0 hc0 hd0 i j k l m
    have h2 := hlo a b c' d' ha0 hb0 hc0 hd0 m
    rw [hw.hp_fig8 a b c' d' ha0 hb0 hc0 hd0] at h2
    exact ratio_aux (pow_pos (ha m) _) hB0 hc (hB i j k l m) h2
  · intro j' k' l' hj0 hk0 hl0 i j k l m
    have h2 := hloe j' k' l' hj0 hk0 hl0 m
    rw [hw.hp_em j' k' l' hj0 hk0 hl0, pow_succ, mul_assoc] at h2
    exact ratio_aux (pow_pos (ha m) _) hB0 hce (hB i j k l m) h2

end Aperanton.ClassLawBoundsCurvatureMultipliersByTheFigureEightLoop4D
