module

public import Poincare.Geometrization.Chapter03.FiniteNets

@[expose] public section

/-!
# GC blueprint, Chapter 4: comparison targets and finite nets

This file starts Chapter 4 in source order with the unnumbered lemma at
`master207A.tex:2044`.  An expanding map into a space with a finite
`η / 3`-net transfers the same cardinal bound to an internal `η`-net of
the source.  Neither continuity nor surjectivity of the map is used.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A finite net in a comparison target bounds finite separated subsets
of the source of any distance-expanding map. -/
theorem finite_separated_ncard_le_of_expanding_map
    {A K : Type*} [MetricSpace A] [MetricSpace K]
    {η : ℝ≥0} (hη : η ≠ 0)
    (Φ : A → K) (hΦ : ∀ x y, dist x y ≤ dist (Φ x) (Φ y))
    (N : WitnessedFiniteNet (η / 3) (Set.univ : Set K))
    (T : Set A) (_hTfinite : T.Finite)
    (hTsep : IsSeparatedAtLeast (η : ℝ) T) :
    T.ncard ≤ N.centers.ncard := by
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    apply dist_eq_zero.mp
    apply le_antisymm
    · calc
        dist x y ≤ dist (Φ x) (Φ y) := hΦ x y
        _ = 0 := by rw [hxy, dist_self]
    · exact dist_nonneg
  have himageSep : IsSeparatedAtLeast (η : ℝ) (Φ '' T) := by
    intro u hu v hv huv
    obtain ⟨x, hxT, rfl⟩ := hu
    obtain ⟨y, hyT, rfl⟩ := hv
    have hxy : x ≠ y := fun h ↦ huv (congrArg Φ h)
    exact (hTsep hxT hyT hxy).trans (hΦ x y)
  have hthird : 2 * ((η / 3 : ℝ≥0) : ℝ) < (η : ℝ) := by
    have hηreal : 0 < (η : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hη)
    push_cast
    linarith
  have himage := N.ncard_le_of_isSeparatedAtLeast
    (T := Φ '' T) (Set.subset_univ _) himageSep hthird
  rw [← Set.ncard_image_of_injective T hΦinj]
  exact himage.2

/-- The first Chapter 4 lemma: an expanding map to a compact comparison
target carrying an `η/3`-net produces an internal `η`-net of the source
with no more centers. -/
theorem exists_finiteNet_of_compact_comparison_target
    {A K : Type*} [MetricSpace A] [Nonempty A]
    [MetricSpace K] [CompactSpace K]
    {η : ℝ≥0} (hη : η ≠ 0)
    (Φ : A → K) (hΦ : ∀ x y, dist x y ≤ dist (Φ x) (Φ y))
    (N : WitnessedFiniteNet (η / 3) (Set.univ : Set K)) :
    ∃ M : WitnessedFiniteNet η (Set.univ : Set A),
      M.centers.ncard ≤ N.centers.ncard := by
  have hηreal : 0 < (η : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hη)
  obtain ⟨S, hSuniv, hSfinite, hScard, hScover⟩ :=
    exists_strict_finiteNet_of_finite_separated_ncard_le
      (Set.univ : Set A) hηreal N.centers.ncard
      (fun T _ hTfinite hTsep ↦
        finite_separated_ncard_le_of_expanding_map hη Φ hΦ N T hTfinite hTsep)
  let M : WitnessedFiniteNet η (Set.univ : Set A) :=
    { centers := S
      centers_subset := hSuniv
      finite_centers := hSfinite
      isCover := by
        intro x hx
        obtain ⟨s, hsS, hxs⟩ := hScover x hx
        refine ⟨s, hsS, ?_⟩
        change edist x s ≤ (η : ℝ≥0∞)
        rw [edist_dist]
        exact ENNReal.ofReal_le_coe.mpr hxs.le }
  exact ⟨M, hScard⟩

end

end Poincare.Geometrization.Chapter04
