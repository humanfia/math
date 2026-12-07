module

public import Poincare.Geometrization.Chapter03.LipschitzEnvelope
public import Mathlib.Topology.MetricSpace.GromovHausdorff

@[expose] public section

/-!
# GC blueprint, Chapter 3: compact Gromov--Hausdorff distance

This file binds MC03 to mathlib's Hausdorff distance on nonempty compact
subsets and its Gromov--Hausdorff metric on isometry classes of nonempty
compact metric spaces.
-/

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- Hausdorff distance between two nonempty compact subsets of one metric
space. -/
def compactHausdorffDist {Z : Type*} [MetricSpace Z]
    (A B : NonemptyCompacts Z) : ℝ :=
  Metric.hausdorffDist (A : Set Z) (B : Set Z)

/-- The Hausdorff distance agrees with the max-of-suprema formula printed in
MC03.  Compactness supplies the boundedness required by the real suprema. -/
theorem compactHausdorffDist_eq_max_sSup_infDist
    {Z : Type*} [MetricSpace Z] (A B : NonemptyCompacts Z) :
    compactHausdorffDist A B =
      max (sSup ((fun a ↦ Metric.infDist a (B : Set Z)) '' (A : Set Z)))
        (sSup ((fun b ↦ Metric.infDist b (A : Set Z)) '' (B : Set Z))) := by
  let SA : Set ℝ := (fun a ↦ Metric.infDist a (B : Set Z)) '' (A : Set Z)
  let SB : Set ℝ := (fun b ↦ Metric.infDist b (A : Set Z)) '' (B : Set Z)
  have hSA_nonempty : SA.Nonempty := A.nonempty.image _
  have hSB_nonempty : SB.Nonempty := B.nonempty.image _
  have hSA_bdd : BddAbove SA := by
    exact A.isCompact.bddAbove_image
      (Metric.continuous_infDist_pt (B : Set Z)).continuousOn
  have hSB_bdd : BddAbove SB := by
    exact B.isCompact.bddAbove_image
      (Metric.continuous_infDist_pt (A : Set Z)).continuousOn
  have hfinite : Metric.hausdorffEDist (A : Set Z) (B : Set Z) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded
  change Metric.hausdorffDist (A : Set Z) (B : Set Z) = max (sSup SA) (sSup SB)
  apply le_antisymm
  · apply Metric.hausdorffDist_le_of_infDist
    · obtain ⟨a, ha⟩ := A.nonempty
      have hzero : 0 ≤ sSup SA := by
        exact Metric.infDist_nonneg.trans
          (le_csSup hSA_bdd ⟨a, ha, rfl⟩)
      exact hzero.trans (le_max_left _ _)
    · intro a ha
      exact (le_csSup hSA_bdd ⟨a, ha, rfl⟩).trans (le_max_left _ _)
    · intro b hb
      exact (le_csSup hSB_bdd ⟨b, hb, rfl⟩).trans (le_max_right _ _)
  · apply max_le
    · apply csSup_le hSA_nonempty
      rintro _ ⟨a, ha, rfl⟩
      exact Metric.infDist_le_hausdorffDist_of_mem ha hfinite
    · apply csSup_le hSB_nonempty
      rintro _ ⟨b, hb, rfl⟩
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hb
        (by simpa [Metric.hausdorffEDist_comm] using hfinite)

/-- Gromov--Hausdorff distance between nonempty compact metric spaces. -/
def compactGHDist
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] : ℝ :=
  GromovHausdorff.ghDist X Y

/-- Every pair of isometric embeddings into a common ambient metric space
gives an upper bound for compact Gromov--Hausdorff distance. -/
theorem compactGHDist_le_ambientHausdorff
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {Z : Type*} [MetricSpace Z] {i : X → Z} {j : Y → Z}
    (hi : Isometry i) (hj : Isometry j) :
    compactGHDist X Y ≤ Metric.hausdorffDist (Set.range i) (Set.range j) := by
  exact GromovHausdorff.ghDist_le_hausdorffDist hi hj

/-- Compact Gromov--Hausdorff distance vanishes exactly on isometry
classes.  Thus it is a genuine metric after quotienting compact metric
spaces by isometry. -/
theorem compactGHDist_eq_zero_iff_isometryEquiv
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    compactGHDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) := by
  change dist (GromovHausdorff.toGHSpace X) (GromovHausdorff.toGHSpace Y) = 0 ↔ _
  rw [dist_eq_zero]
  exact GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv

/-- A finite internal `ε`-net, equipped with its restricted metric, lies at
compact Gromov--Hausdorff distance at most `ε` from the ambient compact
space. -/
theorem compactGHDist_centers_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {ε : ℝ≥0} (N : WitnessedFiniteNet ε (Set.univ : Set X)) :
    @compactGHDist X _ _ _ N.centers _
      (@Finite.compactSpace N.centers inferInstance N.finite_centers.to_subtype)
      (N.centers_nonempty Set.univ_nonempty).to_subtype ≤ (ε : ℝ) := by
  letI : Nonempty N.centers :=
    (N.centers_nonempty Set.univ_nonempty).to_subtype
  letI : Finite N.centers := N.finite_centers.to_subtype
  refine (compactGHDist_le_ambientHausdorff
    (i := id) (j := (fun s : N.centers ↦ (s : X))) isometry_id isometry_subtype_coe).trans ?_
  apply Metric.hausdorffDist_le_of_mem_dist ε.2
  · rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs, hxs⟩ := N.isCover (Set.mem_univ x)
    refine ⟨s, ⟨⟨s, hs⟩, rfl⟩, ?_⟩
    change edist x s ≤ (ε : ℝ≥0∞) at hxs
    rw [edist_dist] at hxs
    exact ENNReal.ofReal_le_coe.mp hxs
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, ⟨s, rfl⟩, by simp⟩

/-- The infimum in compact Gromov--Hausdorff distance is realized by
isometric copies in the universal `ℓ∞` ambient space. -/
theorem exists_isometric_embeddings_compactGHDist_eq_hausdorff
    (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ∃ i : X → lp (fun _ : ℕ ↦ ℝ) ∞, ∃ j : Y → lp (fun _ : ℕ ↦ ℝ) ∞,
      Isometry i ∧ Isometry j ∧
        compactGHDist X Y = Metric.hausdorffDist (Set.range i) (Set.range j) := by
  simpa only [compactGHDist] using GromovHausdorff.ghDist_eq_hausdorffDist X Y

/-- Compact Gromov--Hausdorff convergence of a sequence means precisely that
its Gromov--Hausdorff distances to the limit tend to zero. -/
def CompactGHConverges
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] : Prop :=
  Tendsto (fun n ↦ compactGHDist (X n) Y) atTop (nhds 0)

/-- Equivalently, compact GH convergence is ordinary convergence in
mathlib's metric space of compact metric spaces up to isometry. -/
theorem compactGHConverges_iff_tendsto_toGHSpace
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)]
    (Y : Type*) [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    CompactGHConverges X Y ↔
      Tendsto (fun n ↦ GromovHausdorff.toGHSpace (X n)) atTop
        (nhds (GromovHausdorff.toGHSpace Y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  rfl

end

end Poincare.Geometrization.Chapter03
