-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/CoverDegree.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

public import Submission.Seed.HSPort.hs_newman.Cyclic.GermDescent
public import Submission.Seed.HSPort.hs_newman.Cyclic.QuotientManifold
public import Submission.Seed.HSPort.hs_newman.EmbeddedSupportClass
public import Submission.Seed.HSPort.hs_newman.QuotientLocalCharts

/-!
# Covering multiplication for the compactified degree class

This combines the shared covering formula, descended orientations, and compact
manifold fundamental classes with the concrete source class used by degree.
-/

public section

set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [T2Space X] [T2Space Y] [RegularSpace X] [LocallyCompactSpace X]
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A compact oriented source class pushes forward to a multiple of the
covering's number of sheets. -/
theorem cover_pushforward_embeddedSupportClass
    (i : C(X, EuclideanSpace ℝ (Fin 3))) (hi : IsOpenEmbedding i)
    (π : C(X, Y)) (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (hc : ∀ y : Y, Nonempty (Cyclic.CoverChart π y ι))
    (hsym : ∀ x x', π x = π x' → ∃ g : X ≃ₜ X,
      (∀ z, π (g z) = π z) ∧ g x = x' ∧
        Cyclic.Relative.pushLocalFamily g (fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1) =
          fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1)
    (L : Set Y) (hL : IsCompact L) (hK : IsCompact (π ⁻¹' L)) :
    ∃ ν : Relative.homology Lᶜ 3,
      Cyclic.Relative.supportMap π (π ⁻¹' L) L Subset.rfl 3
        (Relative.embeddedSupportClass i hi (π ⁻¹' L) hK 3
          ((Relative.orientedEuclideanCoordinate 1).symm 1)) = (Fintype.card ι : ℤ) • ν := by
  let e := Relative.embeddedEuclideanCoordinate 1 i hi
  have he : Cyclic.Relative.LocallyRepresented (fun x => (e x).symm 1) := by
    intro x
    obtain ⟨K, _, hKn, a, ha⟩ := Relative.embeddedEuclideanCoordinate_compactlyRepresented 1 i hi x
    exact ⟨K, hKn, a, ha⟩
  obtain ⟨eY, heY, htransport⟩ := Cyclic.Relative.exists_descended_orientation π hc e he hsym
  have hY : Cyclic.Relative.LocallyEuclidean3 Y :=
    local_euclidean_charts_of_openEmbedding i hi π hπ.isLocalHomeomorph hsurj
  let : LocallyCompactSpace Y := hY.locallyCompactSpace
  obtain ⟨ν, hν⟩ := Cyclic.Relative.exists_class_localizePoint hY
    (Cyclic.Relative.isLocalOrientation_of_locallyRepresented heY) hL
  let c : ∀ y ∈ L, Cyclic.CoverChart π y ι := fun y _ => Classical.choice (hc y)
  let μ := Relative.embeddedSupportClass i hi (π ⁻¹' L) hK 3
    ((Relative.orientedEuclideanCoordinate 1).symm 1)
  have hlocal : ∀ y (hy : y ∈ L) j,
      (c y hy).pointEquiv j 3
        (Cyclic.Relative.localizePoint ((c y hy).point j)
          (show (c y hy).point j ∈ π ⁻¹' L from
            (congrArg (fun z => z ∈ L) ((c y hy).point_maps j)).mpr hy) 3 μ) =
        Cyclic.Relative.localizePoint y hy 3 ν := by
    intro y hy j
    have hx : (c y hy).point j ∈ π ⁻¹' L := by
      change π ((c y hy).point j) ∈ L
      rw [(c y hy).point_maps]
      exact hy
    have hgen : Cyclic.Relative.localizePoint ((c y hy).point j) hx 3 μ =
        (e ((c y hy).point j)).symm 1 :=
      Relative.embeddedSupportClass_generator 1 i hi (π ⁻¹' L) hK _ hx
    rw [hgen]
    exact (htransport y (c y hy) j).trans (hν y hy).symm
  have hpush := Cyclic.Relative.coverPushforward_eq_card_smul π L 3 c μ ν hlocal
    (Cyclic.Relative.localizePoint_detect hY hL)
  refine ⟨ν, ?_⟩
  have hcast : (Fintype.card ι : ℤ) • ν = (Fintype.card ι) • ν := by simp only [natCast_zsmul]
  exact hpush.trans hcast.symm

/-- The number of covering sheets divides the local degree whenever the
compactified degree map factors through that oriented covering. -/
theorem covering_dvd_localDegree
    {W : Set (EuclideanSpace ℝ (Fin 3))} {f : C(closure W, EuclideanSpace ℝ (Fin 3))}
    {y : EuclideanSpace ℝ (Fin 3)} (D : CompactifiedLocalMap W f y)
    (i : C(X, EuclideanSpace ℝ (Fin 3))) (hi : IsOpenEmbedding i)
    (π : C(X, Y)) (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (hc : ∀ y : Y, Nonempty (Cyclic.CoverChart π y ι))
    (hsym : ∀ x x', π x = π x' → ∃ g : X ≃ₜ X,
      (∀ z, π (g z) = π z) ∧ g x = x' ∧
        Cyclic.Relative.pushLocalFamily g (fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1) =
          fun x => (Relative.embeddedEuclideanCoordinate 1 i hi x).symm 1)
    (L : Set Y) (hL : IsCompact L) (hK : IsCompact (π ⁻¹' L))
    (hD : MapsTo D.map (OnePoint.some '' (i '' (π ⁻¹' L)))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin 3)) : OnePoint _)}ᶜ))
    (q : C(Y, OnePoint (EuclideanSpace ℝ (Fin 3))))
    (hq : MapsTo q Lᶜ ({((0 : EuclideanSpace ℝ (Fin 3)) : OnePoint _)}ᶜ))
    (heq : D.map.comp (Relative.finiteInclusion.comp i) = q.comp π) :
    (Fintype.card ι : ℤ) ∣ D.degree (Relative.orientedEuclideanCoordinate 1) := by
  apply Relative.dvd_localDegree_of_embeddedSupport_pushforward D i hi (π ⁻¹' L) hK hD
    π Lᶜ (fun _ h => h) q hq heq 1 (Relative.orientedEuclideanCoordinate 1) (Fintype.card ι : ℤ)
  exact cover_pushforward_embeddedSupportClass i hi π hπ hsurj hc hsym L hL hK

end Submission.Seed.HSPort.hs_newman
