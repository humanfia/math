import Submission.Seed.HSPort.hs_newman.Cyclic.GermDescent
import Submission.Seed.HSPort.hs_newman.EmbeddedSupportClass
import Submission.Seed.HSPort.hs_newman.QuotientLocalCharts
import Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.QuotientManifold

/-!
Dimension-parametric version of the arguments in the seed module
`Submission.Seed.HSPort.hs_newman.CoverDegree`. The compact fundamental-class
results are supplied by the generalized `Cyclic` submodules.
-/

open Submission.Seed.HSPort.hs_newman

set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Topology

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [T2Space X] [T2Space Y] [RegularSpace X] [LocallyCompactSpace X]
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- A compact oriented source class pushes forward to a multiple of the
covering's number of sheets. -/
theorem cover_pushforward_embeddedSupportClass (k : ℕ)
    (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (π : C(X, Y)) (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (hc : ∀ y : Y, Nonempty (Cyclic.CoverChart π y ι))
    (hsym : ∀ x x', π x = π x' → ∃ g : X ≃ₜ X,
      (∀ z, π (g z) = π z) ∧ g x = x' ∧
        Cyclic.Relative.pushLocalFamily g (fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1) =
          fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1)
    (L : Set Y) (hL : IsCompact L) (hK : IsCompact (π ⁻¹' L)) :
    ∃ ν : Relative.homology Lᶜ (k + 2),
      Cyclic.Relative.supportMap π (π ⁻¹' L) L Subset.rfl (k + 2)
        (Relative.embeddedSupportClass i hi (π ⁻¹' L) hK (k + 2)
          ((Relative.orientedEuclideanCoordinate k).symm 1)) = (Fintype.card ι : ℤ) • ν := by
  let e := Relative.embeddedEuclideanCoordinate k i hi
  have he : Cyclic.Relative.LocallyRepresented (fun x => (e x).symm 1) := by
    intro x
    obtain ⟨K, _, hKn, a, ha⟩ := Relative.embeddedEuclideanCoordinate_compactlyRepresented k i hi x
    exact ⟨K, hKn, a, ha⟩
  obtain ⟨eY, heY, htransport⟩ := Cyclic.Relative.exists_descended_orientation π hc e he hsym
  have hY : Cyclic.Relative.LocallyEuclidean k Y :=
    local_euclidean_charts_of_openEmbedding i hi π hπ.isLocalHomeomorph hsurj
  let : LocallyCompactSpace Y := hY.locallyCompactSpace
  obtain ⟨ν, hν⟩ := Cyclic.Relative.exists_class_localizePoint (k := k) hY
    (Cyclic.Relative.isLocalOrientation_of_locallyRepresented (k := k) heY) hL
  let c : ∀ y ∈ L, Cyclic.CoverChart π y ι := fun y _ => Classical.choice (hc y)
  let μ := Relative.embeddedSupportClass i hi (π ⁻¹' L) hK (k + 2)
    ((Relative.orientedEuclideanCoordinate k).symm 1)
  have hlocal : ∀ y (hy : y ∈ L) j,
      (c y hy).pointEquiv j (k + 2)
        (Cyclic.Relative.localizePoint ((c y hy).point j)
          (show (c y hy).point j ∈ π ⁻¹' L from
            (congrArg (fun z => z ∈ L) ((c y hy).point_maps j)).mpr hy) (k + 2) μ) =
        Cyclic.Relative.localizePoint y hy (k + 2) ν := by
    intro y hy j
    have hx : (c y hy).point j ∈ π ⁻¹' L := by
      change π ((c y hy).point j) ∈ L
      rw [(c y hy).point_maps]
      exact hy
    have hgen : Cyclic.Relative.localizePoint ((c y hy).point j) hx (k + 2) μ =
        (e ((c y hy).point j)).symm 1 :=
      Relative.embeddedSupportClass_generator k i hi (π ⁻¹' L) hK _ hx
    rw [hgen]
    exact (htransport y (c y hy) j).trans (hν y hy).symm
  have hpush := Cyclic.Relative.coverPushforward_eq_card_smul π L (k + 2) c μ ν hlocal
    (Cyclic.Relative.localizePoint_detect (k := k) hY hL)
  refine ⟨ν, ?_⟩
  have hcast : (Fintype.card ι : ℤ) • ν = (Fintype.card ι) • ν := by simp only [natCast_zsmul]
  exact hpush.trans hcast.symm

/-- The number of covering sheets divides the local degree whenever the
compactified degree map factors through that oriented covering. -/
theorem covering_dvd_localDegree (k : ℕ)
    {W : Set (EuclideanSpace ℝ (Fin (k + 2)))} {f : C(closure W, EuclideanSpace ℝ (Fin (k + 2)))}
    {y : EuclideanSpace ℝ (Fin (k + 2))} (D : CompactifiedLocalMap W f y)
    (i : C(X, EuclideanSpace ℝ (Fin (k + 2)))) (hi : IsOpenEmbedding i)
    (π : C(X, Y)) (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (hc : ∀ y : Y, Nonempty (Cyclic.CoverChart π y ι))
    (hsym : ∀ x x', π x = π x' → ∃ g : X ≃ₜ X,
      (∀ z, π (g z) = π z) ∧ g x = x' ∧
        Cyclic.Relative.pushLocalFamily g (fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1) =
          fun x => (Relative.embeddedEuclideanCoordinate k i hi x).symm 1)
    (L : Set Y) (hL : IsCompact L) (hK : IsCompact (π ⁻¹' L))
    (hD : MapsTo D.map (OnePoint.some '' (i '' (π ⁻¹' L)))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ))
    (q : C(Y, OnePoint (EuclideanSpace ℝ (Fin (k + 2)))))
    (hq : MapsTo q Lᶜ ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ))
    (heq : D.map.comp (Relative.finiteInclusion.comp i) = q.comp π) :
    (Fintype.card ι : ℤ) ∣ D.degree (Relative.orientedEuclideanCoordinate k) := by
  apply Relative.dvd_localDegree_of_embeddedSupport_pushforward D i hi (π ⁻¹' L) hK hD
    π Lᶜ (fun _ h => h) q hq heq k (Relative.orientedEuclideanCoordinate k) (Fintype.card ι : ℤ)
  exact cover_pushforward_embeddedSupportClass k i hi π hπ hsurj hc hsym L hL hK

end Submission.Obl.hs304_newman_cyclic_rigidity
