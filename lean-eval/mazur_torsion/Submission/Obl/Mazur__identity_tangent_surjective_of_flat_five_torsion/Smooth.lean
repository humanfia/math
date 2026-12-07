import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Division
import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.FlatDescent
import Submission.Obl.Mazur__abelian_five_torsion_finite_flat
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open AlgebraicGeometry CategoryTheory Limits CartesianMonoidalCategory
open Submission.Lib.PointedAlbanese Submission.Lib.ModularCuspChart Submission.Lib
open Submission.Obl.Mazur__abelian_five_torsion_finite_flat
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false in
/-- Translation trivializes the base change of [5] along itself. Descent
from this base change gives finiteness and flatness of multiplication. -/
theorem finite_flat_five (A : AbelianScheme base) :
    IsFinite (mult A 5).hom.hom.left ∧ Flat (mult A 5).hom.hom.left ∧
      Surjective (mult A 5).hom.hom.left := by
  let := A.commutative
  let G := A.group.X
  let f := multiplication A 5
  have he : (mult A 5).hom.hom = f := by simp [f, mult, multiplication]
  rw [he]
  have := A.proper
  have := A.smooth
  have := A.connected
  have hs := surjective_five A
  have hpf : IsProper (f.left ≫ G.hom) := f.w.symm ▸ A.proper
  have := IsProper.of_comp f.left G.hom
  have := AbelianHomExtension.integral_smooth_connected_group BaseRing G
  obtain ⟨h₀, h₁⟩ := Submission.Mazur.abelian_five_torsion_finite_flat A
  let K := (AbelianSchemeTorsion.subgroup 5 A).X
  have H := (translated_fiber A 5 (𝟙 G)).map (Over.forget base)
  simp only [Category.id_comp] at H
  change IsPullback _ (pullback.snd K.hom G.hom) f.left f.left at H
  have hfin : IsFinite (pullback.snd f.left f.left) := by
    rw [← H.isoPullback_inv_snd]
    have : IsFinite ((Over.forget base).map (snd K G)) := inferInstanceAs (IsFinite (pullback.snd K.hom G.hom))
    infer_instance
  have hfl : Flat (pullback.snd f.left f.left) := by
    rw [← H.isoPullback_inv_snd]
    have : Flat ((Over.forget base).map (snd K G)) := inferInstanceAs (Flat (pullback.snd K.hom G.hom))
    infer_instance
  have hfinite := finite_of_surjective_base_change f.left f.left
  exact ⟨hfinite, flat_of_flat_self_pullback f.left, hs⟩
private theorem reduced_of_cover {W X Y : Scheme.{u}} (j : W ⟶ X) (d : X ⟶ Y)
    [IsReduced X] [Surjective (j ≫ d)] [Flat (j ≫ d)] : IsReduced Y := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  obtain ⟨w, rfl⟩ := (j ≫ d).surjective y
  let u := ((j ≫ d).stalkMap w).hom
  let := u.toAlgebra
  have hff : u.FaithfullyFlat := @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
    (Flat.stalkMap (j ≫ d) w) ((j ≫ d).toLRSHom.prop w)
  have h : Function.Injective (d.stalkMap (j w)).hom :=
    Function.Injective.of_comp (f := (j.stalkMap w).hom) (by
      have H := hff.injective
      dsimp only [u] at H
      rw [Scheme.Hom.stalkMap_comp] at H
      exact H)
  exact isReduced_of_injective _ h
set_option backward.isDefEq.respectTransparency false in
/-- A group scheme flat and locally of finite presentation over its base
is smooth if a faithfully flat cover factors through a smooth scheme. -/
theorem smooth_group_of_cover {S : Scheme.{u}} (G : Grp (Over S)) {W X : Over S}
    (j : W ⟶ X) (d : X ⟶ G.X) [Flat (j ≫ d).left] [Surjective (j ≫ d).left]
    [Smooth X.hom] [LocallyOfFinitePresentation G.X.hom] [Flat G.X.hom] : Smooth G.X.hom := by
  have hred : GeometricallyReduced G.X.hom := by
    constructor
    rw [geometrically_iff_of_isClosedUnderIsomorphisms]
    intro k _ i
    let F := Over.pullback i
    have := GroupHomExtension.base_change_square i (j ≫ d)
    have hf : Flat (F.map (j ≫ d)).left := MorphismProperty.of_isPullback this.flip inferInstance
    have hs : Surjective (F.map (j ≫ d)).left := MorphismProperty.of_isPullback this.flip inferInstance
    rw [Functor.map_comp] at hf hs
    have : Smooth (F.obj X).hom := inferInstanceAs (Smooth (pullback.snd X.hom i))
    have := AbelianHomExtension.reduced_smooth_over_domain k (F.obj X).hom
    exact reduced_of_cover (F.map j).left (F.map d).left
  apply Smooth.of_smooth_fiberToSpecResidueField
  intro y
  let i := S.fromSpecResidueField y
  let F := Over.pullback i
  let : GrpObj (F.obj G.X) := F.grpObjObj
  have : LocallyOfFiniteType (F.obj G.X).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom i))
  have : GeometricallyReduced (F.obj G.X).hom := inferInstanceAs (GeometricallyReduced (pullback.snd G.X.hom i))
  let : GrpObj (Over.mk (F.obj G.X).hom) := inferInstanceAs (GrpObj (F.obj G.X))
  exact smooth_of_grpObj (f := (F.obj G.X).hom)
set_option backward.isDefEq.respectTransparency false in
theorem smooth_division {J A : AbelianScheme base} (f : J.group.X ⟶ A.group.X) (hf : IsMonHom f)
    (hu : Flat (AbelianSchemeTorsion.map 5 f hf).hom.hom.left)
    (hv : Surjective (AbelianSchemeTorsion.map 5 f hf).hom.hom.left) :
    Smooth (divisionGroup f hf 5).X.hom := by
  obtain ⟨_, hfJ, hsJ⟩ := finite_flat_five J
  obtain ⟨hfinA, hfA, _⟩ := finite_flat_five A
  obtain ⟨W, j, hjf, hjs⟩ := division_cover f hf 5 hfJ hsJ hu hv
  have := J.smooth
  have H := (division_isPullback f hf 5).map (Over.forget base)
  have : IsFinite (divisionFst f hf 5).left := MorphismProperty.of_isPullback H.flip hfinA
  have : Flat (divisionFst f hf 5).left := MorphismProperty.of_isPullback H.flip hfA
  have := PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have : Flat (divisionGroup f hf 5).X.hom := by rw [← (divisionFst f hf 5).w]; infer_instance
  have : LocallyOfFiniteType (divisionGroup f hf 5).X.hom := by
    rw [← (divisionFst f hf 5).w]; infer_instance
  exact smooth_group_of_cover _ j (divisionMap f hf 5)
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
