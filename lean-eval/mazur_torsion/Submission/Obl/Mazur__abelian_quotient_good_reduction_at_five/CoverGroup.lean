import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.CoverFibers
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NeronMapping
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open Submission.Lib.PointedAlbanese Submission.Lib.GroupHomExtension
universe u
/-- A flat geometrically reduced morphism over a geometrically reduced family
of locally finite type still has geometrically reduced fibers. -/
theorem geometricallyReduced_comp_of_flat {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [Flat f] [GeometricallyReduced f] [GeometricallyReduced g] [LocallyOfFiniteType g] :
    GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ t ↦ ?_⟩
  have : AlgebraicGeometry.IsReduced (pullback g t) :=
    GeometricallyReduced.geometrically_isReduced t _ _ (.of_hasPullback g t)
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd g t)
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso g t f).inv
set_option backward.isDefEq.respectTransparency false in
/-- The generic group law extends on a flat, relatively integral cover of a
group model when its fibers are geometrically reduced. -/
theorem group_of_integral_return {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Grp (Over (Spec (.of R)))) (D : Grp (Over (Spec (.of K))))
    (A : Over (Spec (.of R))) [Flat A.hom] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    [GeometricallyReduced A.hom] (v : A ⟶ B.X) [IsIntegralHom v.left]
    (m : D ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj B)
    (e : D.X ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj A)
    (he : e.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map v = m.hom.hom) :
    ∃ _ : GrpObj A, ∃ eg : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj
      (Grp.mk A) ≅ D, eg.hom.hom.hom = e.inv := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := Over.pullback i
  have := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have : IsMonHom m.hom.hom := m.hom.isMonHom_hom
  have hei : e.inv ≫ m.hom.hom = F.map v := (Iso.inv_comp_eq e).mpr he.symm
  have : Flat (A ⊗ A).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : GeometricallyReduced (A ⊗ A).hom := by
    rw [Over.tensorObj_hom]
    apply geometricallyReduced_comp_of_flat
  let U := 𝟙_ (Over (Spec (.of R)))
  have : Smooth U.hom := inferInstanceAs (Smooth (𝟙 _))
  have := Submission.Obl.Mazur__abelian_hom_connected_finite_factor.geometricallyReduced_of_smooth U.hom
  have extend {W : Over (Spec (.of R))} [Flat W.hom] [GeometricallyReduced W.hom]
      (b : W ⟶ B.X) (g : F.obj W ⟶ D.X) (hg : g ≫ m.hom.hom = F.map b) :
      ∃ s : W ⟶ A, F.map s ≫ e.inv = g := by
    have := isIso_fromNormalization_of_reduced_fibers (K := K) W.hom
    obtain ⟨s, hs, -⟩ := extend_generic_lift_of_normal v b (g ≫ e.hom) (by
      rw [Category.assoc, he, hg])
    exact ⟨s, by rw [hs, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  obtain ⟨o, ho⟩ := extend (1 : U ⟶ B.X) 1 (by simp [one_comp])
  obtain ⟨a, ha⟩ := extend v⁻¹ e.inv⁻¹ (by rw [GrpObj.inv_comp, hei, Functor.map_inv'])
  obtain ⟨b, hb⟩ := extend ((fst A A ≫ v) * (snd A A ≫ v))
    ((F.map (fst A A) ≫ e.inv) * (F.map (snd A A) ≫ e.inv)) (by
      simp only [mul_comp, Category.assoc, hei, Functor.map_mul, Functor.map_comp])
  apply group_of_generic_operations i A e.symm o b a ho hb
  change F.map a ≫ e.inv = (F.map (𝟙 A) ≫ e.inv)⁻¹
  rw [F.map_id, Category.id_comp]
  exact ha
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
