import Mathlib
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PointTransport
open AlgebraicGeometry CategoryTheory Limits MonObj GrpObj CartesianMonoidalCategory
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {S T U : Scheme.{u}} (i : T ⟶ S) (a : U ⟶ T) (c : U ⟶ S) (e : a ≫ i = c)
/-- Points of a base change are points over the composite structure morphism. -/
def projectedPoints (X : Over S) :
    (Over.mk a ⟶ (Over.pullback i).obj X) ≃ (Over.mk c ⟶ X) where
  toFun p := Over.homMk (p.left ≫ pullback.fst X.hom i) <| by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ i) (Over.w p)).trans e
  invFun p := Over.homMk (pullback.lift p.left a (p.w.trans e.symm)) (pullback.lift_snd ..)
  left_inv p := Over.OverMorphism.ext <| pullback.hom_ext (pullback.lift_fst ..)
    ((pullback.lift_snd ..).trans p.w.symm)
  right_inv p := Over.OverMorphism.ext (pullback.lift_fst ..)
/-- The projection equivalence preserves the group law on points. -/
def projectedGroup (X : Over S) [GrpObj X] :
    (Over.mk a ⟶ (Over.pullback i).obj X) ≃* (Over.mk c ⟶ X) where
  toEquiv := projectedPoints i a c e X
  map_mul' x y := by
    let F := Over.pullback i
    let E := projectedPoints i a c e X
    have prodEq : (lift x y).left ≫ (Functor.LaxMonoidal.μ F X X).left ≫ pullback.fst _ _ =
        (lift (E x) (E y)).left := by
      apply pullback.hom_ext
      · simp only [F, Category.assoc, Over.μ_pullback_left_fst_fst, Over.lift_left, limit.lift_π_assoc,
          limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app]
        rfl
      · simp only [F, Category.assoc, Over.μ_pullback_left_fst_snd, Over.lift_left, limit.lift_π_assoc,
          limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app]
        rfl
    apply Over.OverMorphism.ext
    change ((lift x y).left ≫ (Functor.LaxMonoidal.μ F X X).left ≫ (F.map μ[X]).left) ≫
      pullback.fst _ _ = (lift (E x) (E y)).left ≫ μ[X].left
    rw [← prodEq]
    simp only [Category.assoc, F, Over.pullback_map_left, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app]
section Tests
variable {S P Q : Scheme.{u}} {c : P ⟶ S} {b : Q ⟶ S}
/-- Precomposition by a map of test schemes, allowing a specified structure map. -/
def pre (X : Over S) [MonObj X] (j : Q ⟶ P) (w : j ≫ c = b) :
    (Over.mk c ⟶ X) →* (Over.mk b ⟶ X) :=
  ((yonedaMonObj X).map (Over.homMk j w : Over.mk b ⟶ Over.mk c).op).hom
abbrev sp {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :=
  Spec.map (CommRingCat.ofHom f)
theorem sp_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) : sp g ≫ sp f = sp (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm
end Tests
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PointTransport
