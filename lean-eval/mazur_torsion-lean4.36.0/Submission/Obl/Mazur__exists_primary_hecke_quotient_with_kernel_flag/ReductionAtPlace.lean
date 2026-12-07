import Submission.Lib.EisensteinWeakDescent.FieldKernel
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.TorsionSpecialization
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.LocalUniformizer
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ReductionAtPlace
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Limits
open IsLocalRing NumberField IsDedekindDomain Submission.Lib.EisensteinWeakDescent
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {S : Scheme.{u}}
/-- Restriction of a point along a morphism between its test schemes. -/
def restrict {T V : Scheme.{u}} (j : V ⟶ T) (t : T ⟶ S) (G : Over S) [GrpObj G] :
    (Over.mk t ⟶ G) →* (Over.mk (j ≫ t) ⟶ G) :=
  ((yonedaGrpObj G).map (Over.homMk (U := Over.mk (j ≫ t)) (V := Over.mk t) j rfl).op).hom
abbrev red (R : Type u) [CommRing R] [IsLocalRing R] := Spec.map (CommRingCat.ofHom (residue R))
abbrev gen (R K : Type u) [CommRing R] [Field K] [Algebra R K] := Spec.map (CommRingCat.ofHom (algebraMap R K))
section valuation
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
variable (t : Spec (.of R) ⟶ S) (G : Over S) [GrpObj G] [IsProper G.hom]
/-- Valuative properness gives unique integral lifts over the original
base, respecting the group law. -/
def lift : (Over.mk (gen R K ≫ t) ⟶ G) ≃* (Over.mk t ⟶ G) := by
  let f := restrict (gen R K) t G
  refine (MulEquiv.ofBijective f ⟨?_,?_⟩).symm
  · intro x y hxy
    let sq : ValuativeCommSq G.hom :=
      { R := R, K := K, i₁ := (f x).left, i₂ := t, commSq := ⟨(f x).w⟩ }
    have hp := (show IsProper G.hom from inferInstance)
    rw [IsProper.eq_valuativeCriterion] at hp
    have : Subsingleton sq.commSq.LiftStruct := hp.1.1.1.uniqueness sq
    let a : sq.commSq.LiftStruct := ⟨x.left,rfl,x.w⟩
    let b : sq.commSq.LiftStruct := ⟨y.left,congrArg Over.Hom.left hxy.symm,y.w⟩
    exact Over.OverMorphism.ext (congrArg (fun v : sq.commSq.LiftStruct ↦ v.l) (Subsingleton.elim a b))
  · intro x
    let sq : ValuativeCommSq G.hom := { R := R, K := K, i₁ := x.left, i₂ := t, commSq := ⟨x.w⟩ }
    have hp := (show IsProper G.hom from inferInstance)
    rw [IsProper.eq_valuativeCriterion] at hp
    have : sq.commSq.HasLift := hp.1.1.1.existence sq
    exact ⟨Over.homMk sq.commSq.lift sq.commSq.fac_right, Over.OverMorphism.ext sq.commSq.fac_left⟩
@[simp] theorem lift_generic (x : Over.mk (gen R K ≫ t) ⟶ G) :
    gen R K ≫ (lift R K t G x).left = x.left :=
  congrArg Over.Hom.left ((lift R K t G).symm_apply_apply x)
end valuation
/-- A residue test on integral points, valid also when the structural ring
of the group scheme is smaller than the local integer ring. -/
theorem integral_injective {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n r : ℕ} (hmax : maximalIdeal R = Ideal.span {(r:R)}) (hc : n.Coprime r)
    (t : Spec (.of R) ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G]
    (x y : Over.mk t ⟶ G) (hx : x^n = 1) (hy : y^n = 1)
    (hred : red R ≫ x.left = red R ≫ y.left) : x = y := by
  let e := FieldKernel.fiberEquiv t G
  have hf (z : Over.mk t ⟶ G) : (e z).left ≫ pullback.fst G.hom t = z.left :=
    congrArg Over.Hom.left (e.symm_apply_apply z)
  apply e.injective
  apply TorsionSpecialization.eq_of_torsion_reduction (R := .of R) hmax hc ((Over.pullback t).obj G)
  · rw [← map_pow,hx,map_one]
  · rw [← map_pow,hy,map_one]
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (red R ≫ (e x).left) ≫ _ = (red R ≫ (e y).left) ≫ _
      rw [Category.assoc,Category.assoc,hf,hf,hred]
    · change (red R ≫ (e x).left) ≫ _ = (red R ≫ (e y).left) ≫ _
      rw [Category.assoc,Category.assoc]
      exact congrArg (red R ≫ ·) ((e x).w.trans (e y).w.symm)
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ReductionAtPlace
