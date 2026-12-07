import Submission.Lib.EisensteinWeakDescent.AdicGroup
namespace Submission.Lib.EisensteinWeakDescent.ProperDescent
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open AdicCongruence AdicGroup
universe u
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
noncomputable abbrev fractionInclusion := Spec.map (CommRingCat.ofHom (algebraMap R K))
theorem restrict_bijective (G : Over (Spec (.of R))) [MonObj G] [IsProper G.hom] :
    Function.Bijective (restrict (fractionInclusion R K) G) := by
  let f := restrict (fractionInclusion R K) G
  let square (x : Over.mk (fractionInclusion R K) ⟶ G) : ValuativeCommSq G.hom :=
    { R := R, K := K, i₁ := x.left, i₂ := 𝟙 _, commSq := ⟨by simp⟩ }
  have hp : IsProper G.hom := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion G.hom := hp.1.1.1
  constructor
  · intro a b hab
    let S := square (f a)
    have : Subsingleton S.commSq.LiftStruct := hv.uniqueness S
    let la : S.commSq.LiftStruct := ⟨a.left,rfl,a.w⟩
    let lb : S.commSq.LiftStruct := ⟨b.left,congrArg (fun z => z.left) hab.symm,b.w⟩
    exact Over.OverMorphism.ext (congrArg (fun l : S.commSq.LiftStruct => l.l) (Subsingleton.elim la lb))
  · intro x
    let S := square x
    have : S.commSq.HasLift := hv.existence S
    exact ⟨Over.homMk S.commSq.lift S.commSq.fac_right, Over.OverMorphism.ext S.commSq.fac_left⟩
end Submission.Lib.EisensteinWeakDescent.ProperDescent
