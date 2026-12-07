import Submission.Lib.ModularCuspChart
namespace Submission.Obl.Mazur__prime_level_eisenstein_cusp_map
open AlgebraicGeometry CategoryTheory Submission.Lib.ModularCuspChart
noncomputable section
/-- The generic point of the localization at five, as a scheme over the base. -/
abbrev rationalBase : Over base :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap BaseRing ℚ)))
/-- Restrict an integral section to the generic point. -/
def rationalPoint {A : Over base} (s : Section A) : rationalBase ⟶ A :=
  Over.homMk (rationalBase.hom ≫ s.left) (by simp)
theorem rationalPoint_injective (A : Over base) [IsSeparated A.hom] :
    Function.Injective (rationalPoint (A := A)) := by
  intro s t h
  let D : ValuativeCommSq A.hom :=
    { R := BaseRing, K := ℚ, i₁ := (rationalPoint s).left, i₂ := 𝟙 base,
      commSq := ⟨by simp [rationalPoint]⟩ }
  have : Subsingleton D.commSq.LiftStruct := IsSeparated.valuativeCriterion A.hom D
  let l : D.commSq.LiftStruct := ⟨s.left, rfl, s.w⟩
  let l' : D.commSq.LiftStruct := ⟨t.left, congrArg Over.Hom.left h.symm, t.w⟩
  exact Over.OverMorphism.ext (congrArg CommSq.LiftStruct.l (Subsingleton.elim l l'))
/-- Finiteness of rational points suffices for finiteness of integral sections. -/
theorem finite_sections_of_finite_rationalPoints (A : Over base) [IsSeparated A.hom]
    [Finite (rationalBase ⟶ A)] : Finite (Section A) :=
  Finite.of_injective _ (rationalPoint_injective A)
end
end Submission.Obl.Mazur__prime_level_eisenstein_cusp_map
