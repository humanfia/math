import Mathlib
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiniteSectionAlgebra
open Polynomial Module
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {R B E : Type*} [CommRing R] [CommRing B] [AddCommGroup E]
theorem split_monic [Module R E] [Module R[X] E] [IsScalarTower R R[X] E]
    [Projective R[X] E] (F : R[X]) (hF : F.Monic) :
    ∃ d : E →ₗ[R] E, ∀ v, d (F • v) = v := by
  obtain ⟨i,hi⟩ := (Module.projective_def (R := R[X]) (P := E)).mp inferInstance
  let p := Finsupp.linearCombination R[X] (id : E → E)
  let d := Finsupp.mapRange.linearMap (α := E) (divByMonicHom F)
  refine ⟨(p.restrictScalars R).comp (d.comp (i.restrictScalars R)),fun v => ?_⟩
  change p (d (i (F • v))) = v
  rw [map_smul]
  have h : d (F • i v) = i v := by
    apply Finsupp.ext
    intro j
    exact mul_divByMonic_cancel_left _ hF
  rw [h]
  exact hi v
variable [Algebra R B] [Module B E]
theorem monic_mem (a : B) (I : Ideal B) [Module.Finite R (B ⧸ I)] :
    ∃ F : R[X], F.Monic ∧ aeval a F ∈ I := by
  let q := Ideal.Quotient.mkₐ R I
  obtain ⟨F,hF,he⟩ := Algebra.IsIntegral.isIntegral (R := R) (q a)
  exact ⟨F,hF,Ideal.Quotient.eq_zero_iff_mem.mp ((aeval_algHom_apply q a F).symm.trans he)⟩
variable [Module R E] [IsScalarTower R B E]
/-- A split image ideal has projective quotient over the coefficient ring. -/
theorem projective_quotient [Projective R B] (f : E →ₗ[B] B) (s : B →ₗ[R] E)
    (hs : ∀ x, s (f x) = x) : Projective R (B ⧸ f.range) := by
  let q := (Ideal.Quotient.mkₐ R f.range).toLinearMap
  let g := LinearMap.id (R := R) (M := B) - (f.restrictScalars R).comp s
  let t : B ⧸ f.range →ₗ[R] B := (f.range.restrictScalars R).liftQ g (by
    rintro _ ⟨x,rfl⟩
    change f x - f (s (f x)) = 0
    rw [hs,sub_self])
  apply Projective.of_split t q
  apply LinearMap.ext
  intro z
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I := f.range) z
  change Ideal.Quotient.mk f.range (b - f (s b)) = Ideal.Quotient.mk _ b
  rw [map_sub,(Ideal.Quotient.eq_zero_iff_mem).mpr (f.mem_range_self _),sub_zero]
/-- The evaluation of a section of a line splits over the base whenever
its finite zero algebra lies on a projective pencil chart. -/
theorem split_evaluation (a : B) (f : E →ₗ[B] B)
    (comm : ∀ u v, f u • v = f v • u) [Module.Finite R (B ⧸ f.range)]
    (hp : letI := (aeval (R := R) a).toRingHom.toAlgebra
          letI := Module.compHom E (algebraMap R[X] B)
          Projective R[X] E) :
    ∃ s : B →ₗ[R] E, ∀ v, s (f v) = v := by
  let := (aeval (R := R) a).toRingHom.toAlgebra
  let := Module.compHom E (algebraMap R[X] B)
  have : IsScalarTower R R[X] E := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change aeval a (C r) • v = r • v
    rw [aeval_C,algebraMap_smul]
  obtain ⟨F,hF,t,ht⟩ := monic_mem (R := R) a f.range
  obtain ⟨d,hd⟩ := split_monic (E := E) F hF
  let m := (LinearMap.toSpanSingleton B E t).restrictScalars R
  refine ⟨d.comp m,fun v => ?_⟩
  change d (f v • t) = v
  rw [comm,ht]
  exact hd v
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FiniteSectionAlgebra
