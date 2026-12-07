import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PolynomialComponents
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.IndexComparison
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open LevelCrossings Polynomial
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartComplex
noncomputable section
universe u
variable {k : Type u} [Field k]
/-- The difference between the two values along the conductor. -/
def defect (p : ℕ) (Q : k[X]) : (k[X] × k[X]) →ₗ[k] AdjoinRoot Q :=
  let a := (AdjoinRoot.mkₐ Q).toLinearMap
  a.comp (LinearMap.snd k _ _) - (a.comp (Polynomial.aeval (X^p : k[X])).toLinearMap).comp (LinearMap.fst k _ _)
theorem defect_apply (p : ℕ) (Q : k[X]) (z : k[X] × k[X]) :
    defect p Q z = AdjoinRoot.mk Q (z.2-z.1.comp (X^p)) := by
  simp only [defect,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.snd_apply,LinearMap.fst_apply,
    AlgHom.toLinearMap_apply,map_sub]
  rfl
theorem defect_surjective (p : ℕ) (Q : k[X]) : Function.Surjective (defect p Q) := by
  intro z
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective z
  exact ⟨(0,f),by simp [defect_apply,zero_comp]⟩
theorem defect_zero (p : ℕ) (Q : k[X]) (z : k[X] × k[X]) :
    defect p Q z = 0 ↔ z ∈ polynomialGluing p Q := by
  rw [defect_apply,AdjoinRoot.mk_eq_zero,mem_polynomialGluing]
theorem index_of_defect {V W D : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup D] [Module k D] [Module.Finite k D] (i : V →ₗ[k] W) (q : W →ₗ[k] D)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : i.range = q.ker) :
    IndexData i (-(Module.finrank k D : ℤ)) := by
  let e := (Submodule.quotEquivOfEq _ _ he).trans (q.quotKerEquivOfSurjective hq)
  have := Module.Finite.equiv e.symm
  exact e.finrank_eq ▸ indexData_of_injective hi
theorem chart_index (p : ℕ) (Q : k[X]) (hq : Q ≠ 0) :
    IndexData (polynomialGluing p Q).val.toLinearMap (-(Q.natDegree : ℤ)) := by
  have := (AdjoinRoot.powerBasis hq).finite
  have h := index_of_defect (polynomialGluing p Q).val.toLinearMap (defect p Q)
    Subtype.val_injective (defect_surjective p Q) (by
      ext z
      exact (show (∃ a : polynomialGluing p Q, a.val = z) ↔ z ∈ polynomialGluing p Q from
        ⟨fun ⟨a,h⟩ ↦ h ▸ a.prop,fun h ↦ ⟨⟨z,h⟩,rfl⟩⟩).trans (defect_zero p Q z).symm)
  rw [(AdjoinRoot.powerBasis hq).finrank,AdjoinRoot.powerBasis_dim] at h
  exact h
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
