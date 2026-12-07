import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.BasisLocus
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FieldConditions
open AlgebraicGeometry CategoryTheory Limits TensorProduct Module
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
    {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
theorem tower_surjective (d : V →ₗ[R] W) :
    Function.Surjective (d.baseChange L) ↔ Function.Surjective (d.baseChange K) := by
  let g := d.baseChange K
  have h : Function.Surjective (g.baseChange L) ↔ Function.Surjective g :=
    FaithfullyFlat.lTensor_surjective_iff_surjective K L g
  rw [← h, LinearMap.baseChange_baseChange]
  let u := AlgebraTensorModule.cancelBaseChange R K L L V
  let v := AlgebraTensorModule.cancelBaseChange R K L L W
  change _ ↔ Function.Surjective (v.symm ∘ (d.baseChange L) ∘ u)
  simp
theorem tower_bijective (d : V →ₗ[R] W) :
    Function.Bijective (d.baseChange L) ↔ Function.Bijective (d.baseChange K) := by
  let g := d.baseChange K
  have h : Function.Bijective (g.baseChange L) ↔ Function.Bijective g :=
    FaithfullyFlat.lTensor_bijective_iff_bijective K L g
  rw [← h, LinearMap.baseChange_baseChange]
  let u := AlgebraTensorModule.cancelBaseChange R K L L V
  let v := AlgebraTensorModule.cancelBaseChange R K L L W
  change _ ↔ Function.Bijective (v.symm ∘ (d.baseChange L) ∘ u)
  rw [v.symm.bijective.of_comp_iff',u.bijective.of_comp_iff]
theorem tower_kernel_rank (d : V →ₗ[R] W) (hd : Function.Surjective (d.baseChange K)) :
    finrank L (d.baseChange L).ker = finrank K (d.baseChange K).ker := by
  let g := d.baseChange K
  obtain ⟨s,hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)
  have eq (x) : g.baseChange L (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] g x := rfl
  have bc := (ChartComplex.split_baseChange g (g.baseChange L) (TensorProduct.mk K L _ 1)
    (TensorProduct.mk K L _ 1) eq (TensorProduct.isBaseChange ..) (TensorProduct.isBaseChange ..) s hs).2
  have : Module.Free K g.ker := Module.Free.of_divisionRing (K := K) (V := g.ker)
  have hh : finrank L (g.baseChange L).ker = finrank K g.ker :=
    bc.equiv.finrank_eq.symm.trans (finrank_baseChange ..)
  rw [show g.baseChange L = _ from d.baseChange_baseChange (A := K) (B := L),
    LinearEquiv.ker_comp,LinearMap.ker_comp] at hh
  exact ((AlgebraTensorModule.cancelBaseChange R K L L V).ofSubmodule' (d.baseChange L).ker).finrank_eq.symm.trans hh
/-- Factor a field-valued point through the residue field of its image. -/
def kernelPoint (R K : Type*) [CommRing R] [Field K] [Algebra R K] : PrimeSpectrum R :=
  ⟨RingHom.ker (algebraMap R K),RingHom.ker_isPrime _⟩
local instance (R K : Type*) [CommRing R] [Field K] [Algebra R K] : (kernelPoint R K).asIdeal.IsPrime :=
  (kernelPoint R K).isPrime
def residueLift (R K : Type*) [CommRing R] [Field K] [Algebra R K] :
    (kernelPoint R K).asIdeal.ResidueField →ₐ[R] K :=
  Ideal.ResidueField.liftₐ (kernelPoint R K).asIdeal (Algebra.ofId R K) le_rfl (fun _ h => isUnit_iff_ne_zero.mpr h)
theorem bijective_at_point (d : V →ₗ[R] W) :
    Function.Bijective (d.baseChange K) ↔ Function.Bijective (d.baseChange (kernelPoint R K).asIdeal.ResidueField) := by
  let := (residueLift R K).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' ((residueLift R K).comp_algebraMap.symm)
  exact tower_bijective d
open FrameSections
universe u
variable {T k : Type u} [CommRing T] [Field k] [Algebra T k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (.of T)} {q : Y ⟶ Spec (.of k)} {f : Y ⟶ X}
    (H : IsPullback f q p (baseMap T k)) (C : PencilCover p) (e : Frames X)
/-- The open condition calculated on Spec T can be checked on any
field-valued fiber, including an algebraic closure. -/
theorem good_at_point (m : ℕ) :
    Good (C.baseChange H) (pullFrames f e) m ↔ NonspecialAt C e m (kernelPoint T k) := by
  let K := (kernelPoint T k).asIdeal.ResidueField
  let := (residueLift T k).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' ((residueLift T k).comp_algebraMap.symm)
  rw [good_iff_baseChange]
  change (_ ∧ _) ↔ Function.Surjective ((differential C e).baseChange K) ∧ _
  rw [tower_surjective (K := K) (L := k)]
  exact and_congr_right (fun h => by rw [tower_kernel_rank (L := k) _ h])
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FieldConditions
