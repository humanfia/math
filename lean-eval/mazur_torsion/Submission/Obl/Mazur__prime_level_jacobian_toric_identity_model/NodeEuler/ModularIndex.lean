import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.FunctionComplex
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.MarkedCharts
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.PencilIndex
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open AlgebraicGeometry CategoryTheory Limits Polynomial
open LevelCrossings NodalCurve
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections ChartComplex
open scoped nonZeroDivisors TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
/-- The formula holds for every marked presentation of the finite chart,
so the same conductor can be used in geometric constructions on its branches. -/
theorem special_euler_of_presentation (Q : (ZMod p)[X]) (hn : 0 < Q.natDegree)
    (hd : Q ∣ X-X^(p*p))
    (e : k ⊗[ℤ] chartOrder p 0 ≃ₐ[k] polynomialGluing p (Q.map (algebraMap (ZMod p) k)))
    (he : (e (tensorFiniteParameter p k)).val = (X,X^p)) :
    (differential (modular_pencil p k) 1).index = 2-(Q.natDegree : ℤ) := by
  let C := fiber p k
  let P := modular_pencil p k
  let U := P.l.U
  let V := P.r.U
  let Z := U ⊓ V
  let := openScalars C.hom U
  let := openScalars C.hom V
  let := openScalars C.hom Z
  obtain ⟨b,hb⟩ := pencil_left_coordinates p k
  let l := b.trans e
  have hl : l P.l.a = mark p _ := Subtype.ext ((congrArg (fun x ↦ (e x).val) hb).trans he)
  obtain ⟨T,hT,r,hr⟩ := pencil_right_presentation p k
  let S := Q.map (algebraMap (ZMod p) k)
  have hsD : S.natDegree = Q.natDegree := Polynomial.natDegree_map _
  have hS : S ≠ 0 := fun h ↦ by rw [← hsD,h,Polynomial.natDegree_zero] at hn; omega
  have hdS : S ∣ X-X^(p*p) := by
    simpa only [S,Polynomial.map_sub,Polynomial.map_pow,map_X] using Polynomial.map_dvd (algebraMap (ZMod p) k) hd
  let N := p*p-1
  have hN : N ≠ 0 := by
    have h := hp.out.two_le
    have : 1 < p*p := by nlinarith
    dsimp [N]; omega
  have hT₀ : T ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff,sub_eq_zero] at hT
    have H := congrArg (Polynomial.eval (0 : k)) hT
    simp [hN,N] at H
  have heq : (AdjoinRoot.root T)^N = 1 := by
    have h := (AdjoinRoot.mk_eq_zero (f := T)).mpr hT
    simpa only [map_sub,map_pow,map_one,AdjoinRoot.mk_X,sub_eq_zero] using h
  have hu := (isUnit_pow_iff hN).mp (heq ▸ isUnit_one)
  let f := restrictOver C.hom (inf_le_left : Z ≤ U)
  let g := restrictOver C.hom (inf_le_right : Z ≤ V)
  have hf : Function.Injective f := by
    let := (C.left.presheaf.map (homOfLE (inf_le_left : Z ≤ U)).op).hom.toAlgebra
    have := P.l.affine.isLocalization_of_eq_basicOpen P.l.a (homOfLE inf_le_left) P.left_basic
    exact IsLocalization.injective Γ(C.left,Z) (Submonoid.powers_le.mpr (marked_regular l P.l.a hl))
  let := (C.left.presheaf.map (homOfLE (inf_le_right : Z ≤ V)).op).hom.toAlgebra
  have : IsScalarTower k Γ(C.left,V) Γ(C.left,Z) := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have := P.r.affine.isLocalization_of_eq_basicOpen P.r.a (homOfLE inf_le_right) P.right_basic
  rw [← hsD]
  exact orders_index p S T hS hdS hT₀ hu.unit hu.unit_spec l r P.l.a P.r.a hl (Subtype.ext hr)
    f hf P.reciprocal _ (function_index P)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
