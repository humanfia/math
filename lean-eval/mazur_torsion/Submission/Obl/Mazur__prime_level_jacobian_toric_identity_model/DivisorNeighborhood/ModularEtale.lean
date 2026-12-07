import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.MarkedBranch
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler.MarkedCharts
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry Polynomial
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open NodeEuler LevelCrossings NodalCurve
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime]
abbrev finiteOrder (R : Type) [CommRing R] := R ⊗[ℤ] chartOrder p 0
abbrev jParameter (R : Type) [CommRing R] : finiteOrder p R := (1 : R) ⊗ₜ[ℤ] rawFiniteParameter p
theorem finite_flat_parameter (R : Type) [CommRing R] :
    (aeval (R := R) (jParameter p R)).toRingHom.Finite ∧ (aeval (R := R) (jParameter p R)).toRingHom.Flat := by
  let C := fiber p R
  let P := modular_pencil p R
  let U := P.l.U
  let := openScalars C.hom U
  obtain ⟨e,he⟩ := pencil_left_coordinates p R
  have eq : (aeval (R := R) (jParameter p R)).toRingHom = e.toRingHom.comp (aeval (R := R) P.l.a).toRingHom := by
    apply RingHom.ext
    intro f
    change aeval (R := R) (jParameter p R) f = e (aeval P.l.a f)
    rw [← show e P.l.a = jParameter p R from he,aeval_algHom_apply]
  let := parameterAlgebra C.hom P.l.a
  have : Module.Finite R[X] Γ(C.left,U) := P.l.finite
  have : Module.Projective R[X] Γ(C.left,U) := P.l.projective
  rw [eq]
  exact ⟨(RingHom.Finite.of_surjective _ e.surjective).comp (RingHom.finite_algebraMap.mpr inferInstance),
    (RingHom.flat_algebraMap_iff.mpr inferInstance).comp (RingHom.Flat.of_bijective e.bijective)⟩
variable {R k : Type} [CommRing R] [Field k]
abbrev orderReduction (c : R →+* k) : finiteOrder p R →ₐ[ℤ] finiteOrder p k :=
  Algebra.TensorProduct.map c.toIntAlgHom (AlgHom.id ℤ (chartOrder p 0))
theorem modular_branch_etale [IsNoetherianRing R] (c : R →+* k) (hc : Function.Surjective c)
    (π : R) (hπ : RingHom.ker c = Ideal.span {π}) {Q : k[X]}
    (e : finiteOrder p k ≃ₐ[k] polynomialGluing p Q) (he : (e (jParameter p k)).val.1 = X)
    (t : k) (u : finiteOrder p k) (hu : branchValue p e t u = 1) (hu₂ : (e u).val.2 = 0) :
    letI := (aeval (R := R) (jParameter p R)).toRingHom.toAlgebra
    ∃ s : finiteOrder p R, branchValue p e t (orderReduction p c s) ≠ 0 ∧
      Algebra.Etale R[X] (Localization.Away s) := by
  let red := orderReduction p c
  have hs : Function.Surjective red := Algebra.TensorProduct.map_surjective _ _ hc Function.surjective_id
  have hk : RingHom.ker red.toRingHom = Ideal.span {algebraMap R (finiteOrder p R) π} := by
    change RingHom.ker (Algebra.TensorProduct.map c.toIntAlgHom (AlgHom.id ℤ (chartOrder p 0))) = _
    rw [Algebra.TensorProduct.rTensor_ker _ hc,show RingHom.ker c.toIntAlgHom = _ from hπ,Ideal.map_span,Set.image_singleton]
    rfl
  have hπ₀ : c π = 0 := show π ∈ RingHom.ker c from hπ ▸ Ideal.subset_span rfl
  have hmark : red (jParameter p R) = jParameter p k := by
    change c 1 ⊗ₜ[ℤ] rawFiniteParameter p = _
    rw [map_one]
  obtain ⟨hf,hflat⟩ := finite_flat_parameter p R
  exact etale_at_marked_branch c red.toRingHom p e (jParameter p R) hc hs (fun _ ↦ rfl) π hπ₀
    (fun z hz ↦ Ideal.mem_span_singleton.mp (hk ▸ (show z ∈ RingHom.ker red.toRingHom from hz)))
    ((congrArg (fun b ↦ (e b).val.1) hmark).trans he) hf hflat t u hu hu₂
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
