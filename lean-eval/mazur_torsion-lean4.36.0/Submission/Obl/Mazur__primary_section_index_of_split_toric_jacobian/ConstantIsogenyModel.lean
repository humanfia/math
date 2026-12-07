import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.KernelHopfPresentation
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddConstantAlgebra
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.FiniteKernelJets
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.RamifiedCyclotomic
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing
open scoped TensorProduct CategoryTheory.Obj
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsAlgClosed L] [IsGalois K L]
  [CharZero K] {V : ValuationSubring K} [IsNoetherianRing V]
  {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] {h : A ⟶ B} [IsMonHom h] [Etale h.left]
/-- A constant geometric kernel killed by the odd residue prime gives an étale isogeny
on every finite flat proper model over the unramified valuation ring. -/
theorem FiniteFlatModel.etale_of_odd_constant (N : FiniteFlatModel h V)
    (ℓ : ℕ) (hp : ℓ.Prime) (ho : 2 < ℓ) (hm : maximalIdeal V = Ideal.span {(ℓ : V)})
    (hpow : ∀ z : (geometricMap h L).ker, z^ℓ = 1)
    (hfix : ∀ (g : Gal(L/K)) z, onKernel h g z = z) : Etale N.isogeny.hom.hom.left := by
  let := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
  have : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := N.target_comm
  have := N.finite
  have := N.flat
  have := N.surjective
  have := N.proper
  have := N.generic_etale
  obtain ⟨P⟩ := exists_hopfPresentation N.isogeny
  have : Module.Finite V P.algebra := P.presentation.finite
  have : Module.FaithfullyFlat V P.algebra := P.presentation.flat
  have : Module.Free V P.algebra := Module.free_of_flat_of_isLocalRing
  have : Algebra.Etale K (K ⊗[V] P.algebra) := P.presentation.generic_etale
  let E := (P.coordinates L).trans (N.geometricKernel (L := L)).symm
  have hp' (x : WithConv (P.algebra →ₐ[V] L)) : x^ℓ = 1 :=
    E.injective ((map_pow E x ℓ).trans ((hpow (E x)).trans E.map_one.symm))
  have hf (s : P.algebra →ₐ[V] L) (g : Gal(L/K)) (a : P.algebra) : g (s a) = s a := by
    let x := WithConv.toConv s
    let z := E x
    have ez : N.geometricKernel z = P.coordinates L x :=
      (N.geometricKernel (L := L)).apply_symm_apply _
    have eg := N.geometricKernel_conj g z
    rw [hfix, ez] at eg
    have eq : WithConv.toConv ((g.toAlgHom.restrictScalars V).comp s) = x := by
      apply (P.coordinates L).injective
      exact Subtype.ext ((P.coordinates_natural (g.toAlgHom.restrictScalars V) x).trans eg.symm)
    exact congrArg (fun w : WithConv (P.algebra →ₐ[V] L) ↦ w.ofConv a) eq
  have : Algebra.Etale V P.presentation.ring := OddConstantAlgebra.etale_of_fixed_points (B := P.algebra) ℓ hp ho hm hp' hf
  have : IsLocallyNoetherian N.target.X.left := LocallyOfFiniteType.isLocallyNoetherian N.target.X.hom
  exact InfinitesimalIndices.etale_of_unramified_kernel P.presentation
omit [IsGalois K L] [CharZero K] in
/-- Away from the residue characteristics dividing the geometric exponent, every finite
flat integral isogeny model is étale. -/
theorem FiniteFlatModel.etale_of_residue_ne_zero (N : FiniteFlatModel h V)
    (n : ℕ) (hn : (n : ResidueField V) ≠ 0) (hpow : ∀ z : (geometricMap h L).ker, z^n = 1) :
    Etale N.isogeny.hom.hom.left := by
  let := ((algebraMap K L).comp (algebraMap V K)).toAlgebra
  have : IsScalarTower V K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := N.target_comm
  have := N.finite
  have := N.flat
  have := N.surjective
  have := N.proper
  have := N.generic_etale
  have := LocallyOfFiniteType.isLocallyNoetherian N.target.X.hom
  obtain ⟨P⟩ := exists_hopfPresentation N.isogeny
  have : Module.FaithfullyFlat V P.algebra := P.presentation.flat
  have : Algebra.Etale K (K ⊗[V] P.algebra) := P.presentation.generic_etale
  let E := (P.coordinates L).trans (N.geometricKernel (L := L)).symm
  have hp (x : WithConv (P.algebra →ₐ[V] L)) : x^n = 1 :=
    E.injective ((map_pow E x n).trans ((hpow (E x)).trans E.map_one.symm))
  apply InfinitesimalIndices.etale_of_invertible_kernel_exponent n hn
  intro D _ _ z
  obtain ⟨x,rfl⟩ := (P.coordinates D).surjective z
  rw [← map_pow, OddConstantAlgebra.killed_on_algebras n hp x, map_one]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
