import Mathlib
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct Module IsLocalRing
/-- A basis over the special-fiber algebra lifts when both algebras are finite free
over the local base. Products with a basis of the smaller algebra give a basis
over the base ring by Nakayama. -/
theorem flat_of_free_closed_fiber {R B A : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
    [Module.Free R B] [Module.Finite R A] [Module.Free R A] (φ : B →ₐ[R] A)
    (hw : let k := ResidueField R
          let f := Algebra.TensorProduct.map (AlgHom.id k k) φ
          letI := f.toRingHom.toAlgebra
          Module.Free (k ⊗[R] B) (k ⊗[R] A)) : φ.toRingHom.Flat := by
  classical
  let k := ResidueField R
  let f := Algebra.TensorProduct.map (AlgHom.id k k) φ
  let := f.toRingHom.toAlgebra
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (k ⊗[R] B) (k ⊗[R] A) :=
    .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower R B A := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let b := Free.chooseBasis R B
  let w := Free.chooseBasis (k ⊗[R] B) (k ⊗[R] A)
  let ι := Free.ChooseBasisIndex (k ⊗[R] B) (k ⊗[R] A)
  obtain ⟨v, hv⟩ : ∃ v : ι → A, (TensorProduct.mk R k A 1) ∘ v = w :=
    (TensorProduct.mk_surjective R A k residue_surjective).comp_left w
  let t := (b.baseChange k).smulTower w
  let s (ij : _ × ι) := b ij.1 • v ij.2
  have heq : (TensorProduct.mk R k A 1) ∘ s = t := by
    funext ij
    rw [Basis.smulTower_apply, Basis.baseChange_apply, ← congr_fun hv ij.2]
    change (1 : k) ⊗ₜ[R] (φ (b ij.1) * v ij.2) =
      f (1 ⊗ₜ[R] b ij.1) * (1 ⊗ₜ[R] v ij.2)
    simp [f]
  have : Module.FinitePresentation R A := Module.finitePresentation_of_finite _ _
  obtain ⟨t', ht'⟩ := Module.exists_basis_of_basis_baseChange s (heq ▸ t.linearIndependent)
    (heq ▸ t.span_eq) (Module.Flat.rTensor_preserves_injective_linearMap (M := A) _
      (maximalIdeal R).subtype_injective)
  let g := Finsupp.linearCombination B v
  let d := b.smulTower (Finsupp.basisSingleOne : Basis ι B (ι →₀ B))
  let e := d.equiv t' (Equiv.refl _)
  have hg : g.restrictScalars R = e.toLinearMap := by
    apply d.ext
    intro ij
    change g (d ij) = d.equiv t' (Equiv.refl _) (d ij)
    rw [Basis.equiv_apply, Equiv.refl_apply, ht']
    simp [d, g, s]
  have hbij : Function.Bijective g := (show Function.Bijective (g.restrictScalars R) by
    rw [hg]; exact e.bijective)
  have : Module.Free B A := .of_equiv (LinearEquiv.ofBijective g hbij)
  exact inferInstanceAs (Module.Flat B A)
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
