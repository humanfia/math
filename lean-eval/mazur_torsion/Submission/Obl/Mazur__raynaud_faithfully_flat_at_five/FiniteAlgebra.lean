import Mathlib
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct
variable {k C E : Type*} [Field k] [IsAlgClosed k] [CommRing C] [CommRing E]
    [Algebra k C] [Algebra k E] [Module.Finite k E]
private noncomputable def residueAlgEquiv (I : Ideal E) [I.IsPrime] : (E ⧸ I) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (E ⧸ I))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
private lemma unramified_of_tangent_test [Algebra C E] [IsScalarTower k C E]
    [Module.Finite C E]
    (tan : ∀ (χ : E →ₐ[k] k) (δ : E →ₗ[k] k),
      (∀ a b, δ (a*b) = χ a * δ b + χ b * δ a) →
      (∀ c : C, δ (algebraMap C E c) = 0) → δ = 0) :
    Algebra.FormallyUnramified C E := by
  constructor
  by_contra hn
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨N, hN, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule E Ω[E⁄C])).resolve_left
    (by exact bot_ne_top)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
  let q := residueAlgEquiv (k := k) I
  let χ := q.toAlgHom.comp (Ideal.Quotient.mkₐ k I)
  let M := Ω[E⁄C]
  let L : M →ₗ[E] E ⧸ I := e.toLinearMap.comp N.mkQ
  let d : Derivation C E (E ⧸ I) := L.compDer (KaehlerDifferential.D C E)
  let δ : E →ₗ[k] k := q.toLinearMap.comp (d.restrictScalars k).toLinearMap
  have hδ : δ = 0 := by
    apply tan χ
    · intro a b
      change q (d (a*b)) = q _ * q _ + q _ * q _
      rw [d.leibniz]
      change q (Ideal.Quotient.mk I a * d b + Ideal.Quotient.mk I b * d a) = _
      simp
    · intro c
      change q (d _) = 0
      simp
  have hder : d = 0 := by
    ext x
    apply q.injective
    simpa [δ] using DFunLike.congr_fun hδ x
  have htop : (⊤ : Submodule E M) ≤ LinearMap.ker L := by
    rw [← KaehlerDifferential.span_range_derivation C E, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hder x
  obtain ⟨z, hz⟩ := (e.surjective.comp N.mkQ_surjective) 1
  exact one_ne_zero (hz.symm.trans (show L z = 0 from htop trivial))
private lemma point_test_on_reduction {T : Type*} [CommRing T] [Algebra k T] [Module.Finite k T]
    {x y : T} (h : ∀ t : T →ₐ[k] k, t x = t y) : x - y ∈ nilradical T := by
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro J hJ
  have : J.IsPrime := hJ
  let e := residueAlgEquiv (k := k) J
  exact Ideal.Quotient.eq.mp (e.injective (h (e.toAlgHom.comp (Ideal.Quotient.mkₐ k J))))
/-- A finite map of affine schemes over an algebraically closed field is a
closed immersion if it is injective on points and has zero relative tangent
space at every point. -/
theorem surjective_of_points_and_tangents (φ : C →ₐ[k] E)
    (pts : ∀ χ χ' : E →ₐ[k] k, χ.comp φ = χ'.comp φ → χ = χ')
    (tan : ∀ (χ : E →ₐ[k] k) (δ : E →ₗ[k] k),
      (∀ a b, δ (a*b) = χ a * δ b + χ b * δ a) → (∀ c, δ (φ c) = 0) → δ = 0) :
    Function.Surjective φ := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k C E := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have := Module.Finite.of_restrictScalars_finite k C E
  have := unramified_of_tangent_test (C := C) tan
  let T := E ⊗[C] E
  let l : E →ₐ[C] T := Algebra.TensorProduct.includeLeft
  let r : E →ₐ[C] T := Algebra.TensorProduct.includeRight
  have : Module.Finite k T := Module.Finite.trans E T
  have : IsArtinianRing T := isArtinian_of_tower k inferInstance
  have heq : r = l := by
    apply Algebra.FormallyUnramified.ext (nilradical T) (IsArtinianRing.isNilpotent_nilradical T)
    intro x
    apply Ideal.Quotient.eq.mpr
    apply point_test_on_reduction (k := k)
    intro t
    exact congrArg (fun f : E →ₐ[k] k ↦ f x)
      (pts (t.comp (r.restrictScalars k)) (t.comp (l.restrictScalars k))
        (by ext c; change t (r (algebraMap C E c)) = t (l (algebraMap C E c)); rw [r.commutes, l.commutes]))
  exact Algebra.isEpi_iff_surjective_algebraMap_of_finite.mp
    ((Algebra.isEpi_iff_forall_one_tmul_eq C E).mpr fun x ↦ DFunLike.congr_fun heq x)
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
