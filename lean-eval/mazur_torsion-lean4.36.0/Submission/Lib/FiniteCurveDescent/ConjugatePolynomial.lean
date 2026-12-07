import Submission.Lib.FiniteCurveDescent.OrbitPolynomial
namespace Submission.Lib.FiniteCurveDescent
noncomputable section
open Polynomial
open scoped TensorProduct
variable (A S L M : Type*) [CommRing A] [IsIntegrallyClosed A]
  [CommRing S] [Algebra A S] [Algebra.IsIntegral A S]
  [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
  [Field M] [Algebra L M] [FiniteDimensional L M] [Algebra S M] [FaithfulSMul S M]
  [Algebra A M] [IsScalarTower A L M] [IsScalarTower A S M]
/-- Taking the product over all embeddings in an algebraic closure gives an integral
equation over the normal base, before specialization of any of the polynomial parameters. -/
private theorem exists_universal_equation {ι : Type*} (f : MvPolynomial ι S) :
    ∃ Q : (MvPolynomial ι A)[X], Q.Monic ∧ Q.natDegree ≤ Module.finrank L M ∧
      Q.eval₂ (MvPolynomial.map (algebraMap A S)) f = 0 := by
  classical
  let Ω := AlgebraicClosure L
  let B := integralClosure A Ω
  let ι' := M →ₐ[L] Ω
  let ψ (i : ι') := (i.restrictScalars A).comp (IsScalarTower.toAlgHom A S M)
  let φ (i : ι') : S →ₐ[A] B := (ψ i).codRestrict B fun s ↦ (Algebra.IsIntegral.isIntegral s).map (ψ i)
  let v (i : ι') := MvPolynomial.map (φ i).toRingHom f
  let U : (MvPolynomial ι B)[X] := ∏ i : ι', (X - C (v i))
  let j := algebraMap A B
  have hfixed (n : ℕ) (d : ι →₀ ℕ) (g : Gal(Ω/L)) :
      g ((U.coeff n).coeff d : Ω) = ((U.coeff n).coeff d : Ω) := by
    let b := (g.restrictScalars A).mapIntegralClosure
    let α := MvPolynomial.map (σ := ι) b.toRingEquiv.toRingHom
    let e := AlgEquiv.arrowCongr (AlgEquiv.refl (R := L) (A₁ := M)) g
    have hc (i : ι') : α (v i) = v (e i) := by
      ext c
      simp only [α, v, MvPolynomial.coeff_map]
      rfl
    have he : U.map α = U := by
      simp only [U, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hc]
      exact Equiv.prod_comp e fun i ↦ X - C (v i)
    have h := congrArg (fun P : (MvPolynomial ι B)[X] ↦ ((P.coeff n).coeff d : Ω)) he
    simp only [α, Polynomial.coeff_map, MvPolynomial.coeff_map] at h
    exact h
  have hlift : U ∈ Polynomial.lifts (MvPolynomial.map j) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).2
    intro n
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨d, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    let b := (U.coeff n).coeff d
    obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (b : Ω)).mpr (hfixed n d)
    have hi : IsIntegral A z :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A L Ω) (algebraMap L Ω).injective).mp
        (hz ▸ b.property)
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff L).1 ‹IsIntegrallyClosed A› hi
    exact ⟨a, Subtype.ext (by change algebraMap A Ω a = _; rw [IsScalarTower.algebraMap_apply A L Ω, ha, hz])⟩
  obtain ⟨Q, hQ, hdeg, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (Polynomial.monic_prod_X_sub_C _ _)
  refine ⟨Q, hmon, hdeg.le.trans ?_, ?_⟩
  · simp [U, ι']
  · let i : ι' := IsAlgClosed.lift
    have hinj : Function.Injective (φ i) := by
      intro x y heq
      exact FaithfulSMul.algebraMap_injective S M (i.injective (congrArg Subtype.val heq))
    let u := MvPolynomial.map (σ := ι) (φ i).toRingHom
    apply MvPolynomial.map_injective (φ i).toRingHom hinj
    change u (Q.eval₂ _ f) = u 0
    rw [Polynomial.hom_eval₂, map_zero]
    have hu : u.comp (MvPolynomial.map (algebraMap A S)) = MvPolynomial.map j := by
      ext <;> simp [u, j]
    rw [hu, ← Polynomial.eval_map, hQ, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [v, u]
/-- In any fiber of an integral extension of normal orders, each element satisfies a
monic equation of degree at most the generic field degree. -/
theorem exists_monic_equation_of_field_degree (k : Type*) [Field k] [Algebra A k] (x : k ⊗[A] S) :
    ∃ p : k[X], p.Monic ∧ p.natDegree ≤ Module.finrank L M ∧ aeval x p = 0 := by
  obtain ⟨f, rfl⟩ := fiberEval_surjective x
  obtain ⟨Q, hQ, hd, hz⟩ := exists_universal_equation A S L M f
  let v := MvPolynomial.eval₂Hom (algebraMap A k) id
  let e := fiberEval (A := A) (S := S) (k := k)
  have he : (algebraMap k (k ⊗[A] S)).comp v = e.comp (MvPolynomial.map (algebraMap A S)) := by
    ext a
    · simp only [RingHom.comp_apply, v, e, fiberEval, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
      exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := k) (B := S) a
    · simp [e, fiberEval, v]
  refine ⟨Q.map v, hQ.map _, (hQ.natDegree_map _).le.trans hd, ?_⟩
  rw [aeval_def, Polynomial.eval₂_map, he, ← Polynomial.hom_eval₂, hz, map_zero]
end
end Submission.Lib.FiniteCurveDescent
