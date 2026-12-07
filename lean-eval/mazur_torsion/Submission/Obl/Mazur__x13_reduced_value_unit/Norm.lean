import Submission.Obl.Mazur__x13_reduced_value_unit.Field
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open Polynomial Submission.Lib.LevelThirteenDescent
open scoped NumberField
noncomputable section
set_option linter.concreteInstances false
private theorem map_resultant_monic (E : Type*) [Field E] [Algebra ℚ E] [IsAlgClosed E]
    (f g : ℚ[X]) (hf : f.Monic) :
    algebraMap ℚ E (f.resultant g) =
      ((f.aroots E).map (fun x => aeval x g)).prod := by
  rw [← resultant_map_map, ← natDegree_map (algebraMap ℚ E) (p := f),
    resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hf.map _).leadingCoeff, one_pow, one_mul]
  simp [aroots_def]
variable [Fact (Irreducible fieldPolynomial)]
theorem norm_aeval_theta (u : ℚ[X]) :
    Algebra.norm ℚ (aeval theta u) = curvePolynomial.resultant u := by
  classical
  let E := AlgebraicClosure ℚ
  apply (algebraMap ℚ E).injective
  rw [Algebra.norm_eq_prod_embeddings ℚ E, map_resultant_monic E _ _ curve_monic,
    ← minpoly_theta, ← thetaBasis_gen]
  let M := (minpoly ℚ thetaBasis.gen).aroots E
  let e : (RootField →ₐ[ℚ] E) ≃ {x // x ∈ M} := thetaBasis.liftEquiv'
  calc
    _ = ∏ x : {x // x ∈ M}, aeval (x : E) u := by
      apply Fintype.prod_equiv e
      intro σ
      exact (aeval_algHom_apply σ _ _).symm
    _ = _ := by
      rw [Finset.prod_mem_multiset M _ (fun x => aeval x u) (fun _ => rfl),
        Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
      exact nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ thetaBasis.gen))
/-- The norm of the reduced abscissa polynomial is the square of Res(u,v). -/
theorem norm_reduced (u v : ℚ[X]) (hu : u.Monic) (hd : u ∣ curvePolynomial - v^2) :
    Algebra.norm ℚ (aeval theta u) = (u.resultant v)^2 := by
  rw [norm_aeval_theta, resultant_comm, curve_deg, show 6*u.natDegree = 2*(3*u.natDegree) by omega,
    pow_mul, neg_one_sq, one_pow, one_mul, ← curve_deg]
  let E := AlgebraicClosure ℚ
  apply (algebraMap ℚ E).injective
  rw [map_pow, map_resultant_monic E _ _ hu, map_resultant_monic E _ _ hu,
    ← Multiset.prod_map_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  have hz : aeval x u = 0 := (mem_aroots.mp hx).2
  have h := map_dvd (aeval x) hd
  simpa [hz, sub_eq_zero] using h
theorem coe_eval_int (t : 𝓞 RootField) (ht : (t : RootField) = tRoot) (U : ℤ[X]) :
    ((aeval (t^2) U : 𝓞 RootField) : RootField) =
      aeval theta (U.map (algebraMap ℤ ℚ)) := by
  rw [aeval_map_algebraMap]
  change algebraMap (𝓞 RootField) RootField _ = _
  rw [← aeval_algebraMap_apply, map_pow]
  change aeval ((t : RootField)^2) U = _
  rw [ht]; rfl
theorem norm_integral_value (u v : ℚ[X]) (hu : u.Monic) (hd : u ∣ curvePolynomial - v^2)
    (U : ℤ[X]) (s : ℚ) (hU : U.map (algebraMap ℤ ℚ) = C s * u)
    (t : 𝓞 RootField) (ht : (t : RootField) = tRoot) :
    IsSquare (Ideal.span {aeval (t^2) U}).absNorm := by
  rw [Ideal.absNorm_span_singleton]
  apply IsSquare.map Int.natAbsHom
  rw [← Rat.isSquare_intCast_iff, Algebra.coe_norm_int, coe_eval_int t ht, hU,
    map_mul, aeval_C, map_mul, Algebra.norm_algebraMap, finrank_rootField, norm_reduced u v hu hd]
  exact ⟨s^3 * u.resultant v, by ring⟩
end
end Submission.Obl.Mazur__x13_reduced_value_unit
