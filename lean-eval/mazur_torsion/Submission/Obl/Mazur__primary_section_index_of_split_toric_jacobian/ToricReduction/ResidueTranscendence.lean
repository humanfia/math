import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ResidueTranscendence
open MvPolynomial IsLocalRing
noncomputable section
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {ι : Type*}
/-- Normalize a nonzero polynomial over a valued field by a maximal coefficient.
The integral lift has a coefficient equal to one, for any rank of the valuation. -/
theorem primitive_lift (P : MvPolynomial ι K) (hn : P ≠ 0) :
    ∃ (Q : MvPolynomial ι R) (i : ι →₀ ℕ) (a : K), Q.coeff i = 1 ∧
      MvPolynomial.map (algebraMap R K) Q = C a * P := by
  classical
  let V : ValuationSubring K := ⟨(algebraMap R K).range,ValuationRing.isInteger_or_isInteger R⟩
  obtain ⟨i,hi,he⟩ := P.support.exists_max_image (fun j ↦ V.valuation (P.coeff j))
    (MvPolynomial.support_nonempty.mpr hn)
  have hci := MvPolynomial.mem_support_iff.mp hi
  let a := (P.coeff i)⁻¹
  let H := C a * P
  have hcoeff (j : ι →₀ ℕ) : H.coeff j ∈ V := by
    change (C a * P).coeff j ∈ V
    rw [MvPolynomial.coeff_C_mul]
    by_cases hj : j ∈ P.support
    · apply V.mem_of_valuation_le_one
      change V.valuation ((P.coeff i)⁻¹ * P.coeff j) ≤ _
      rw [mul_comm,← div_eq_mul_inv,map_div₀,div_le_one₀ (zero_lt_iff.mpr (V.valuation.ne_zero_iff.mpr hci))]
      exact he j hj
    · rw [notMem_support_iff.mp hj,mul_zero]
      exact V.zero_mem
  obtain ⟨Q,hQ⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap R K) (x := H)).mpr (by
    intro c hc
    obtain ⟨j,_,rfl⟩ := mem_coeffs_iff.mp hc
    exact hcoeff j)
  refine ⟨Q,i,a,?_,hQ⟩
  apply IsFractionRing.injective R K
  have eq := congrArg (fun U : MvPolynomial ι K ↦ U.coeff i) hQ
  simpa only [coeff_map,H,coeff_C_mul,a,inv_mul_cancel₀ hci,map_one] using eq
variable {A : Type*} [CommRing A] [Algebra R A]
    {L k l : Type u} [Field L] [Algebra K L] [Field k] [Field l] [Algebra k l]
/-- Algebraically independent elements of a special fiber stay independent when lifted
to the generic point. The two scalar squares specify the maps to the residue fields. -/
theorem independent_lift (i : A →+* L) (r : A →+* l) (π : R →+* k)
    (hi : ∀ z, i z = 0 → r z = 0)
    (hgen : i.comp (algebraMap R A) = (algebraMap K L).comp (algebraMap R K))
    (hsp : r.comp (algebraMap R A) = (algebraMap k l).comp π)
    (x : ι → A) (hx : AlgebraicIndependent k (r ∘ x)) : AlgebraicIndependent K (i ∘ x) := by
  classical
  apply algebraicIndependent_iff.mpr
  intro P hp
  by_contra hn
  obtain ⟨Q,j,a,hj,eq⟩ := primitive_lift (R := R) P hn
  have hz : i (MvPolynomial.aeval x Q) = 0 := by
    change i (eval₂ (algebraMap R A) x Q) = 0
    rw [eval₂_comp_left,hgen,← eval₂_map]
    change aeval (i ∘ x) (MvPolynomial.map (algebraMap R K) Q) = 0
    rw [eq,map_mul,hp,mul_zero]
  have hs : aeval (r ∘ x) (MvPolynomial.map π Q) = 0 := by
    change eval₂ (algebraMap k l) (r ∘ x) (MvPolynomial.map π Q) = 0
    rw [eval₂_map,← hsp,← eval₂_comp_left]
    exact hi _ hz
  have zero := hx.eq_zero_of_aeval_eq_zero _ hs
  have he := congrArg (fun U : MvPolynomial ι k ↦ U.coeff j) zero
  change ((MvPolynomial.map π) Q).coeff j = 0 at he
  rw [coeff_map,hj,map_one] at he
  exact one_ne_zero he
/-- Under specialization the transcendence degree of the residue field can only decrease. -/
theorem trdeg_le (i : A →+* L) (r : A →+* l) (π : R →+* k)
    (hi : ∀ z, i z = 0 → r z = 0) (hr : Function.Surjective r)
    (hgen : i.comp (algebraMap R A) = (algebraMap K L).comp (algebraMap R K))
    (hsp : r.comp (algebraMap R A) = (algebraMap k l).comp π) :
    Algebra.trdeg k l ≤ Algebra.trdeg K L := by
  classical
  rw [Algebra.trdeg]
  apply ciSup_le'
  intro b
  choose x hx using fun a : b.val ↦ hr a.val
  have hb : AlgebraicIndependent k (r ∘ x) := by
    change AlgebraicIndependent k (fun a ↦ r (x a))
    simpa only [hx] using (show AlgebraicIndependent k (fun a : b.val ↦ a.val) from b.prop)
  exact (independent_lift i r π hi hgen hsp x hb).cardinalMk_le_trdeg
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ResidueTranscendence
