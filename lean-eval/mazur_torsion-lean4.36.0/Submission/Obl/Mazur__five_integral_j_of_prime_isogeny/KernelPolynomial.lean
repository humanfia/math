import Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point.Coordinates
namespace Submission.Obl.Mazur__five_integral_j_of_prime_isogeny
open WeierstrassCurve WeierstrassCurve.Affine
open Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point (abscissa abscissa_eq_iff)
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
/-- Abscissas of the nonidentity points of a finite cyclic subgroup. Up to sign, its
nonzero multiples are represented by the integers from one through half the order. -/
noncomputable def kernelAbscissas (T : W.toAffine.Point) : Finset K :=
  (Finset.Icc 1 (addOrderOf T / 2)).image (fun i : ℕ => abscissa (i • T))
theorem card_kernelAbscissas (T : W.toAffine.Point) :
    (kernelAbscissas T).card = addOrderOf T / 2 := by
  unfold kernelAbscissas
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  intro i hi j hj he
  have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  have hi' : i < addOrderOf T := by omega
  have hj' : j < addOrderOf T := by omega
  have h := (abscissa_eq_iff (nsmul_ne_zero_of_lt_addOrderOf (x := T) (n := i) (by omega) hi')
    (nsmul_ne_zero_of_lt_addOrderOf (x := T) (n := j) (by omega) hj')).mp he
  rcases h with h | h
  · simpa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using nsmul_inj_mod.mp h
  · by_contra hne
    apply nsmul_ne_zero_of_lt_addOrderOf (x := T) (n := i+j) (by omega) (by omega)
    rw [add_nsmul, h, neg_add_cancel]
theorem abscissa_mem_kernelAbscissas_iff (T P : W.toAffine.Point)
    (hT : 0 < addOrderOf T) (hP : P ≠ 0) :
    abscissa P ∈ kernelAbscissas T ↔ P ∈ AddSubgroup.zmultiples T := by
  classical
  constructor
  · intro hx
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx
    have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rcases (abscissa_eq_iff (nsmul_ne_zero_of_lt_addOrderOf (x := T) (n := i) (by omega) (by omega)) hP).mp he with h | h
    · exact h ▸ AddSubgroup.nsmul_mem_zmultiples T i
    · exact (AddSubgroup.zmultiples T).neg_mem_iff.mp (h ▸ AddSubgroup.nsmul_mem_zmultiples T i)
  · intro hm
    have hfin : IsOfFinAddOrder T := addOrderOf_pos_iff.mp hT
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hfin.mem_zmultiples_iff_mem_range_addOrderOf.mp hm)
    have hi' := Finset.mem_range.mp hi
    have hi0 : i ≠ 0 := by rintro rfl; exact hP (zero_nsmul T)
    by_cases hsmall : i ≤ addOrderOf T / 2
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hsmall⟩, rfl⟩
    · let j := addOrderOf T - i
      have hj : j ∈ Finset.Icc 1 (addOrderOf T / 2) :=
        Finset.mem_Icc.mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      have hn := nsmul_ne_zero_of_lt_addOrderOf (x := T) (n := j) (by dsimp [j]; omega) (by dsimp [j]; omega)
      apply (abscissa_eq_iff hn hP).mpr
      refine Or.inr (eq_neg_of_add_eq_zero_left ?_)
      rw [← add_nsmul, Nat.sub_add_cancel hi'.le, addOrderOf_nsmul_eq_zero]
variable {F : Type*} [Field F] [Algebra F K] {E : WeierstrassCurve F}
private theorem abscissa_map (σ : K ≃ₐ[F] K) (P : (E.baseChange K).toAffine.Point) :
    abscissa (Point.map σ.toAlgHom P) = σ (abscissa P) := by
  cases P with
  | zero => exact (map_zero σ).symm
  | some => rfl
/-- Galois descent of the reduced kernel polynomial. Its degree and its vanishing
locus record the order and all nonidentity geometric points of the subgroup. -/
theorem exists_kernelPolynomial [IsGalois F K] (T : (E.baseChange K).toAffine.Point)
    (hT : 0 < addOrderOf T)
    (hstable : ∀ σ : K ≃ₐ[F] K, Point.map σ.toAlgHom T ∈ AddSubgroup.zmultiples T) :
    ∃ g : F[X], g.Monic ∧ g.Separable ∧ g.natDegree = addOrderOf T / 2 ∧
      g.map (algebraMap F K) = ∏ x ∈ kernelAbscissas T, (X - C x) ∧
      ∀ (P : (E.baseChange K).toAffine.Point), P ≠ 0 →
        (aeval (abscissa P) g = 0 ↔ P ∈ AddSubgroup.zmultiples T) := by
  classical
  let s := kernelAbscissas T
  let f : K[X] := ∏ x ∈ s, (X - C x)
  have fixed (σ : K ≃ₐ[F] K) : s.image σ = s := by
    have hs : s.image σ ⊆ s := by
      rintro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have hn := nsmul_ne_zero_of_lt_addOrderOf (x := T) (n := i) (by omega) (by omega)
      rw [← abscissa_map]
      apply (abscissa_mem_kernelAbscissas_iff T _ hT ?_).mpr
      · rw [map_nsmul]
        exact (AddSubgroup.zmultiples T).nsmul_mem (hstable σ) i
      · exact fun he => hn (Point.map_injective σ.toAlgHom (he.trans (map_zero _).symm))
    exact Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_image_of_injective _ σ.injective])
  have hmap (σ : K ≃ₐ[F] K) : f.map σ.toRingHom = f := by
    dsimp [f]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    have hr := Finset.prod_image (s := s) (f := fun x : K => (X : K[X]) - C x)
      (fun _ _ _ _ he => σ.injective he)
    rw [fixed σ] at hr
    exact hr.symm
  have hf : f ∈ (mapRingHom (algebraMap F K)).range := by
    apply (mem_map_range _).mpr
    intro n
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) _).mpr
    intro σ
    simpa using congrArg (fun q : K[X] => q.coeff n) (hmap σ)
  obtain ⟨g, hg⟩ := hf
  change g.map (algebraMap F K) = f at hg
  have hm : f.Monic := monic_prod_X_sub_C _ _
  refine ⟨g, ?_, ?_, ?_, hg, ?_⟩
  · exact (monic_map_iff (f := algebraMap F K)).mp (hg.symm ▸ hm)
  · apply (separable_map (algebraMap F K)).mp
    rw [hg]
    dsimp [f]
    rw [← Finset.prod_coe_sort]
    exact separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  · rw [← natDegree_map (f := algebraMap F K), hg]
    simpa [f, s] using card_kernelAbscissas T
  · intro P hP
    rw [← abscissa_mem_kernelAbscissas_iff T P hT hP, aeval_def, ← eval_map, hg]
    simp [f, s, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
end Submission.Obl.Mazur__five_integral_j_of_prime_isogeny
