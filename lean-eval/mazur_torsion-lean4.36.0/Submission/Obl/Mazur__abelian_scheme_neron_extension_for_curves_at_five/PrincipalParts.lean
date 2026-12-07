import Mathlib
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open MvPolynomial
private theorem flat_truncated_polynomial (A σ : Type*) [CommRing A] (n : ℕ) :
    Module.Flat A (MvPolynomial σ A ⧸ idealOfVars σ A ^ n) := by
  classical
  let P := MvPolynomial σ A
  let I := idealOfVars σ A ^ n
  let trunc : P →ₗ[A] P :=
    { toFun := fun p => AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun d => Finsupp.degree d < n) (AddMonoidAlgebra.coeff p))
      map_add' := fun _ _ => congrArg AddMonoidAlgebra.ofCoeff Finsupp.filter_add
      map_smul' := fun _ _ => congrArg AddMonoidAlgebra.ofCoeff Finsupp.filter_smul }
  have h : I.restrictScalars A ≤ trunc.ker := by
    intro p hp
    apply MvPolynomial.ext
    intro d
    change (if Finsupp.degree d < n then _ else _) = _
    by_cases hd : Finsupp.degree d < n
    · simpa [hd] using (mem_pow_idealOfVars_iff' n p).mp hp d hd
    · simp [hd]
  let i := (I.restrictScalars A).liftQ trunc h
  let e := Submodule.Quotient.restrictScalarsEquiv A I
  let q := (Ideal.Quotient.mkₐ A I).toLinearMap
  apply Module.Flat.of_retract (i.comp e.symm.toLinearMap) q
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk I (trunc p) = Ideal.Quotient.mk I p
  apply Ideal.Quotient.eq.mpr
  rw [mem_pow_idealOfVars_iff']
  intro d hd
  simp only [coeff_sub, sub_eq_zero]
  exact ite_eq_left hd
set_option maxHeartbeats 700000 in
/-- All infinitesimal neighborhoods of a section of a formally smooth affine morphism
are flat over the base. A polynomial presentation centered at the section gives a
split surjection on thickenings. -/
theorem flat_section_thickening {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [Algebra.FormallySmooth A C] (s : C →ₐ[A] A) (n : ℕ) :
    Module.Flat A (C ⧸ RingHom.ker s ^ (n+1)) := by
  classical
  let P := MvPolynomial C A
  let e : P →ₐ[A] C := aeval fun c => c - algebraMap A C (s c)
  have heX (c : C) : e (X c) = c - algebraMap A C (s c) := aeval_X _ _
  have heC (a : A) : e (MvPolynomial.C a) = algebraMap A C a := aeval_C _ _
  have he : Function.Surjective e := fun c =>
    ⟨X c + MvPolynomial.C (s c), by rw [map_add, heX, heC, sub_add_cancel]⟩
  let I := idealOfVars C A
  let J := RingHom.ker s
  have hcom : J.comap e = I := by
    let c₀ : P →ₐ[A] A := ⟨constantCoeff, constantCoeff_C C⟩
    have eq : s.comp e = c₀ := by
      ext c
      change s (e (X c)) = constantCoeff (X c : P)
      simp [heX]
    ext p
    change s (e p) = 0 ↔ p ∈ I
    rw [show s (e p) = constantCoeff p from DFunLike.congr_fun eq p]
    simpa [I, constantCoeff_eq, Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] using (mem_pow_idealOfVars_iff' 1 p).symm
  have hmap : I.map e = J := hcom ▸ Ideal.map_comap_of_surjective e he J
  let q := Ideal.Quotient.mkₐ A (J ^ (n+1))
  let p := Ideal.Quotient.mkₐ A (I ^ (n+1))
  let h : P ⧸ I ^ (n+1) →ₐ[A] C ⧸ J ^ (n+1) :=
    Ideal.Quotient.liftₐ _ (q.comp e) (fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr <| by
      rw [← hmap, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hz)
  have hh (z : P) : h (p z) = q (e z) := rfl
  have hsurj : Function.Surjective h := by
    intro z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, rfl⟩ := he c
    exact ⟨p b, rfl⟩
  have hnil : (I.map p) ^ (n+1) = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  have hpI (z : P) : e z ∈ J ↔ z ∈ I := SetLike.ext_iff.mp hcom z
  have him (z : P ⧸ I ^ (n+1)) (hz : ∃ c ∈ J, h z = q c) : z ∈ I.map p := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨c, hc, heq⟩ := hz
    apply Ideal.mem_map_of_mem
    apply (hpI _).mp
    apply (J.sub_mem_iff_left hc).mp
    exact Ideal.pow_le_self (by omega : n+1 ≠ 0) (Ideal.Quotient.eq.mp heq)
  have hker : RingHom.ker h ≤ I.map p := fun z hz =>
    him z ⟨0, J.zero_mem, (RingHom.mem_ker.mp hz).trans q.map_zero.symm⟩
  let l := Algebra.FormallySmooth.liftOfSurjective q h hsurj
    ⟨n+1, eq_bot_mono (Ideal.pow_right_mono hker _) hnil⟩
  have hl (c : C) : h (l c) = q c := Algebra.FormallySmooth.liftOfSurjective_apply ..
  have hlJ : J.map l ≤ I.map p :=
    Ideal.map_le_iff_le_comap.mpr fun c hc => him (l c) ⟨c, hc, hl c⟩
  let i := Ideal.Quotient.liftₐ (J ^ (n+1)) l (fun z hz => by
    have hm : (J ^ (n+1)).map l ≤ ⊥ := by
      rw [Ideal.map_pow, ← hnil]
      exact Ideal.pow_right_mono hlJ _
    exact hm (Ideal.mem_map_of_mem _ hz))
  have := flat_truncated_polynomial A C (n+1)
  apply Module.Flat.of_retract i.toLinearMap h.toLinearMap
  ext z
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hl c
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
