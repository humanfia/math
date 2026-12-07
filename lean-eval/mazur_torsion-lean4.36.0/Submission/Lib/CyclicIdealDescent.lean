import Mathlib
namespace Submission.Lib.CyclicIdealDescent
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
omit [Infinite R] in
/-- In a monogenic ring, a primitive linear relation modulo I forces every
residue class to be represented by an integer. The leading coefficient only
has to be prime to the index of I. -/
theorem intCast_surjective_of_linear_relation (I : Ideal R) {ρ : R}
    (gen : Algebra.adjoin ℤ {ρ} = ⊤) {a b : ℤ} (hc : IsCoprime b (I.absNorm : ℤ))
    (hlin : (a:R)+b*ρ ∈ I) : Function.Surjective (Int.castRingHom (R ⧸ I)) := by
  let f := Ideal.Quotient.mk I
  let T := (Int.castRingHom (R ⧸ I)).range
  have hN := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem I)
  have hh := Ideal.Quotient.eq_zero_iff_mem.mpr hlin
  simp only [map_natCast] at hN
  simp only [map_add, map_mul, map_intCast] at hh
  obtain ⟨p,q,hpq⟩ := hc
  have hcast : (p : R ⧸ I)*b + q*I.absNorm = 1 := by
    simpa using congrArg (Int.castRingHom (R ⧸ I)) hpq
  rw [hN,mul_zero,add_zero] at hcast
  have hgen : f ρ ∈ T := by
    refine ⟨-(p*a),?_⟩
    change ((-(p*a):ℤ) : R ⧸ I) = f ρ
    push_cast
    change (a:R ⧸ I)+b*f ρ = 0 at hh
    linear_combination - (p:R ⧸ I)*hh + f ρ*hcast
  intro z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) z
  change f r ∈ T
  have hr : r ∈ Algebra.adjoin ℤ {ρ} := gen ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem t ht => obtain rfl : t = ρ := ht; exact hgen
  | algebraMap i => exact ⟨i,(map_intCast f i).symm⟩
  | add _ _ _ _ hx hy => simpa only [map_add] using T.add_mem hx hy
  | mul _ _ _ _ hx hy => simpa only [map_mul] using T.mul_mem hx hy
end Submission.Lib.CyclicIdealDescent
