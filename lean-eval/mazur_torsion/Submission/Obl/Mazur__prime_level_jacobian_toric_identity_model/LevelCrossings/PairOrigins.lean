import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.BranchOpen
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial
universe u
noncomputable section
variable {k : Type u} [Field k]
/-- The zero locus of a parameter restricting to (X,X^p) has isolated points
with smooth integral neighborhoods on the glued polynomial curve. -/
theorem pair_origins (p N : ℕ) (hp : p ≠ 0) (hN : N ≠ 0) (Q : k[X]) (hQ : Q ∣ X^N-1)
    (t : polynomialGluing p Q) (ht : t.val = (X,X^p)) (x : PrimeSpectrum (polynomialGluing p Q))
    (hx : t ∈ x.asIdeal) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ Spec (.of (polynomialGluing p Q))) (q : Y ⟶ Spec (.of k)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ IsIntegral Y ∧ Smooth q ∧
        (∀ v : Y, PreValuationRing (Y.presheaf.stalk v)) ∧
        ∀ y : PrimeSpectrum (polynomialGluing p Q), y ∈ Set.range j → t ∈ y.asIdeal → y = x := by
  let A := polynomialGluing p Q
  let l := (RingHom.fst k[X] k[X]).comp A.val.toRingHom
  let r := (RingHom.snd k[X] k[X]).comp A.val.toRingHom
  let s : k[X] := 1-X^N
  let w := s.comp (X^p)
  have hw : w = 1-(X^p)^N := by simp [w,s,sub_comp,pow_comp]
  have sw : s ∣ w := by
    rw [hw,←pow_mul,Nat.mul_comm, pow_mul]
    exact sub_dvd_pow_sub_pow (1 : k[X]) (X^N) p |> (by simpa using ·)
  have hsQ : Q ∣ s := by rw [show s = -(X^N-1) from (neg_sub ..).symm]; exact hQ.neg_right
  have hQw : Q ∣ w := hsQ.trans sw
  have sp (z : k[X]) : (s*z,0) ∈ A := by
    apply (mem_polynomialGluing p Q _).mpr
    change Q ∣ 0-(s*z).comp (X^p)
    rw [zero_sub,mul_comp]
    exact (dvd_mul_of_dvd_left hQw (z.comp (X^p))).neg_right
  have wp (z : k[X]) : (0,w*z) ∈ A := by
    exact (mem_polynomialGluing p Q _).mpr (by simpa [zero_comp] using dvd_mul_of_dvd_left hQw z)
  let b : A := ⟨(s,0),by simpa using sp 1⟩
  let c : A := ⟨(0,w),by simpa using wp 1⟩
  have one : b+c+t^N = 1 := by
    apply Subtype.ext
    change (s,0)+(0,w)+t.val^N = (1,1)
    rw [ht,hw]
    apply Prod.ext
    · change (s+0)+X^N = 1
      simp [s]
    · change (0+(1-(X^p)^N))+(X^p)^N=1
      simp
  have hzero (f : k[X]) (he : f.eval 0 = 1) : f ≠ 0 := by rintro rfl; simp at he
  by_cases h : b ∈ x.asIdeal
  · have hc : c ∉ x.asIdeal := fun hc ↦ x.isPrime.ne_top <| x.asIdeal.eq_top_iff_one.mpr
      (one ▸ x.asIdeal.add_mem (x.asIdeal.add_mem h hc) (x.asIdeal.pow_mem_of_mem hx N (by omega)))
    have inj : Function.Injective (r.prod l) := fun _ _ eq ↦ Subtype.ext
      (Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq))
    apply branch_at_origin r l inj c t _ rfl _ (congrArg Prod.snd ht) x hc hx
    · exact hzero w (by simp [hw,hp,hN])
    · intro z
      exact ⟨⟨_,wp z⟩,rfl⟩
  · have inj : Function.Injective (l.prod r) := fun _ _ eq ↦ Subtype.ext eq
    apply branch_at_origin l r inj b t _ rfl _ (d := 1) _ x h hx
    · exact hzero s (by simp [s,hN])
    · intro z
      exact ⟨⟨_,sp z⟩,rfl⟩
    · rw [pow_one]
      exact congrArg Prod.fst ht
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
