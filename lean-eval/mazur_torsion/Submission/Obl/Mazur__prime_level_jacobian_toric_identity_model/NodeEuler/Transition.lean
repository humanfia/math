import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PolynomialComponents
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open LevelCrossings Polynomial LaurentPolynomial
open scoped LaurentPolynomial
universe u
noncomputable section
variable {k : Type u} [Field k]
abbrev PolyPair (k : Type u) [Field k] := k[X] × k[X]
abbrev LaurentPair (k : Type u) [Field k] := k[T;T⁻¹] × k[T;T⁻¹]
def direct (k : Type u) [Field k] : k[X] →ₐ[k] k[T;T⁻¹] := Polynomial.toLaurentAlg
def reversed (k : Type u) [Field k] : k[X] →ₐ[k] k[T;T⁻¹] :=
  invert.toAlgHom.comp (direct k)
def pairMap {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B) :
    A × A →ₐ[k] B × B := (f.comp (AlgHom.fst k A A)).prod (f.comp (AlgHom.snd k A A))
def mark (p : ℕ) (Q : k[X]) : polynomialGluing p Q :=
  ⟨(X,X^p),(mem_polynomialGluing p Q _).mpr (by simp)⟩
theorem factor_to_domain {D : Type*} [CommRing D] [IsDomain D] [Algebra k D]
    (p : ℕ) (Q : k[X]) (hd : Q ∣ X-X^(p*p)) (f : polynomialGluing p Q →ₐ[k] D) :
    ∃ (s : Bool) (φ : k[X] →ₐ[k] D), φ.comp (componentMap p Q s) = f := by
  let z := PrimeSpectrum.comap f.toRingHom ⊥
  obtain ⟨s,y,hy⟩ := componentMap_cover p Q hd z
  let m := componentMap p Q s
  have H : RingHom.ker m.toRingHom ≤ RingHom.ker f.toRingHom := by
    intro x hx
    have hx' : x ∈ (PrimeSpectrum.comap m.toRingHom y).asIdeal := by
      change m x ∈ y.asIdeal
      rw [show m x = 0 from hx]
      exact y.asIdeal.zero_mem
    rw [hy] at hx'
    exact (Ideal.mem_bot.mp hx')
  have hs := componentMap_surjective p Q hd s
  exact ⟨s,AlgHom.liftOfSurjective m hs f H,AlgHom.liftOfSurjective_comp ..⟩
private theorem no_root (p : ℕ) (hp : p.Prime) (z : k[T;T⁻¹]) : z^p ≠ T (-1) := by
  intro h
  obtain ⟨n,q,hq⟩ := exists_T_pow z
  have H : q^p * (X : k[X]) = X^(n*p) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,map_pow,hq,mul_pow,h,Polynomial.toLaurent_X,Polynomial.toLaurent_X_pow,T_pow,
      ← T_add,← T_add]
    congr 1
    push_cast
    ring
  have hq₀ : q ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero,zero_mul] at H
    exact (pow_ne_zero _ X_ne_zero) H.symm
  have N := congrArg Polynomial.natDegree H
  rw [natDegree_mul (pow_ne_zero _ hq₀) X_ne_zero,natDegree_pow,natDegree_X,natDegree_X_pow] at N
  exact hp.not_dvd_one <| (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr (N ▸ dvd_mul_left _ _)
theorem reciprocal_transition (p : ℕ) [Fact p.Prime] [CharP k p] (Q : k[X])
    (hd : Q ∣ X-X^(p*p)) (hQ : Q ≠ 0) (f : polynomialGluing p Q →ₐ[k] LaurentPair k)
    (hf : Function.Injective f) (hm : f (mark p Q) = (T (-1), T (-1)^p)) :
    f = (pairMap (reversed k)).comp (polynomialGluing p Q).val := by
  let A := polynomialGluing p Q
  let l := (AlgHom.fst k _ _).comp f
  let r := (AlgHom.snd k _ _).comp f
  have hl : l (mark p Q) = T (-1) := congrArg Prod.fst hm
  have hr : r (mark p Q) = T (-1)^p := congrArg Prod.snd hm
  have revX : reversed k X = T (-1) := by simp [reversed,direct,Polynomial.toLaurent_X]
  obtain ⟨s,φ,he⟩ := factor_to_domain p Q hd l
  have hleft : l = (reversed k).comp (componentMap p Q false) := by
    cases s
    · rw [← he]
      congr 1
      apply Polynomial.algHom_ext
      exact (DFunLike.congr_fun he (mark p Q)).trans (hl.trans revX.symm)
    · exact False.elim (no_root p Fact.out (φ X) (by
        rw [← map_pow]
        exact (DFunLike.congr_fun he (mark p Q)).trans hl))
  obtain ⟨s,ψ,he⟩ := factor_to_domain p Q hd r
  have hright : r = (reversed k).comp (componentMap p Q true) := by
    cases s
    · let z : A := ⟨(0,Q),(mem_polynomialGluing p Q _).mpr (by simp [zero_comp])⟩
      have ez : f z = 0 := Prod.ext (show l z = 0 by rw [hleft]; exact map_zero (reversed k))
        (show r z = 0 by rw [← he]; exact map_zero ψ)
      exact (hQ (congrArg (fun a : A ↦ a.val.2) (hf (ez.trans (map_zero f).symm)))).elim
    · rw [← he]
      congr 1
      apply Polynomial.algHom_ext
      have : ExpChar k[T;T⁻¹] p := ExpChar.of_injective_algebraMap' k p
      apply (frobenius_inj k[T;T⁻¹] p)
      change (ψ X)^p = (reversed k X)^p
      rw [revX,← map_pow]
      exact (DFunLike.congr_fun he (mark p Q)).trans hr
  exact AlgHom.ext fun z ↦ Prod.ext (DFunLike.congr_fun hleft z) (DFunLike.congr_fun hright z)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
