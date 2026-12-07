import Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Polynomial QuadraticAlgebra
noncomputable section
abbrev redPoly : ℤ[X] →+* (ZMod 2)[X] := mapRingHom (Int.castRingHom (ZMod 2))
section General
variable {R : Type*} [CommRing R] {g h : R}
/-- Determinant of two columns in the polynomial basis of the quadratic algebra. -/
def columns (u v : QuadraticAlgebra R g h) : R := u.re*v.im - v.re*u.im
private lemma columns_mul (z u v : QuadraticAlgebra R g h) :
    columns (z*u) (z*v) = z.norm * columns u v := by
  rw [QuadraticAlgebra.norm_def]
  simp [columns]
  ring
end General
private theorem approx_generator {A : Type*} [CommRing A] (J : Ideal A) {u : A}
    (hJ : ∀ e ∈ J, ∃ q v : A, v ∈ J ∧ e = u*q+2*v) (m : ℕ) (e : A) (he : e ∈ J) :
    ∃ q v : A, e = u*q+2^m*v := by
  induction m generalizing e with
  | zero => exact ⟨0,e,by simp⟩
  | succ m ih =>
    obtain ⟨q,v,hv,h⟩ := hJ e he
    obtain ⟨q',v',he'⟩ := ih v hv
    exact ⟨q+2*q',v',by rw [h,he',pow_succ]; ring⟩
/-- A primitive determinant of two columns in an integral lattice is divisible,
after reduction, by the norm of the generator of the special lattice. Integer
denominators in the two columns may include arbitrary powers of two. -/
theorem norm_dvd_reduced_determinant {g h : ℤ[X]} (J : Ideal (QuadraticAlgebra ℤ[X] g h))
    {u : QuadraticAlgebra ℤ[X] g h} (hn : redPoly u.norm ≠ 0)
    (hJ : ∀ e ∈ J, ∃ q v : QuadraticAlgebra ℤ[X] g h, v ∈ J ∧ e = u*q+2*v)
    {e f : QuadraticAlgebra ℤ[X] g h} (he : e ∈ J) (hf : f ∈ J)
    {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]} (hdet : columns e f = C c * P) :
    redPoly u.norm ∣ redPoly P := by
  have h₂ : Prime (2 : ℤ[X]) := by simpa [map_ofNat] using prime_C_iff.mpr Int.prime_two
  have hnu : ¬(2:ℤ[X]) ∣ u.norm := by
    rintro ⟨t,ht⟩
    apply hn
    rw [ht,map_mul,map_ofNat]
    simp [show (2 : (ZMod 2)[X]) = 0 by reduce_mod_char]
  obtain ⟨d,hc',hd⟩ := (FiniteMultiplicity.of_prime_left Int.prime_two hc).exists_eq_pow_mul_and_not_dvd
  let n := multiplicity (2 : ℤ) c
  change c = 2^n*d at hc'
  obtain ⟨a,b,ha⟩ := approx_generator J hJ (n+1) e he
  obtain ⟨a',b',ha'⟩ := approx_generator J hJ (n+1) f hf
  let k := (2 : ℤ[X])^n
  let rest := columns b f + columns (u*a) b'
  have coePow : (2 : QuadraticAlgebra ℤ[X] g h)^(n+1) =
      algebraMap ℤ[X] _ (2^(n+1)) := by simp [map_ofNat]
  have H : k*(C d*P - 2*rest) = u.norm * columns a a' := by
    have exp : columns e f = columns (u*a) (u*a') + 2^(n+1)*rest := by
      rw [ha, coePow]
      dsimp only [columns, rest]
      simp only [re_add, im_add, re_mul, im_mul, algebraMap_re, algebraMap_im, mul_zero,
        zero_mul, add_zero]
      rw [ha',coePow]
      simp only [re_add, im_add, re_mul, im_mul, algebraMap_re, algebraMap_im, mul_zero,
        zero_mul, add_zero]
      ring
    rw [columns_mul,hdet,hc',map_mul,map_pow,map_ofNat,pow_succ] at exp
    dsimp only [k]
    linear_combination exp
  obtain ⟨q,hq⟩ := h₂.pow_dvd_of_dvd_mul_left n hnu ⟨_,H.symm⟩
  have hcancel : C d*P - 2*rest = u.norm*q := by
    apply mul_left_cancel₀ (pow_ne_zero n h₂.ne_zero)
    rw [H,hq]
    ring
  have hod : (d : ZMod 2) = 1 := by
    have hnd : (d : ZMod 2) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).not.mpr hd
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) d hnd
  exact ⟨redPoly q,by
    have e := congrArg redPoly hcancel
    simp only [map_sub, map_mul, map_ofNat] at e
    rw [show redPoly (C d) = 1 by change (C d).map _ = 1; rw [Polynomial.map_C]; exact (congrArg Polynomial.C hod).trans C_1,
      show (2 : (ZMod 2)[X]) = 0 by reduce_mod_char, one_mul, zero_mul, sub_zero] at e
    exact e⟩
/-- A lifted generator of the reduced ideal generates up to twice the integral ideal. -/
theorem generator_mod_two {A B : Type*} [CommRing A] [CommRing B]
    (ρ : A →+* B) (hsur : Function.Surjective ρ) (hker : ∀ z, ρ z = 0 → (2 : A) ∣ z)
    (J : Ideal A) (hsat : ∀ z : A, 2*z ∈ J → z ∈ J) {u : A} (hu : u ∈ J)
    (hgen : ∀ z ∈ J, ρ u ∣ ρ z) :
    ∀ z ∈ J, ∃ q v : A, v ∈ J ∧ z = u*q+2*v := by
  intro z hz
  obtain ⟨q',hq⟩ := hgen z hz
  obtain ⟨q,rfl⟩ := hsur q'
  obtain ⟨v,hv⟩ := hker (z-u*q) (by rw [map_sub,map_mul,hq,sub_self])
  exact ⟨q,v,hsat v (hv ▸ J.sub_mem hz (J.mul_mem_right _ hu)),by linear_combination hv⟩
/-- Finite zeros visible on the first special chart and zeros specializing to
infinity together have total degree at most the generic polynomial degree. -/
theorem degree_add_trailing_le {P : ℤ[X]} {a b : (ZMod 2)[X]} (hp : redPoly P ≠ 0)
    (ha : a ∣ redPoly P) (hb : b ∣ redPoly P.reverse) :
    a.natDegree + b.natTrailingDegree ≤ P.natDegree := by
  have hd : (redPoly P).natDegree ≤ P.natDegree := natDegree_map_le
  let k := P.natDegree - (redPoly P).natDegree
  have hk : (redPoly P.reverse).coeff k ≠ 0 := by
    change (P.reverse.map _).coeff k ≠ 0
    rw [coeff_map,coeff_reverse,revAt_le (Nat.sub_le ..)]
    have he : P.natDegree-k = (redPoly P).natDegree := Nat.sub_sub_self hd
    rw [he]
    have h := leadingCoeff_ne_zero.mpr hp
    change (P.map _).coeff (redPoly P).natDegree ≠ 0 at h
    rwa [coeff_map] at h
  have hp' : redPoly P.reverse ≠ 0 := fun h => hk (by rw [h,coeff_zero])
  obtain ⟨q,hq⟩ := hb
  have hne := mul_ne_zero_iff.mp (hq ▸ hp')
  have ht := natTrailingDegree_le_of_ne_zero hk
  rw [hq,natTrailingDegree_mul hne.1 hne.2] at ht
  have hd' := natDegree_le_of_dvd ha hp
  dsimp only [k] at ht
  omega
end
end Submission.Obl.Mazur__x13_affine_two_separation
