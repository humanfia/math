import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open Polynomial
open scoped Polynomial
variable {R : Type*} [CommRing R]
private def TopTerm (p : R[X]) (d : ℕ) (a : R) : Prop := p.natDegree ≤ d ∧ p.coeff d = a
private theorem topC (a : R) : TopTerm (C a) 0 a := by simp [TopTerm]
private theorem topNat (n : ℕ) : TopTerm (n : R[X]) 0 (n : R) := by simpa using topC (n : R)
private theorem TopTerm.add {p q : R[X]} {d : ℕ} {a b : R} (hp : TopTerm p d a) (hq : TopTerm q d b) :
    TopTerm (p+q) d (a+b) := ⟨natDegree_add_le_of_degree_le hp.1 hq.1, by simp [hp.2,hq.2]⟩
private theorem TopTerm.sub {p q : R[X]} {d : ℕ} {a b : R} (hp : TopTerm p d a) (hq : TopTerm q d b) :
    TopTerm (p-q) d (a-b) := ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), by simp [hp.2,hq.2]⟩
private theorem TopTerm.mul {p q : R[X]} {d e : ℕ} {a b : R} (hp : TopTerm p d a) (hq : TopTerm q e b) :
    TopTerm (p*q) (d+e) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),
    (coeff_mul_add_eq_of_natDegree_le hp.1 hq.1).trans (by rw [hp.2,hq.2])⟩
private theorem TopTerm.pow {p : R[X]} {d : ℕ} {a : R} (hp : TopTerm p d a) (n : ℕ) :
    TopTerm (p^n) (n*d) (a^n) :=
  ⟨natDegree_pow_le.trans (Nat.mul_le_mul_left n hp.1), (coeff_pow_of_natDegree_le hp.1).trans (by rw [hp.2])⟩
private theorem step_terms {m : ℕ} (hm : 0 < m) (a b : R) {x z : R[X]} {c : R}
    (hx : TopTerm x m 1) (hz : TopTerm z (m-1) c) :
    TopTerm (num (C a) (C b) x z) (25*m) 1 ∧
    TopTerm (den (C a) (C b) x z) (25*m-1) (c*25) := by
  have hz' : TopTerm z m 0 :=
    ⟨hz.1.trans (Nat.sub_le ..), coeff_eq_zero_of_natDegree_lt (by have := hz.1; omega)⟩
  have hG : TopTerm (cubic (C a) (C b) x z) (3*m) 1 := by
    have h₁ := ((topC a).mul hx).mul (hz'.pow 2)
    have h₂ := (topC b).mul (hz'.pow 3)
    rw [show 0+m+2*m = 3*m by omega] at h₁
    rw [zero_add] at h₂
    simpa [cubic] using ((hx.pow 3).add h₁).add h₂
  have hE : TopTerm (tangent (C a) x z) (2*m) 3 := by
    have h₁ := (topNat 3).mul (hx.pow 2)
    have h₂ := (topC a).mul (hz'.pow 2)
    rw [zero_add] at h₁ h₂
    convert h₁.add h₂ using 1 <;> norm_num [tangent]
  have hU : TopTerm (three (C a) (C b) x z) (4*m) 3 := by
    have h₁ := ((topNat 12).mul hx).mul hG
    have h₂ := hE.pow 2
    rw [show 0+m+3*m = 4*m by omega] at h₁
    rw [show 2*(2*m) = 4*m by omega] at h₂
    convert h₁.sub h₂ using 1 <;> norm_num [three]
  have hV : TopTerm (four (C a) (C b) x z) (6*m) 2 := by
    have h₁ := hE.mul hU
    have h₂ := (topNat 8).mul (hG.pow 2)
    rw [show 2*m+4*m = 6*m by omega] at h₁
    rw [show 0+2*(3*m) = 6*m by omega] at h₂
    convert (topNat 2).mul (h₁.sub h₂) using 1 <;> norm_num [four]
  have hW : TopTerm (five (C a) (C b) x z) (12*m) 5 := by
    have h₁ := ((topNat 16).mul (hG.pow 2)).mul hV
    have h₂ := hU.pow 3
    rw [show 0+2*(3*m)+6*m = 12*m by omega] at h₁
    rw [show 3*(4*m) = 12*m by omega] at h₂
    convert h₁.sub h₂ using 1 <;> norm_num [five]
  have hV₂ := hV.pow 2
  rw [show 2*(6*m) = 12*m by omega] at hV₂
  have h₁ := hx.mul (hW.pow 2)
  have h₂ := ((((topNat 4).mul hG).mul hU).mul hV).mul (hW.sub hV₂)
  rw [show m+2*(12*m) = 25*m by omega] at h₁
  rw [show 0+3*m+4*m+6*m+12*m = 25*m by omega] at h₂
  constructor
  · convert h₁.sub h₂ using 1 <;> norm_num [num]
  · convert hz.mul (hW.pow 2) using 1 <;> first | rfl | omega | norm_num
private theorem orbit_terms (a b : R) (n : ℕ) :
    TopTerm (orbit a b n).1 (25^n) 1 ∧ TopTerm (orbit a b n).2 (25^n-1) (25^n) := by
  induction n with
  | zero => simp [TopTerm, orbit, natDegree_X_le]
  | succ n ih =>
    simpa only [orbit, pow_succ, Nat.mul_comm (25^n) 25] using
      step_terms (pow_pos (by decide : 0<25) n) a b ih.1 ih.2
theorem periodic_degree (a b : R) (n : ℕ) :
    (periodicPolynomial a b n).natDegree ≤ 25^n ∧
    (periodicPolynomial a b n).coeff (25^n) = 1 - (25:R)^n := by
  have ⟨hx,hz⟩ := orbit_terms a b n
  have hX : TopTerm (X : R[X]) 1 1 := by simp [TopTerm, natDegree_X_le]
  have hD := hX.mul hz
  rw [show 1 + (25^n-1) = 25^n by have := pow_pos (by decide : 0<25) n; omega] at hD
  simpa only [TopTerm, one_mul, periodicPolynomial] using hx.sub hD
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
