import Mathlib
namespace Submission.Lib.VeluSevenChart
open Polynomial
/-- Integer polynomial expressions in three variables. -/
inductive Formula where
  | lit (n : ℕ)
  | var (i : Fin 3)
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)
  | pow (a : Formula) (n : ℕ)
namespace Formula
def value {A : Type*} [CommRing A] (v : Fin 3 → A) : Formula → A
  | lit n => n
  | var i => v i
  | add a b => a.value v + b.value v
  | sub a b => a.value v - b.value v
  | mul a b => a.value v * b.value v
  | pow a n => a.value v ^ n
def weight (v : Fin 3 → ℕ) : Formula → ℕ
  | lit n => n
  | var i => v i
  | add a b | sub a b => a.weight v + b.weight v
  | mul a b => a.weight v * b.weight v
  | pow a n => a.weight v ^ n
def degree : Formula → ℕ
  | lit _ => 0
  | var _ => 1
  | add a b | sub a b => max a.degree b.degree
  | mul a b => a.degree + b.degree
  | pow a n => a.degree * n
theorem value_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (e : Formula) (v : Fin 3 → A) : f (e.value v) = e.value (fun i => f (v i)) := by
  induction e <;> simp [value, *]
theorem degree_bound {A : Type*} [CommRing A] (e : Formula) (v : Fin 3 → A[X])
    (hv : ∀ i, (v i).natDegree ≤ 1) : (e.value v).natDegree ≤ e.degree := by
  induction e with
  | lit n => simp [value, degree]
  | var i => exact hv i
  | add a b ha hb => exact (natDegree_add_le ..).trans (max_le_max ha hb)
  | sub a b ha hb => exact (natDegree_sub_le ..).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)
  | pow a n ha => exact (natDegree_pow_le).trans (by simpa [degree, Nat.mul_comm] using Nat.mul_le_mul_right n ha)
private theorem coeff_le_weight (p : ℕ[X]) (n : ℕ) : p.coeff n ≤ p.eval 1 := by
  rw [p.eval_eq_sum_range]; simp only [one_pow, mul_one]
  by_cases hn : n ≤ p.natDegree
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)]
/-- If each digit is less than the base, evaluation in that base is injective. -/
private theorem digits_unique {b : ℕ} (hb : 0 < b) {p q : ℕ[X]}
    (hp : ∀ n, p.coeff n < b) (hq : ∀ n, q.coeff n < b) (he : p.eval b = q.eval b) : p = q := by
  ext i
  induction i generalizing p q with
  | zero =>
    have h := he
    rw [← X_mul_divX_add p, ← X_mul_divX_add q, eval_add, eval_add, eval_mul, eval_mul,
      eval_X, eval_C, eval_C] at h
    have hh := congrArg (· % b) h
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using hh
  | succ i ih =>
    have h := he
    rw [← X_mul_divX_add p, ← X_mul_divX_add q, eval_add, eval_add, eval_mul, eval_mul,
      eval_X, eval_C, eval_C] at h
    have hh := congrArg (· % b) h
    have h₀ : p.coeff 0 = q.coeff 0 := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using hh
    rw [h₀, Nat.add_right_cancel_iff, Nat.mul_right_inj hb.ne'] at h
    simpa only [coeff_divX] using ih (p := p.divX) (q := q.divX) (fun n => by simpa only [coeff_divX] using hp (n+1)) (fun n => by simpa only [coeff_divX] using hq (n+1)) h
/-- Split the substituted polynomial into its positive and negative terms. -/
private theorem signed_parts (e : Formula) (v : Fin 3 → ℕ[X]) :
    ∃ p q : ℕ[X], p.eval 1 + q.eval 1 = e.weight (fun i => (v i).eval 1) ∧
      ∀ z : ℕ, (↑(p.eval z : ℕ) : ℤ) - (↑(q.eval z : ℕ) : ℤ) = e.value (fun i => (↑((v i).eval z : ℕ) : ℤ)) := by
  induction e with
  | lit n => exact ⟨C n, 0, by simp [weight], by simp [value]⟩
  | var i => exact ⟨v i, 0, by simp [weight], by simp [value]⟩
  | add a b ha hb =>
    obtain ⟨p,q,h,h'⟩ := ha
    obtain ⟨r,s,k,k'⟩ := hb
    exact ⟨p+r,q+s, by simp [weight, ← h, ← k]; omega, fun z => by
      simp [value, ← h', ← k']; ring⟩
  | sub a b ha hb =>
    obtain ⟨p,q,h,h'⟩ := ha
    obtain ⟨r,s,k,k'⟩ := hb
    exact ⟨p+s,q+r, by simp [weight, ← h, ← k]; omega, fun z => by
      simp [value, ← h', ← k']; ring⟩
  | mul a b ha hb =>
    obtain ⟨p,q,h,h'⟩ := ha
    obtain ⟨r,s,k,k'⟩ := hb
    exact ⟨p*r+q*s,q*r+p*s, by simp [weight, ← h, ← k]; ring, fun z => by
      simp [value, ← h', ← k']; ring⟩
  | pow a n ha =>
    obtain ⟨p,q,h,h'⟩ := ha
    induction n with
    | zero => exact ⟨1,0,by simp [weight],by simp [value]⟩
    | succ n ih =>
      obtain ⟨r,s,k,k'⟩ := ih
      exact ⟨r*p+s*q,s*p+r*q, by simp [weight, pow_succ, ← h, weight] at *; rw [← k]; ring,
        fun z => by simp [value, pow_succ] at *; rw [← k', ← h']; ring⟩
private theorem big_root (e : Formula) (v : Fin 3 → ℕ[X]) (b : ℕ)
    (hb : e.weight (fun i => (v i).eval 1) < b)
    (he : e.value (fun i => (↑((v i).eval b : ℕ) : ℤ)) = 0) (z : ℕ) :
    e.value (fun i => (↑((v i).eval z : ℕ) : ℤ)) = 0 := by
  obtain ⟨p,q,h,h'⟩ := e.signed_parts v
  have heq : p.eval b = q.eval b := by exact_mod_cast (sub_eq_zero.mp ((h' b).trans he))
  have heq' := digits_unique (by omega : 0 < b)
    (fun n => (coeff_le_weight p n).trans_lt (by omega : p.eval 1 < b))
    (fun n => (coeff_le_weight q n).trans_lt (by omega : q.eval 1 < b)) heq
  rw [← h', heq', sub_self]
private theorem interpolate {A : Type*} [Field A] [CharZero A] (e : Formula) (v : Fin 3 → A[X])
    (hv : ∀ i, (v i).natDegree ≤ 1) (z : A)
    (h : ∀ j : ℕ, j ≤ e.degree → e.value (fun i => (v i).eval (j : A)) = 0) :
    e.value (fun i => (v i).eval z) = 0 := by
  have hh := (e.value v).eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun i : Fin (e.degree+1) => (i.val : A))
    (Nat.cast_injective.comp Fin.val_injective)
    (fun i => (e.value_map (evalRingHom (i.val : A)) v).trans (h _ (by omega)))
    (by simpa using Nat.lt_succ_of_le (e.degree_bound v hv))
  exact (e.value_map (evalRingHom z) v).symm.trans (by rw [hh, map_zero])
theorem weight_mono (e : Formula) {v w : Fin 3 → ℕ} (hv : ∀ i, v i ≤ w i) :
    e.weight v ≤ e.weight w := by
  induction e with
  | lit n => rfl
  | var i => exact hv i
  | add a b ha hb | sub a b ha hb => exact Nat.add_le_add ha hb
  | mul a b ha hb => exact Nat.mul_le_mul ha hb
  | pow a n ha => exact Nat.pow_le_pow_left ha n
def base₀ (e : Formula) := e.weight ![1, e.degree, e.degree] + 1
def base₁ (e : Formula) := e.weight ![e.base₀, 1, e.degree] + 1
def base₂ (e : Formula) := e.weight ![e.base₀, e.base₁, 1] + 1
private theorem eval_vec {R : Type*} [CommSemiring R] (z : R) (a b c : R[X]) :
    (fun i => (![a,b,c] i).eval z) = ![a.eval z,b.eval z,c.eval z] := by
  funext i; fin_cases i <;> rfl
private theorem cast_eval_vec (z : ℕ) (a b c : ℕ[X]) :
    (fun i => (↑((![a,b,c] i).eval z : ℕ) : ℤ)) =
      ![↑(a.eval z : ℕ),↑(b.eval z : ℕ),↑(c.eval z : ℕ)] := by
  funext i; fin_cases i <;> rfl
private theorem int_vec {A : Type*} [CommRing A] (a b c : ℤ) :
    (fun i => Int.castRingHom A (![a,b,c] i)) = ![(a:A),(b:A),(c:A)] := by
  funext i; fin_cases i <;> rfl
/-- Exact three-variable identity test. Successively reading in the three
bases recovers all evaluations on an interpolation grid. -/
theorem zero_of_check {A : Type*} [Field A] [CharZero A] (e : Formula)
    (he : e.value ![(e.base₀ : ℤ), (e.base₁ : ℤ), (e.base₂ : ℤ)] = 0)
    (x y z : A) : e.value ![x,y,z] = 0 := by
  have h₂ (k : ℕ) : e.value ![(e.base₀ : ℤ), (e.base₁ : ℤ), (k : ℤ)] = 0 := by
    simpa [cast_eval_vec, eval_vec] using e.big_root ![C e.base₀, C e.base₁, X] e.base₂
      (by simp [eval_vec, base₂]) (by simpa [cast_eval_vec, eval_vec] using he) k
  have h₁ (j k : ℕ) (hk : k ≤ e.degree) : e.value ![(e.base₀ : ℤ), (j : ℤ), (k : ℤ)] = 0 := by
    have hb := e.weight_mono (v := ![e.base₀,1,k]) (w := ![e.base₀,1,e.degree])
      (by intro i; fin_cases i <;> simp [hk])
    simpa [cast_eval_vec, eval_vec] using e.big_root ![C e.base₀, X, C k] e.base₁
      (by simp [eval_vec, base₁]; omega) (by simpa [cast_eval_vec, eval_vec] using h₂ k) j
  have h₀ (i j k : ℕ) (hj : j ≤ e.degree) (hk : k ≤ e.degree) :
      e.value ![(i : A), (j : A), (k : A)] = 0 := by
    have hb := e.weight_mono (v := ![1,j,k]) (w := ![1,e.degree,e.degree])
      (by intro i; fin_cases i <;> simp [hj,hk])
    have hz : e.value ![(i : ℤ),(j : ℤ),(k : ℤ)] = 0 := by
      simpa [cast_eval_vec, eval_vec] using e.big_root ![X, C j, C k] e.base₀
        (by simp [eval_vec, base₀]; omega) (by simpa [cast_eval_vec, eval_vec] using h₁ j k hk) i
    have hh := congrArg (Int.castRingHom A) hz
    rw [value_map, int_vec, map_zero] at hh
    simpa using hh
  have hy (j k : ℕ) (hj : j ≤ e.degree) (hk : k ≤ e.degree) :
      e.value ![x,(j : A),(k : A)] = 0 := by
    simpa [cast_eval_vec, eval_vec] using e.interpolate ![X, C (j : A), C (k : A)]
      (by intro i; fin_cases i <;> simp) x (fun i _ => by simpa [cast_eval_vec, eval_vec] using h₀ i j k hj hk)
  have hz (k : ℕ) (hk : k ≤ e.degree) : e.value ![x,y,(k : A)] = 0 := by
    simpa [cast_eval_vec, eval_vec] using e.interpolate ![C x, X, C (k : A)]
      (by intro i; fin_cases i <;> simp) y (fun j hj => by simpa [cast_eval_vec, eval_vec] using hy j k hj hk)
  simpa [cast_eval_vec, eval_vec] using e.interpolate ![C x, C y, X]
    (by intro i; fin_cases i <;> simp) z (fun k hk => by simpa [cast_eval_vec, eval_vec] using hz k hk)
end Formula
end Submission.Lib.VeluSevenChart
