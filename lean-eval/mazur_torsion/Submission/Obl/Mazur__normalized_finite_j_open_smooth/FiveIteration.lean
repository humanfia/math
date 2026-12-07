import Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveDifferential
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
open Polynomial TrivSqZeroExt
variable {K : Type*} [Field K]
private noncomputable def jetAt (x : K) : K[X] →+* DualNumber K where
  toFun P := ⟨P.eval x,P.derivative.eval x⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_mul' P Q := by
    apply TrivSqZeroExt.ext
    · exact eval_mul ..
    · change (P*Q).derivative.eval x = P.eval x*Q.derivative.eval x+P.derivative.eval x*Q.eval x
      simpa only [derivative_mul,eval_add,eval_mul] using
        (add_comm (P.derivative.eval x*Q.eval x) (P.eval x*Q.derivative.eval x))
  map_add' P Q := by
    apply TrivSqZeroExt.ext
    · exact eval_add ..
    · change (P+Q).derivative.eval x = P.derivative.eval x+Q.derivative.eval x
      simp
private theorem jetAt_fst (x : K) (P : K[X]) : (jetAt x P).fst = P.eval x := rfl
private theorem jetAt_snd (x : K) (P : K[X]) : (jetAt x P).snd = P.derivative.eval x := rfl
attribute [local simp] jetAt_fst jetAt_snd
private theorem jetAt_C (x a : K) : jetAt x (C a) = inl a := by
  apply TrivSqZeroExt.ext <;> simp
private theorem iterate_jet (a b x : K) (n : ℕ) :
    ((jetAt x) (orbit a b n).2).fst ≠ 0 →
    ∃ z : DualNumber K, (jetAt x) (orbit a b n).1 = (jetAt x) (orbit a b n).2 * z ∧
      (x^3+a*x+b)*z.snd^2 = 25^n*(z.fst^3+a*z.fst+b) ∧
      (x^3+a*x+b=0 → z.fst=x ∧ z.snd=25^n) := by
  induction n with
  | zero =>
    intro _
    refine ⟨jetAt x X,by simp [orbit],?_,?_⟩ <;> simp
  | succ n ih =>
    intro hd
    let d := jetAt x (orbit a b n).2
    let c := jetAt x (orbit a b n).1
    have hD : jetAt x (orbit a b (n+1)).2 = den (inl a) (inl b) c d := by
      simp only [orbit,map_den,jetAt_C,c,d]
    have hN : jetAt x (orbit a b (n+1)).1 = num (inl a) (inl b) c d := by
      simp only [orbit,map_num,jetAt_C,c,d]
    have hd₀ : d.fst ≠ 0 := fun he => hd (by rw [hD]; simp [den,he])
    obtain ⟨q,hq,hg,hr⟩ := ih hd₀
    change c = d*q at hq
    have h := homogeneous_pair (inl a) (inl b) q 1 d
    rw [mul_one] at h
    rw [hq,h.1] at hN
    rw [hq,h.2] at hD
    have hdq : (den (inl a) (inl b) q 1).fst ≠ 0 :=
      fun he => hd (by rw [hD,fst_mul,he,mul_zero])
    obtain ⟨z,hz,hg',hr'⟩ := affine_differential a b q hdq
    refine ⟨z,by rw [hN,hD,hz,mul_assoc],?_,?_⟩
    · by_cases he : q.fst^3+a*q.fst+b = 0
      · obtain ⟨hz₀,hz₁⟩ := hr' he
        rw [hz₀,hz₁,he,mul_zero]
        rw [he,mul_zero] at hg
        linear_combination 25^2*hg
      · apply mul_left_cancel₀ he
        rw [pow_succ]
        linear_combination (x^3+a*x+b)*hg' + 25*(z.fst^3+a*z.fst+b)*hg
    · intro he
      obtain ⟨hq₀,hq₁⟩ := hr he
      obtain ⟨hz₀,hz₁⟩ := hr' (by rwa [hq₀])
      exact ⟨hz₀.trans hq₀,by rw [hz₁,hq₁,pow_succ,mul_comm]⟩
/-- In characteristic zero the square of the multiplier at a fixed abscissa
is 25^n, or the multiplier is 25^n at a two-torsion abscissa. -/
theorem derivative_ne_zero_at_periodic [CharZero K] (a b x : K)
    (hΔ : 4*a^3+27*b^2 ≠ 0) (n : ℕ) (hx : (periodicPolynomial a b (n+1)).IsRoot x) :
    (periodicPolynomial a b (n+1)).derivative.eval x ≠ 0 := by
  intro hh
  let F := periodicPolynomial a b (n+1)
  let P := orbit a b (n+1)
  have hjet : jetAt x F = 0 := TrivSqZeroExt.ext hx hh
  change jetAt x (P.1-X*P.2) = 0 at hjet
  rw [map_sub,map_mul,sub_eq_zero] at hjet
  have hd : (jetAt x P.2).fst ≠ 0 := by
    have j := orbit_nonzero (evalRingHom x) (a := a) (b := b) (by simpa using hΔ) (n+1)
    intro he
    have he' : P.2.eval x = 0 := he
    have hN : P.1.eval x = 0 := by simpa only [IsRoot,periodicPolynomial,eval_sub,eval_mul,
      eval_X,show (orbit a b (n+1)).2.eval x = 0 from he',mul_zero,sub_zero,P] using hx
    exact j.elim (· hN) (· he')
  obtain ⟨q,hq,hg,hr⟩ := iterate_jet a b x (n+1) hd
  change jetAt x P.1 = jetAt x P.2*q at hq
  have hqu : q = jetAt x X := (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hd)).mul_left_cancel
    (hq.symm.trans (hjet.trans (mul_comm _ _)))
  have hq₀ : q.fst = x := by rw [hqu]; simp
  have hq₁ : q.snd = 1 := by rw [hqu]; simp
  have hne : (1 : K) ≠ 25^(n+1) := by exact_mod_cast (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide : 1 < 25)).ne
  by_cases he : x^3+a*x+b = 0
  · exact hne (hq₁.symm.trans (hr he).2)
  · rw [hq₀,hq₁,one_pow,mul_one] at hg
    exact hne (mul_right_cancel₀ he (by simpa only [one_mul] using hg))
end Submission.Obl.Mazur__normalized_finite_j_open_smooth.FiveMap
