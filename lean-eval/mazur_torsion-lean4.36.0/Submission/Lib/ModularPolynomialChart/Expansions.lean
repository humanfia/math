import Submission.Lib.PrimeModularPolynomial.CosetOrbit
namespace Submission.Lib.ModularPolynomialChart
open UpperHalfPlane Submission.Lib.PrimeModularPolynomial
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (e : R →+* ℂ)
/-- An everywhere convergent expansion in the nome q on the upper half-plane. -/
def HasNomeExpansion (s : R⟦X⟧) (g : ℍ → ℂ) : Prop :=
  ∀ τ, HasSum (fun n => e (s.coeff n) * q τ ^ n) (g τ)
variable {e} {s t : R⟦X⟧} {g h : ℍ → ℂ}
theorem HasNomeExpansion.const (a : R) :
    HasNomeExpansion e (PowerSeries.C a) (fun _ => e a) := by
  intro τ
  refine (hasSum_ite_eq 0 (e a)).congr_fun fun n => ?_
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]
theorem HasNomeExpansion.X : HasNomeExpansion e PowerSeries.X q := by
  intro τ
  refine (hasSum_ite_eq 1 (q τ)).congr_fun fun n => ?_
  by_cases hn : n = 1 <;> simp [PowerSeries.coeff_X, hn]
theorem HasNomeExpansion.add (hs : HasNomeExpansion e s g) (ht : HasNomeExpansion e t h) :
    HasNomeExpansion e (s + t) (g + h) := fun τ => by
  simpa [add_mul] using (hs τ).add (ht τ)
theorem HasNomeExpansion.neg (hs : HasNomeExpansion e s g) :
    HasNomeExpansion e (-s) (-g) := fun τ => by
  simpa using (hs τ).neg
theorem HasNomeExpansion.mul (hs : HasNomeExpansion e s g) (ht : HasNomeExpansion e t h) :
    HasNomeExpansion e (s*t) (g*h) := by
  intro τ
  let a (n : ℕ) := e (s.coeff n) * q τ ^ n
  let b (n : ℕ) := e (t.coeff n) * q τ ^ n
  have ha : HasSum a (g τ) := hs τ
  have hb : HasSum b (h τ) := ht τ
  have hab := summable_mul_of_summable_norm ha.summable.norm hb.summable.norm
  have hsum := (summable_sum_mul_antidiagonal_of_summable_mul hab).hasSum
  rw [← ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hab, ha.tsum_eq,
    hb.tsum_eq] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hc, pow_add, map_mul]
  dsimp [a, b]
  ring
theorem HasNomeExpansion.pow (hs : HasNomeExpansion e s g) (n : ℕ) :
    HasNomeExpansion e (s^n) (g^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    intro τ
    simpa only [map_one, Pi.one_apply] using HasNomeExpansion.const (e := e) 1 τ
  | succ n ih => simpa [pow_succ] using ih.mul hs
theorem HasNomeExpansion.expand (hs : HasNomeExpansion e s g) (p : ℕ) [NeZero p] :
    HasNomeExpansion e (PowerSeries.expand p (NeZero.ne p) s) (fun τ => g (AInf p • τ)) := by
  intro τ
  have hi : Function.Injective (p * · : ℕ → ℕ) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  apply (hi.hasSum_iff ?_).mp
  · change HasSum (fun n => e ((PowerSeries.expand p (NeZero.ne p) s).coeff (p*n)) *
        q τ ^ (p*n)) _
    have hq : q (AInf p • τ) = q τ ^ p := by rw [q_AInf_smul, pow_two, pow_mul, wParam_pow_m]
    simpa only [PowerSeries.coeff_expand_mul, pow_mul, hq] using hs (AInf p • τ)
  · intro n hn
    have hnd : ¬p ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    simp [PowerSeries.coeff_expand_of_not_dvd _ _ (h := hnd)]
theorem HasNomeExpansion.eq_zero_iff (he : Function.Injective e)
    (hs : HasNomeExpansion e s g) : s = 0 ↔ g = 0 := by
  constructor
  · rintro rfl
    exact funext fun τ => (hs τ).unique (by simp)
  · rintro rfl
    ext n
    apply he
    have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 :=
      analyticAt_cuspFunction_zero one_pos (fun _ => rfl) mdifferentiable_const
        (Filter.const_boundedAtFilter _ (0 : ℂ))
    have hseries (τ : ℍ) : HasSum (fun m => e (s.coeff m) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m) ((0 : ℍ → ℂ) τ) := by
      simpa only [smul_eq_mul, Submission.Lib.PrimeModularPolynomial.q] using hs τ
    have hzero (τ : ℍ) : HasSum (fun m : ℕ => (0 : ℂ) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m) ((0 : ℍ → ℂ) τ) := by simp
    have h₁ := hasFPowerSeriesOnBall_cuspFunction one_pos han hseries
    have h₂ := hasFPowerSeriesOnBall_cuspFunction one_pos han hzero
    have hc := congrArg (fun a : FormalMultilinearSeries ℂ ℂ ℂ => a.coeff n)
      (h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries h₂.hasFPowerSeriesAt)
    simpa [FormalMultilinearSeries.coeff_ofScalars] using hc
end
end Submission.Lib.ModularPolynomialChart
