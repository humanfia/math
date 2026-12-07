import Mathlib
namespace Submission.Lib.CuspSpecialization
private theorem power_linear_term {B : Type*} [Ring B] (d : B) (n : ℕ) :
    ∃ t : B, (1+d)^n = 1 + n • d + (d*d)*t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + n • 1 + d*t, ?_⟩
    rw [pow_succ', ht]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, succ_nsmul, mul_assoc]
    abel_nf
    rw [nsmul_add]
    abel
variable {R : Type*} [CommRing R]
private theorem delta_sq_multiple (d : AddMonoid.End R) (s : ℕ)
    (h : ∀ x, (s : R) ∣ d x) (x : R) : (s : R)^2 ∣ d (d x) := by
  obtain ⟨y, hy⟩ := h x
  obtain ⟨z, hz⟩ := h y
  refine ⟨z, ?_⟩
  rw [hy, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hz]
  ring
private theorem delta_cube_multiple (d : AddMonoid.End R) (s : ℕ)
    (h : ∀ x, (s : R) ∣ d x) (x : R) : (s : R)^3 ∣ d (d (d x)) := by
  obtain ⟨y, hy⟩ := h x
  obtain ⟨z, hz⟩ := delta_sq_multiple d s h y
  refine ⟨z, ?_⟩
  rw [hy, ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul, hz]
  ring
/-- A finite-order additive endomorphism that is the identity modulo 5 is the identity
if the ring is 5-adically separated, has torsion-free additive group, and every integer
prime to 5 is invertible. -/
theorem finite_order_end_eq_one [IsAddTorsionFree R]
    (hunit : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : R))
    (hsep : ∀ x : R, (∀ k : ℕ, (5 : R)^(k+1) ∣ x) → x = 0)
    (f : AddMonoid.End R) (hred : ∀ x, (5 : R) ∣ f x - x) {n : ℕ} (hn : 0 < n)
    (hpow : f^n = 1) : f = 1 := by
  let : HasUniqueDiv R := IsAddTorsionFree.hasUniqueDiv
  have killed (g : AddMonoid.End R) (hg : ∀ x, (5 : R) ∣ g x - x)
      (m : ℕ) (hm : m = 5 ∨ ¬5 ∣ m) (hgm : g^m = 1) : g = 1 := by
    let d := g - 1
    have hgd : 1+d = g := by dsimp [d]; abel
    have hdiv (k : ℕ) (x : R) : (5 : R)^(k+1) ∣ d x := by
      induction k generalizing x with
      | zero =>
        rw [zero_add, pow_one]
        change (5 : R) ∣ g x - x
        exact hg x
      | succ k ih =>
        let s := 5^(k+1)
        have hS (y : R) : (s : R) ∣ d y := by simpa [s] using ih y
        rcases hm with rfl | hm
        · have h5 : (1+d)^5 = 1 + 5•d + 10•(d*d) + (d*d*d)*(10 + 5*d + d*d) := by
            noncomm_ring
          rw [hgd, hgm] at h5
          have he := DFunLike.congr_fun h5 x
          let t := (10 + 5*d + d*d : AddMonoid.End R) x
          change x = x + 5 • d x + 10 • d (d x) + d (d (d t)) at he
          obtain ⟨v, hv⟩ := delta_sq_multiple d s hS x
          obtain ⟨w, hw⟩ := delta_cube_multiple d s hS t
          refine ⟨-2*(5:R)^k*v - 5^(2*k)*w, ?_⟩
          apply nsmul_right_injective (M := R) (by decide : 5 ≠ 0)
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          rw [show 2*k = k*2 by omega, pow_mul]
          simp only [nsmul_eq_mul, hv, hw] at he
          have hs : (s : R) = (5 : R)^(k+1) := by simp [s]
          rw [hs] at he
          simp only [pow_succ] at he ⊢
          linear_combination -he
        · obtain ⟨t, ht⟩ := power_linear_term d m
          rw [hgd, hgm] at ht
          have he := DFunLike.congr_fun ht x
          change x = x + m • d x + d (d (t x)) at he
          obtain ⟨w, hw⟩ := delta_sq_multiple d s hS (t x)
          apply (hunit m hm).dvd_mul_left.mp
          refine ⟨-(5:R)^k*w, ?_⟩
          simp only [nsmul_eq_mul, hw, s, Nat.cast_pow, Nat.cast_ofNat] at he
          simp only [pow_succ] at he ⊢
          linear_combination -he
    ext x
    exact sub_eq_zero.mp (hsep (d x) (fun k => hdiv k x))
  have hredm (m : ℕ) (x : R) : (5 : R) ∣ (f^m) x - x := by
    induction m generalizing x with
    | zero => simp
    | succ m hm =>
      rw [pow_succ']
      change (5 : R) ∣ f ((f^m) x) - x
      convert dvd_add (hred ((f^m) x)) (hm x) using 1
      abel
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h5 : 5 ∣ n
    · obtain ⟨m, rfl⟩ := h5
      have he := killed (f^m) (hredm m) 5 (Or.inl rfl) (by rwa [← pow_mul, Nat.mul_comm])
      exact ih m (by omega) (by omega) he
    · exact killed f hred n (.inr h5) hpow
/-- A finite-order action on a mixed-characteristic local coordinate ring is determined
by its reduction modulo 5. Applied to translations at the zero section, this is the
torsion-kernel calculation in specialization. -/
theorem end_eq_one_of_trivial_mod_five [IsLocalRing R] [IsNoetherianRing R]
    [IsAddTorsionFree R] [CharP (IsLocalRing.ResidueField R) 5]
    (f : AddMonoid.End R) (hred : ∀ x, (5 : R) ∣ f x - x)
    {n : ℕ} (hn : 0 < n) (hpow : f^n = 1) : f = 1 := by
  have hu (m : ℕ) (hm : ¬5 ∣ m) : IsUnit (m : R) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, ne_eq, CharP.cast_eq_zero_iff _ 5]
    exact hm
  apply finite_order_end_eq_one hu _ f hred hn hpow
  intro x hx
  let I := Ideal.span ({(5 : R)} : Set R)
  have hproper : I ≠ ⊤ := by
    rw [show I = Ideal.span {(5 : R)} from rfl, ne_eq, Ideal.span_singleton_eq_top,
      ← IsLocalRing.residue_ne_zero_iff_isUnit, map_ofNat]
    exact not_not_intro (by exact_mod_cast CharP.cast_eq_zero (IsLocalRing.ResidueField R) 5)
  have hm : x ∈ ⨅ n : ℕ, I^n := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    cases n with
    | zero => simp
    | succ k => simpa only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hx k
  simpa only [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hproper, Ideal.mem_bot] using hm
end Submission.Lib.CuspSpecialization
