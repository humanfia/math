import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Primitive
import Submission.Lib.TwoChartSections
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
namespace OverlapPowers
open Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
variable {S D : Type*} [CommRing S] [CommRing D]
/-- Loss of divisibility on extracting a power root. Finiteness of normalization
gives a bound independent of the exponents and the element. -/
def RootBound (S : Type*) [CommRing S] (l : ℕ) : Prop :=
  ∀ (x : S) (h t : ℕ), 0 < t → (5 : S) ^ (h*t) ∣ x^t → (5 : S)^(h-l) ∣ x
private theorem small_choose {e i c : ℕ} (hi : i ≠ 0) (hiN : i ≤ 5^e)
    (he : c+i ≤ e) : 5^c ∣ (5^e).choose i := by
  apply (Nat.prime_five.pow_dvd_iff_le_factorization (Nat.choose_pos hiN).ne').mpr
  have h := Nat.factorization_choose_prime_pow_add_factorization Nat.prime_five hiN hi
  have h' := Nat.mul_factorization_le (p := 5) (n := i)
  omega
private theorem power_bound {s : S} {N j u h l : ℕ} (hl : RootBound S l)
    (hN : 0 < N) (hj : (5:S)^j ∣ s^N) (hh : h*N ≤ j*u) :
    (5:S)^(h-l) ∣ s^u := by
  apply hl _ _ N hN
  calc
    (5:S)^(h*N) ∣ 5^(j*u) := pow_dvd_pow _ hh
    _ ∣ (s^N)^u := by simpa only [pow_mul] using pow_dvd_pow_of_dvd hj u
    _ = (s^u)^N := by rw [← pow_mul, ← pow_mul, mul_comm N u]
private theorem exponent_large {i j N c m : ℕ} (hm : 0 < m) (hi : i ≤ N)
    (hj : m*j + N ≤ m*N) (hc : m*c ≤ i) :
    (j+c-i)*N ≤ j*(N-i) := by
  by_cases h : j+c ≤ i
  · simp [Nat.sub_eq_zero_of_le h]
  have hh : j+c-i+i = j+c := Nat.sub_add_cancel (by omega)
  have hn := Nat.sub_add_cancel hi
  have a : (m*j+N)*i ≤ (m*N)*i := Nat.mul_le_mul_right _ hj
  have b : (m*c)*N ≤ i*N := Nat.mul_le_mul_right _ hc
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  nlinarith only [a,b,congrArg (fun z : ℕ => m*N*z) hh, congrArg (fun z : ℕ => m*j*z) hn]
private theorem exponent_small {i j N : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (j-i)*N ≤ j*(N-i) := by
  by_cases h : j ≤ i
  · simp [Nat.sub_eq_zero_of_le h]
  have hh := Nat.sub_add_cancel (le_of_not_ge h : i ≤ j)
  have hn := Nat.sub_add_cancel hi
  nlinarith only [Nat.mul_le_mul_left i hj, congrArg (fun z : ℕ => z*N) hh,
    congrArg (fun z : ℕ => j*z) hn]
/-- If all exact compatible sections are constant and the overlap detects
divisibility up to a bounded loss, two lifts of a special function vanishing
at a marked point have bounded powers after division by five. -/
theorem boundedFifths_of_overlap (f g : S →+* D) (s : S) (l c : ℕ)
    (hl : RootBound S l) (hs : (5:D) ∣ f s - g s)
    (hc : ∀ (n k : ℕ), k ≠ 0 →
      (5:D)^(n+c) ∣ f (s^k) - g (s^k) → (5:S)^n ∣ s^k) :
    BoundedFifths s := by
  classical
  refine ⟨l+1, ?_⟩
  rintro (_ | m)
  · simp
  let b := c+l+1
  let e := b + (m+1)*b
  let N := 5^e
  have hN : 0 < N := pow_pos (by decide) _
  let j := Nat.findGreatest (fun t => (5:S)^t ∣ s^N) N
  have hj : (5:S)^j ∣ s^N := Nat.findGreatest_spec (P := fun t => (5:S)^t ∣ s^N) (m := 0) (Nat.zero_le _) (by simp)
  have hjN : j ≤ N := Nat.findGreatest_le _
  have goal : m*N ≤ j*(m+1) := by
    by_contra! h
    have hgap : (m+1)*j + N ≤ (m+1)*N := by nlinarith
    have hjlt : j < N := by nlinarith
    apply Nat.findGreatest_is_greatest (P := fun t => (5:S)^t ∣ s^N)
      (n := N) (k := j+1) (Nat.lt_succ_self j) (by omega)
    apply hc _ N hN.ne'
    obtain ⟨v, hv⟩ := hs
    have hfs : f s = 5*v + g s := by linear_combination hv
    rw [map_pow, map_pow, hfs, add_pow,
      ← Finset.sum_erase_add _ _ (Finset.mem_range_succ_iff.mpr (Nat.zero_le N))]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    apply Finset.dvd_sum
    intro i hi
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp (Finset.mem_erase.mp hi).2
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    let q := j+1+c
    by_cases hbig : (m+1)*b ≤ i
    · have hh := power_bound hl hN hj
          (exponent_large (by omega : 0 < m+1) hiN hgap hbig)
      have hd : (5:D)^(j+b-i-l) ∣ (g s)^(N-i) := by simpa only [map_pow, map_ofNat] using map_dvd g hh
      have hpow : (5:D)^i ∣ (5*v)^i := by rw [mul_pow]; exact dvd_mul_right ..
      apply dvd_mul_of_dvd_left _ _
      refine (pow_dvd_pow (5:D) (m := q) (n := i+(j+b-i-l)) ?_).trans ?_
      · dsimp [q,b]; omega
      · rw [pow_add]; exact mul_dvd_mul hpow hd
    · have hh := power_bound hl hN hj (exponent_small hiN hjN)
      have hd : (5:D)^(j-i-l) ∣ (g s)^(N-i) := by simpa only [map_pow, map_ofNat] using map_dvd g hh
      have hpow : (5:D)^i ∣ (5*v)^i := by rw [mul_pow]; exact dvd_mul_right ..
      have hch : (5:D)^b ∣ (N.choose i : D) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_dvd_cast (α := D) (small_choose (c := b) hi0 hiN (by dsimp [e]; omega)))
      refine (pow_dvd_pow (5:D) (m := q) (n := i+(j-i-l)+b) ?_).trans ?_
      · dsimp [q,b]; omega
      · rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul hpow hd) hch
  have hh := power_bound hl hN hj goal
  calc
    (5:S)^(m+1) ∣ 5^(l+1+(m-l)) := pow_dvd_pow _ (by omega)
    _ ∣ 5^(l+1)*s^(m+1) := by rw [pow_add]; exact mul_dvd_mul_left _ hh
end OverlapPowers
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
