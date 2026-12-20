import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.power_reduction`

If `p ≥ 5` is prime, `b ≥ p` and `a ^ p = b! + p`, then `a = p`.

The proof follows the plan of the parent problem's Child C:

1. `p ∣ b!` (as `p ≤ b`), hence `p ∣ a ^ p = b! + p`, so `p ∣ a`; write `a = p * c`.
2. Then `b! = a^p - p = p * (p^(p-1) * c^p - 1)` and `p ∤ (p^(p-1) * c^p - 1)`,
   so `p^2 ∤ b!`.
3. If `b ≥ 2p` then `p^2 ∣ b!` (as `p^2 ∣ (2p)!` and `(2p)! ∣ b!`), contradiction;
   hence `b ≤ 2p - 1`.
4. The key estimate `(2p-1)! ≤ p^(2p-1)` (pairing `i` with `2p - i`, whose product is
   `p^2 - (p-i)^2 ≤ p^2`) together with `b ≤ 2p-1` gives
   `a^p = b! + p ≤ p^(2p-1) + p < p^(2p)`, so `a < p^2`.
5. Since `a = p * c`, `c < p`. If `c ≠ 1`, pick a prime `q ∣ c`; then `q ≤ c < p ≤ b`, so
   `q ∣ b!` and `q ∣ a^p = b! + p`, hence `q ∣ p`, i.e. `q = p`, contradicting `q ≤ c < p`.
   Therefore `c = 1` and `a = p`.
-/

namespace Submission.Obl.power_reduction

/-- For `p ≥ 1`, `(2p-1)! ≤ p^(2p-1)`.

Pairing each `i ∈ {1, …, p-1}` with `2p - i` (and leaving `p` unpaired) writes
`(2p-1)! = p * ∏ i, i * (2p - i)`, and each factor `i * (2p - i) = p^2 - (p-i)^2` is at
most `p^2`. -/
lemma factorial_two_mul_sub_one_le_pow (p : ℕ) (hp : 1 ≤ p) :
    Nat.factorial (2 * p - 1) ≤ p ^ (2 * p - 1) := by
  have hfact : Nat.factorial (2 * p - 1) = ∏ j ∈ Finset.Ico 1 (2 * p), j := by
    rw [← Finset.prod_Ico_id_eq_factorial (2 * p - 1)]
    congr 1
  have hsplit1 : (∏ j ∈ Finset.Ico 1 (2 * p), j)
      = (∏ j ∈ Finset.Ico 1 p, j) * (∏ j ∈ Finset.Ico p (2 * p), j) := by
    rw [← Finset.prod_Ico_consecutive (fun j : ℕ => j) (by omega : 1 ≤ p) (by omega : p ≤ 2 * p)]
  have hsplit2 : (∏ j ∈ Finset.Ico p (2 * p), j)
      = p * (∏ j ∈ Finset.Ico (p + 1) (2 * p), j) := by
    have h := Finset.prod_Ico_consecutive (fun j : ℕ => j) (by omega : p ≤ p + 1)
      (by omega : p + 1 ≤ 2 * p)
    rw [← h]
    have hsingle : Finset.Ico p (p + 1) = {p} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hsingle, Finset.prod_singleton]
  have hreflect : (∏ j ∈ Finset.Ico (p + 1) (2 * p), j)
      = ∏ j ∈ Finset.Ico 1 p, (2 * p - j) := by
    have h := Finset.prod_Ico_reflect (fun j : ℕ => j) 1 (m := p) (n := 2 * p)
      (by omega : p ≤ 2 * p + 1)
    rw [show 2 * p + 1 - p = p + 1 by omega, show 2 * p + 1 - 1 = 2 * p by omega] at h
    exact h.symm
  have hprod : Nat.factorial (2 * p - 1) = p * ∏ j ∈ Finset.Ico 1 p, (j * (2 * p - j)) := by
    rw [hfact, hsplit1, hsplit2, hreflect]
    have hre : (∏ j ∈ Finset.Ico 1 p, j) * (p * ∏ j ∈ Finset.Ico 1 p, (2 * p - j))
        = p * ((∏ j ∈ Finset.Ico 1 p, j) * ∏ j ∈ Finset.Ico 1 p, (2 * p - j)) := by ring
    rw [hre, ← Finset.prod_mul_distrib]
  have hbound : ∏ j ∈ Finset.Ico 1 p, (j * (2 * p - j)) ≤ ∏ _j ∈ Finset.Ico 1 p, p ^ 2 := by
    apply Finset.prod_le_prod
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hjle : j ≤ p := by omega
    have h2pj : 2 * p - j = p + (p - j) := by omega
    rw [h2pj, Nat.mul_add]
    have hpexp : p * p = p * j + p * (p - j) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hjle]
    rw [pow_two, hpexp, Nat.mul_comm j p]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hjle) (p * j)
  rw [hprod]
  calc p * ∏ j ∈ Finset.Ico 1 p, (j * (2 * p - j))
      ≤ p * ∏ _j ∈ Finset.Ico 1 p, p ^ 2 := Nat.mul_le_mul_left p hbound
    _ = p * (p ^ 2) ^ (Finset.Ico 1 p).card := by rw [Finset.prod_const]
    _ = p * (p ^ 2) ^ (p - 1) := by rw [Nat.card_Ico]
    _ = p ^ (2 * p - 1) := by
        rw [← pow_mul, show 2 * p - 1 = 2 * (p - 1) + 1 by omega, pow_succ]
        ring

end Submission.Obl.power_reduction

theorem Submission.power_reduction :
    ∀ a b p : ℕ, 0 < a → 0 < b → Nat.Prime p → 5 ≤ p → p ≤ b →
      a ^ p = Nat.factorial b + p → a = p := by
  intro a b p ha hb hp h5 hpb heq
  -- Step 1: `p ∣ a`
  have hpfact : p ∣ Nat.factorial b := Nat.dvd_factorial hp.pos hpb
  have hp_dvd_ap : p ∣ a ^ p := by
    rw [heq]
    exact Nat.dvd_add hpfact (dvd_refl p)
  have hpa : p ∣ a := hp.dvd_of_dvd_pow hp_dvd_ap
  obtain ⟨c, hc⟩ := hpa
  have hcpos : 0 < c := by
    have h : 0 < p * c := by rw [← hc]; exact ha
    exact Nat.pos_of_mul_pos_left h
  -- Step 2: `b! = p * (K - 1)` with `K = p^(p-1) * c^p`, and `p ∤ K - 1`
  set K : ℕ := p ^ (p - 1) * c ^ p with hK
  have hpp : p ^ p = p * p ^ (p - 1) := by
    calc p ^ p = p ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      _ = p * p ^ (p - 1) := pow_succ' p (p - 1)
  have h1 : a ^ p = p * K := by
    rw [hc, mul_pow, hpp, hK]
    ring
  have h2 : Nat.factorial b + p = p * K := by rw [← heq, h1]
  have h3 : Nat.factorial b = p * (K - 1) := by
    have h4 : Nat.factorial b = p * K - p := by
      rw [← Nat.add_sub_cancel (Nat.factorial b) p, h2]
    rw [h4, Nat.mul_sub, mul_one]
  have hKpos : 1 ≤ K := by
    rw [hK]
    exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < p)) (Nat.pow_pos hcpos)
  have hK_dvd : p ∣ K := by
    rw [hK]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : p - 1 ≠ 0)) _
  have hKnot : ¬ p ∣ K - 1 := by
    intro hdiv
    have hsub : p ∣ K - (K - 1) := Nat.dvd_sub hK_dvd hdiv
    rw [Nat.sub_sub_self hKpos] at hsub
    exact hp.not_dvd_one hsub
  have hsq : ¬ p ^ 2 ∣ Nat.factorial b := by
    intro hdiv
    rw [h3, show p ^ 2 = p * p by ring] at hdiv
    exact hKnot ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv)
  -- Step 3: `b < 2p`
  have hb2p : b < 2 * p := by
    by_contra hcon
    have h2p : 2 * p ≤ b := by omega
    have hp2_dvd : p ^ 2 ∣ Nat.factorial (2 * p) := by
      have h := Nat.factorial_mul_factorial_dvd_factorial_add p p
      have hpdvd : p ∣ Nat.factorial p := Nat.dvd_factorial hp.pos (le_refl p)
      have hp2 : p ^ 2 ∣ Nat.factorial p * Nat.factorial p := by
        have h2 := Nat.mul_dvd_mul hpdvd hpdvd
        rwa [show p * p = p ^ 2 by ring] at h2
      have h2 : Nat.factorial p * Nat.factorial p ∣ Nat.factorial (2 * p) := by
        simpa [two_mul] using h
      exact dvd_trans hp2 h2
    exact hsq (dvd_trans hp2_dvd (Nat.factorial_dvd_factorial h2p))
  -- Step 4: `a^p < p^(2p)`, hence `a < p^2`
  have hb_le : b ≤ 2 * p - 1 := by omega
  have hfact_le : Nat.factorial b ≤ p ^ (2 * p - 1) :=
    le_trans (Nat.factorial_le hb_le)
      (Submission.Obl.power_reduction.factorial_two_mul_sub_one_le_pow p (by omega))
  have hpow : p ^ (2 * p - 1) + p < p ^ (2 * p) := by
    have hA : p < p ^ (2 * p - 1) := by
      calc p = p ^ 1 := by ring
        _ < p ^ (2 * p - 1) :=
          Nat.pow_lt_pow_right (by omega : 1 < p) (by omega : 1 < 2 * p - 1)
    have h2p : p ^ (2 * p) = p ^ (2 * p - 1) * p := by
      calc p ^ (2 * p) = p ^ (2 * p - 1 + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
        _ = p ^ (2 * p - 1) * p := pow_succ p (2 * p - 1)
    calc p ^ (2 * p - 1) + p
        < p ^ (2 * p - 1) + p ^ (2 * p - 1) := by omega
      _ = 2 * p ^ (2 * p - 1) := by ring
      _ ≤ p * p ^ (2 * p - 1) := Nat.mul_le_mul_right _ (by omega : 2 ≤ p)
      _ = p ^ (2 * p) := by rw [h2p]; ring
  have hap_lt : a ^ p < p ^ (2 * p) := by
    rw [heq]
    exact lt_of_le_of_lt (Nat.add_le_add_right hfact_le p) hpow
  have ha_lt : a < p ^ 2 := by
    rw [show p ^ (2 * p) = (p ^ 2) ^ p by rw [pow_mul]] at hap_lt
    exact (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp hap_lt
  -- Step 5: `a = p * c` with `c < p`; if `c ≠ 1` a prime `q ∣ c` gives `q = p`, impossible
  have hc_lt : c < p := by
    have h : p * c < p * p := by rw [hc] at ha_lt; rwa [pow_two] at ha_lt
    exact Nat.lt_of_mul_lt_mul_left h
  have hc1 : c = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hne
    have hq_le_c : q ≤ c := Nat.le_of_dvd hcpos hqc
    have hq_le_b : q ≤ b := le_trans hq_le_c (le_trans (le_of_lt hc_lt) hpb)
    have hq_dvd_fact : q ∣ Nat.factorial b := Nat.dvd_factorial hq.pos hq_le_b
    have hq_dvd_a : q ∣ a := by rw [hc]; exact dvd_mul_of_dvd_right hqc p
    have hq_dvd_ap : q ∣ a ^ p := dvd_pow hq_dvd_a (by omega : p ≠ 0)
    have hq_dvd_bp : q ∣ Nat.factorial b + p := by rwa [heq] at hq_dvd_ap
    have hq_dvd_p : q ∣ p := by
      have h := Nat.dvd_sub hq_dvd_bp hq_dvd_fact
      rwa [Nat.add_sub_cancel_left] at h
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p
    omega
  rw [hc, hc1, mul_one]
