import Mathlib

open Filter Topology
open scoped BigOperators

private lemma putnam_1991_b4_choose_add_right_eq_sum (n j : ℕ) :
    (n + j).choose j = ∑ k ∈ Finset.range (j + 1), n.choose k * j.choose k := by
  rw [Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => n.choose a * j.choose b) j]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hkj]

private lemma putnam_1991_b4_sum_choose_mul_choose (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (n + 1), n.choose j * j.choose k) =
      n.choose k * 2 ^ (n - k) := by
  have hlen : n + 1 = k + (n + 1 - k) := by omega
  rw [hlen, Finset.sum_range_add]
  have hfirst : (∑ x ∈ Finset.range k, n.choose x * x.choose k) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x hx
    have hxlt : x < k := Finset.mem_range.mp hx
    rw [Nat.choose_eq_zero_of_lt hxlt, mul_zero]
  rw [hfirst, zero_add]
  have hlen2 : n + 1 - k = n - k + 1 := by omega
  rw [hlen2]
  calc
    (∑ x ∈ Finset.range (n - k + 1), n.choose (k + x) * (k + x).choose k)
        = ∑ x ∈ Finset.range (n - k + 1), n.choose k * (n - k).choose x := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxle : k ≤ k + x := by omega
            have h := Nat.choose_mul (n := n) (k := k + x) (s := k) hxle
            simpa [Nat.add_sub_cancel_left] using h
    _ = n.choose k * ∑ x ∈ Finset.range (n - k + 1), (n - k).choose x := by
            rw [Finset.mul_sum]
    _ = n.choose k * 2 ^ (n - k) := by
            rw [Nat.sum_range_choose]

private lemma putnam_1991_b4_delannoy_identity (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), n.choose j * (n + j).choose j) =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (n.choose k * 2 ^ (n - k)) := by
  calc
    (∑ j ∈ Finset.range (n + 1), n.choose j * (n + j).choose j)
        = ∑ j ∈ Finset.range (n + 1), n.choose j *
            (∑ k ∈ Finset.range (n + 1), n.choose k * j.choose k) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [putnam_1991_b4_choose_add_right_eq_sum n j]
            congr 1
            exact Finset.sum_subset (by
              intro x hx
              have hxj : x < j + 1 := Finset.mem_range.mp hx
              exact Finset.mem_range.mpr (by omega)) (by
              intro x hx hnot
              have hxgt : j < x := by
                have hxnot : ¬ x < j + 1 := by simpa [Finset.mem_range] using hnot
                omega
              rw [Nat.choose_eq_zero_of_lt hxgt, mul_zero])
    _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            n.choose j * (n.choose k * j.choose k) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            n.choose j * (n.choose k * j.choose k) := by
            rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.range (n + 1), n.choose k *
            (∑ j ∈ Finset.range (n + 1), n.choose j * j.choose k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
    _ = ∑ k ∈ Finset.range (n + 1), n.choose k * (n.choose k * 2 ^ (n - k)) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [putnam_1991_b4_sum_choose_mul_choose n k hkle]

/--
Suppose $p$ is an odd prime. Prove that $\sum_{j=0}^p \binom{p}{j}\binom{p+j}{j} \equiv 2^p+1 \pmod{p^2}$.
-/
theorem putnam_1991_b4
(p : ℕ)
(podd : Odd p)
(pprime : Prime p)
: (∑ j : Fin (p + 1), (p.choose j) * ((p + j).choose j)) ≡ (2 ^ p + 1) [MOD (p ^ 2)] :=
by
  have hpNat : Nat.Prime p := Nat.prime_iff.mpr pprime
  have hfin :
      (∑ j : Fin (p + 1), (p.choose j) * ((p + j).choose j)) =
        ∑ j ∈ Finset.range (p + 1), p.choose j * (p + j).choose j := by
    simpa using (Fin.sum_univ_eq_sum_range (fun j => p.choose j * (p + j).choose j) (p + 1))
  rw [hfin, putnam_1991_b4_delannoy_identity]
  let f : ℕ → ℕ := fun k => p.choose k * (p.choose k * 2 ^ (p - k))
  change (∑ k ∈ Finset.range (p + 1), f k) ≡ 2 ^ p + 1 [MOD p ^ 2]
  have hp1 : 1 ≤ p := by
    rcases podd with ⟨m, hm⟩
    rw [hm]
    omega
  have hsplit :
      (∑ k ∈ Finset.range (p + 1), f k) =
        f 0 + ((∑ k ∈ Finset.Ico 1 p, f k) + f p) := by
    calc
      (∑ k ∈ Finset.range (p + 1), f k)
          = (∑ k ∈ Finset.range 1, f k) + ∑ k ∈ Finset.Ico 1 (p + 1), f k := by
              exact (Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ p + 1)).symm
      _ = f 0 + ((∑ k ∈ Finset.Ico 1 p, f k) + f p) := by
              rw [Finset.sum_Ico_succ_top hp1 f]
              simp
  rw [hsplit]
  have hmid : (∑ k ∈ Finset.Ico 1 p, f k) ≡ 0 [MOD p ^ 2] := by
    apply Nat.ModEq.sum_zero
    intro k hk
    rw [Nat.modEq_zero_iff_dvd]
    rw [Finset.mem_Ico] at hk
    have hkne : k ≠ 0 := by omega
    have hklt : k < p := hk.2
    have hdvd : p ∣ p.choose k := hpNat.dvd_choose_self hkne hklt
    dsimp [f]
    rcases hdvd with ⟨a, ha⟩
    rw [ha]
    use a * (a * 2 ^ (p - k))
    ring
  have hf0 : f 0 = 2 ^ p := by
    simp [f]
  have hfp : f p = 1 := by
    simp [f]
  rw [hf0, hfp]
  simpa [zero_add, add_assoc] using
    (Nat.ModEq.refl (2 ^ p)).add (hmid.add (Nat.ModEq.refl 1))
