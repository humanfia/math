import Mathlib
import ChallengeDeps
import Submission.Obl.p6__greedy_enum

open Nat Finset Classical
set_option linter.unusedVariables false

/-!
# `Submission.p6.admissible_periodic`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6__admissible_periodic`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6__admissible_periodic/`
belong to this obligation.
-/

namespace Submission.Obl.p6__admissible_periodic

/-- Prime divisors of a natural number. -/
def Pn (n : ℕ) : Finset ℕ := n.primeFactors

/-- `P a n` : the prime divisors of the `n`-th term. -/
def P (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := Pn (a n)

/-- `pool a n` : the collection of prime sets `P a 0, ..., P a n`. -/
def pool (a : ℕ → ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).image (fun i => P a i)

/-- `F a n` : the inclusion-minimal members of `pool a n` (the family at stage `n`). -/
def F (a : ℕ → ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  (pool a n).filter (fun M => ∀ T ∈ pool a n, ¬ T ⊂ M)

/-- `added a n` : `n` is a change stage, i.e. `P a n` is a new family member
    (not a superset of any earlier `P a k`). -/
def added (a : ℕ → ℕ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ k < n, ¬ (P a k ⊆ P a n)

/-- Two distinct terms share a factor greater than 1. -/
theorem shares (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (i j : ℕ) (h : i ≠ j) :
    1 < Nat.gcd (a i) (a j) := by
  by_cases hlt : i < j
  · rw [Nat.gcd_comm]
    exact Submission.Obl.p6__greedy_enum.gcd_gt1_earlier a ha i j hlt
  · have hgt : j < i := by
      by_contra h'
      have heq : i = j := by omega
      exact h heq
    exact Submission.Obl.p6__greedy_enum.gcd_gt1_later a ha j i hgt

/-- For numbers above 1, sharing a factor > 1 is the same as sharing a prime. -/
theorem gcd_int (x y : ℕ) (hx : 1 < x) (hy : 1 < y) :
    1 < Nat.gcd x y ↔ (Pn x ∩ Pn y).Nonempty := by
  constructor
  · intro h
    -- h : 1 < gcd x y. gcd x y has a prime factor p; p | x and p | y.
    obtain ⟨p, hpmem⟩ := (Nat.nonempty_primeFactors.mpr h)
    have hpp : p.Prime := (Nat.mem_primeFactors).mp hpmem |>.1
    have hpd : p ∣ Nat.gcd x y := (Nat.mem_primeFactors).mp hpmem |>.2.1
    have hpx : p ∣ x := dvd_trans hpd (Nat.gcd_dvd_left x y)
    have hpy : p ∣ y := dvd_trans hpd (Nat.gcd_dvd_right x y)
    have hpxm : p ∈ Pn x := (Nat.mem_primeFactors).mpr ⟨hpp, hpx, by omega⟩
    have hypm : p ∈ Pn y := (Nat.mem_primeFactors).mpr ⟨hpp, hpy, by omega⟩
    exact ⟨p, Finset.mem_inter.mpr ⟨hpxm, hypm⟩⟩
  · rintro ⟨p, hpm⟩
    rw [Finset.mem_inter] at hpm
    have hpx : p ∣ x := (Nat.mem_primeFactors).mp hpm.1 |>.2.1
    have hpy : p ∣ y := (Nat.mem_primeFactors).mp hpm.2 |>.2.1
    have hpp : p.Prime := (Nat.mem_primeFactors).mp hpm.1 |>.1
    have hpg : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx hpy
    have hpos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x (Nat.zero_lt_of_lt hy)
    have hge : p ≤ Nat.gcd x y := Nat.le_of_dvd hpos hpg
    have h2 : 2 ≤ p := hpp.two_le
    omega

/-- The family `F a n` is never empty. -/
theorem F_nonempty (a : ℕ → ℕ) (n : ℕ) : (F a n).Nonempty := by
  -- F a n = (pool a n).filter (fun M => ∀ T ∈ pool a n, ¬ T ⊂ M).
  -- pool a n is a nonempty Finset (contains P a 0). Take a member M whose
  -- cardinality is minimal among members: it cannot contain a proper subset
  -- from pool a n (that would have smaller cardinality).
  have hpool : (pool a n).Nonempty := by
    rw [pool]
    exact (Finset.image_nonempty.mpr ⟨0, by simp⟩)
  set C := (pool a n).image (fun M => M.card) with hCdef
  have hCnon : C.Nonempty := Finset.image_nonempty.mpr hpool
  set k := C.min' hCnon with hkdef
  have hkle : ∀ c ∈ C, k ≤ c := fun c hc => Finset.min'_le C c hc
  have hkin : k ∈ C := Finset.min'_mem C hCnon
  obtain ⟨M, hM, hTeq⟩ := by
    rw [hCdef] at hkin
    exact Finset.mem_image.mp hkin
  have hMcard : ∀ T ∈ pool a n, M.card ≤ T.card := by
    intro T hT
    rw [hTeq]
    exact hkle (T.card) (Finset.mem_image_of_mem (fun M => M.card) hT)
  have hminim : ∀ T ∈ pool a n, ¬ T ⊂ M := by
    intro T hT hsub
    have hlt : T.card < M.card := Finset.card_lt_card hsub
    have hle : M.card ≤ T.card := hMcard T hT
    omega
  exact ⟨M, Finset.mem_filter.mpr ⟨hM, hminim⟩⟩

/-- A member of the family `F a n` is the prime set of `a 0` or of a change stage
    `a j` with `j ≤ n`. -/
theorem F_desc (a : ℕ → ℕ) (n : ℕ) (M : Finset ℕ) (hM : M ∈ F a n) :
    ∃ j, j ≤ n ∧ P a j = M ∧ (j = 0 ∨ added a j) := by
  have hMpool : M ∈ pool a n := (Finset.mem_filter.mp hM).1
  rw [pool] at hMpool
  obtain ⟨j0, hj0, hM0⟩ := Finset.mem_image.mp hMpool
  have hj0n : j0 ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj0)
  have hnon : ∃ j, j ≤ n ∧ P a j = M := ⟨j0, hj0n, hM0⟩
  let j := Nat.find hnon
  have hj : j ≤ n ∧ P a j = M := Nat.find_spec hnon
  have hjmin : ∀ k, k ≤ n ∧ P a k = M → j ≤ k := fun k hk => Nat.find_le (h := hnon) hk
  by_cases h0 : j = 0
  · exact ⟨j, hj.1, hj.2, Or.inl h0⟩
  · have hj1 : 1 ≤ j := by omega
    have hadded : added a j := by
      by_contra hna
      have hna' : ∃ k < j, P a k ⊆ P a j := by
        by_contra h'
        have hforall : ∀ k < j, ¬ (P a k ⊆ P a j) := by
          intro k hk hsub
          exact h' ⟨k, hk, hsub⟩
        exact hna ⟨hj1, hforall⟩
      obtain ⟨k, hkl, hsub⟩ := hna'
      have hkn : k ≤ n := Nat.le_of_lt (Nat.lt_of_lt_of_le hkl hj.1)
      have hsubM : P a k ⊆ M := by simpa [hj.2] using hsub
      have hPkin : P a k ∈ pool a n := by
        rw [pool]
        exact (Finset.mem_image_of_mem (fun i => P a i) (by simpa using hkn))
      have hnot : ¬ (P a k ⊂ M) := (Finset.mem_filter.mp hM).2 (P a k) hPkin
      have heq : P a k = M := by
        by_contra hne
        have hnotMsub : ¬ (M ⊆ P a k) := by
          intro hMsub
          exact hne (Finset.Subset.antisymm hMsub hsubM).symm
        exact hnot ⟨hsubM, hnotMsub⟩
      have hjk : j ≤ k := hjmin k ⟨hkn, heq⟩
      omega
    exact ⟨j, hj.1, hj.2, Or.inr hadded⟩

/-- Monotonicity of the pool: `pool a (n - 1) ⊆ pool a n`. -/
theorem pool_mono (a : ℕ → ℕ) (n : ℕ) : pool a (n - 1) ⊆ pool a n := by
  intro T hT
  rw [pool] at hT ⊢
  obtain ⟨k, hk, hkT⟩ := Finset.mem_image.mp hT
  have hk' : k ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]
    have hklt : k < n - 1 + 1 := Finset.mem_range.mp hk
    omega
  simpa [hkT] using Finset.mem_image_of_mem (fun i => P a i) hk'

/-- A change stage introduces a new family member: `P a n` is in `F a n`
    and was not in `F a (n - 1)`. -/
theorem added_new (a : ℕ → ℕ) (n : ℕ) (hadd : added a n) :
    P a n ∈ F a n ∧ P a n ∉ F a (n - 1) := by
  have hnew : ∀ k < n, ¬ (P a k ⊆ P a n) := hadd.2
  have hPn : P a n ∈ pool a n := by
    rw [pool]
    exact (Finset.mem_image_of_mem (fun i => P a i) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hminim : ∀ T ∈ pool a n, ¬ T ⊂ P a n := by
    intro T hT hsub
    rw [pool] at hT
    obtain ⟨k, hk, hkT⟩ := Finset.mem_image.mp hT
    by_cases hke : k < n
    · have hsubPk : P a k ⊆ P a n := by simpa [hkT] using hsub.1
      exact (hnew k hke) hsubPk
    · have hklt : k < n + 1 := Finset.mem_range.mp hk
      have heq : k = n := by omega
      have hPnT : P a n = T := by simpa [heq] using hkT
      have hPnsubT : P a n ⊆ T := by rw [hPnT]
      exact hsub.2 hPnsubT
  have hPnF : P a n ∈ F a n := Finset.mem_filter.mpr ⟨hPn, hminim⟩
  have hPnnotFprev : P a n ∉ F a (n - 1) := by
    by_contra h
    -- P a n ∈ F a (n-1): P a n ∈ pool a (n-1): P a n = P a k for some k < n
    have hPnpool : P a n ∈ pool a (n - 1) := (Finset.mem_filter.mp h).1
    rw [pool] at hPnpool
    obtain ⟨k, hk, hTeq⟩ := Finset.mem_image.mp hPnpool
    have hkn : k < n := by
      have hklt : k < n - 1 + 1 := Finset.mem_range.mp hk
      rw [Nat.sub_add_cancel hadd.1] at hklt
      exact hklt
    have hsub : P a k ⊆ P a n := by simpa [hTeq] using Finset.Subset.refl (P a k)
    exact (hnew k hkn) hsub
  exact ⟨hPnF, hPnnotFprev⟩

/-- `a` is non-decreasing. -/
theorem nondec (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (i j : ℕ) (hij : i ≤ j) : a i ≤ a j := by
  induction hij with
  | refl =>
    exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (Submission.Obl.p6__greedy_enum.strictly_inc a ha _))

/-- Every multiple of `a 0` is admissible (shares a factor with every term). -/
theorem multsA_admissible (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (c : ℕ) (hc : 1 ≤ c) :
    ∀ i, 1 < Nat.gcd (a 0 * c) (a i) := by
  intro i
  have hg0 : 1 < Nat.gcd (a 0) (a i) := (Submission.p6.greedy_enum a ha).1 i
  have hdiv : Nat.gcd (a 0) (a i) ∣ Nat.gcd (a 0 * c) (a i) :=
    Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left (a 0) (a i)) (Nat.dvd_mul_right (a 0) c))
                (Nat.gcd_dvd_right (a 0) (a i))
  have hpos : 0 < Nat.gcd (a 0 * c) (a i) :=
    Nat.gcd_pos_of_pos_right (a 0 * c) (Nat.zero_lt_of_lt (ha.1 i))
  have hle : Nat.gcd (a 0) (a i) ≤ Nat.gcd (a 0 * c) (a i) := Nat.le_of_dvd hpos hdiv
  omega

/-- Consecutive terms are at most `a 0` apart. -/
theorem gap_leA (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) (hn : 1 ≤ n) :
    a n - a (n - 1) ≤ a 0 := by
  by_contra h
  have hlt : a 0 < a n - a (n - 1) := by
    by_contra h'
    exact h (Nat.le_of_not_gt h')
  have hle : a (n - 1) ≤ a n := nondec a ha (n - 1) n (by omega)
  have hadd : a (n - 1) + (a n - a (n - 1)) = a n := by
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hle
  have hgap : a (n - 1) + a 0 < a n := by
    have hlt2 : a (n - 1) + a 0 < a (n - 1) + (a n - a (n - 1)) :=
      Nat.add_lt_add_left hlt (a (n - 1))
    simpa [hadd] using hlt2
  -- a multiple of A lies strictly between a (n-1) and a n
  set c := a (n - 1) / a 0 + 1 with hc
  have hcpos : 1 ≤ c := by simpa [hc] using Nat.succ_le_succ (Nat.zero_le (a (n - 1) / a 0))
  have hc1 : a 0 * c > a (n - 1) := by
    have hq : c = a (n - 1) / a 0 + 1 := by simpa using hc
    rw [hq]
    have hdecomp : a (n - 1) = a 0 * (a (n - 1) / a 0) + a (n - 1) % a 0 := (Nat.div_add_mod (a (n - 1)) (a 0)).symm
    have hmod : a (n - 1) % a 0 < a 0 := Nat.mod_lt (a (n - 1)) (Nat.zero_lt_of_lt (ha.1 0))
    have hlt : a (n - 1) < a 0 * (a (n - 1) / a 0) + a 0 := by
      calc
        a (n - 1) = a 0 * (a (n - 1) / a 0) + a (n - 1) % a 0 := hdecomp
        _ < a 0 * (a (n - 1) / a 0) + a 0 := Nat.add_lt_add_left hmod (a 0 * (a (n - 1) / a 0))
    simpa [Nat.mul_add, Nat.mul_one] using hlt
  have hc2 : a 0 * c ≤ a (n - 1) + a 0 := by
    have hq : c = a (n - 1) / a 0 + 1 := by simpa using hc
    rw [hq]
    have hdiv : a 0 * (a (n - 1) / a 0) ≤ a (n - 1) := Nat.mul_div_le (a (n - 1)) (a 0)
    simpa [Nat.mul_add, Nat.mul_one] using Nat.add_le_add_left hdiv (a 0)
  have hc3 : a 0 * c < a n := Nat.lt_of_le_of_lt hc2 hgap
  have hcA : a 0 ≤ a 0 * c := by simpa [Nat.mul_one] using Nat.mul_le_mul_left (a 0) hcpos
  have hadm : ∀ i, 1 < Nat.gcd (a 0 * c) (a i) := multsA_admissible a ha c hcpos
  have hterm : a 0 * c ∈ Set.range a := ((Submission.p6.greedy_enum a ha).2 (a 0 * c) hcA).mpr hadm
  obtain ⟨j, hj⟩ := hterm
  have hjc : a (n - 1) < a j := by simpa [hj] using hc1
  have hjn : a j < a n := by simpa [hj] using hc3
  have hjge : n ≤ j := by
    by_contra h'
    have hj' : j ≤ n - 1 := by omega
    have hle : a j ≤ a (n - 1) := nondec a ha j (n - 1) hj'
    exact (Nat.lt_irrefl (a (n - 1))) (Nat.lt_of_lt_of_le hjc hle)
  have hjlt : j < n := by
    have hsub : n - 1 < n := Nat.sub_lt hn (Nat.zero_lt_one)
    exact Nat.lt_of_le_of_lt (by
      by_contra h''
      have hj' : n ≤ j := by omega
      have hle : a n ≤ a j := nondec a ha n j hj'
      exact (Nat.lt_irrefl (a n)) (Nat.lt_of_le_of_lt hle hjn)) hsub
  omega

/-- In the `(B)` setup: `n` change stage, `q > a 0` prime, `q ∣ a n`, `m = a n / q`.
    Then `a 0 * m` is a term `a k` with `k < n`. -/
theorem am_term (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hadd : added a n) (q : ℕ) (hq : q.Prime) (hqb : a 0 < q) (hqd : q ∣ a n) :
    ∃ k < n, a k = a 0 * (a n / q) := by
  set m := a n / q with hm
  have hmq : q * m = a n := by rw [← Nat.mul_div_cancel' hqd]
  have hcpos : 1 ≤ m := by
    have hapos : 1 < a n := ha.1 n
    by_contra h
    have hm0 : m = 0 := by
      by_contra hne
      have hpos : 0 < m := Nat.pos_of_ne_zero hne
      exact h hpos
    rw [hm0, Nat.mul_zero] at hmq
    omega
  have hcA : a 0 ≤ a 0 * m := by simpa [Nat.mul_one] using Nat.mul_le_mul_left (a 0) hcpos
  have hadm : ∀ i, 1 < Nat.gcd (a 0 * m) (a i) := multsA_admissible a ha m hcpos
  have hterm : a 0 * m ∈ Set.range a := ((Submission.p6.greedy_enum a ha).2 (a 0 * m) hcA).mpr hadm
  obtain ⟨k, hk⟩ := hterm
  have hklt : k < n := by
    have hlt : a 0 * m < a n := by
      have hAm : a 0 * m < q * m := mul_lt_mul_of_pos_right hqb hcpos
      simpa [hmq] using hAm
    by_contra h
    have hk' : n ≤ k := by omega
    have hle : a n ≤ a k := nondec a ha n k hk'
    have hkn : a k = a 0 * m := by simpa using hk
    have hlt2 : a k < a n := by rw [hkn]; exact hlt
    exact (Nat.lt_irrefl (a n)) (Nat.lt_of_le_of_lt hle hlt2)
  exact ⟨k, hklt, by simpa [hm] using hk⟩

/-- Every member of the pool contains a family member (an inclusion-minimal member below it). -/
theorem pool_has_family (a : ℕ → ℕ) (n : ℕ) (X : Finset ℕ) (hX : X ∈ pool a n) :
    ∃ M, M ∈ F a n ∧ M ⊆ X := by
  set S := (pool a n).filter (fun Y => Y ⊆ X) with hSdef
  have hSnon : S.Nonempty := ⟨X, by
    rw [hSdef]
    exact Finset.mem_filter.mpr ⟨hX, Finset.Subset.refl X⟩⟩
  set C := S.image (fun Y => Y.card) with hCdef
  have hCnon : C.Nonempty := Finset.image_nonempty.mpr hSnon
  set k := C.min' hCnon with hkdef
  have hkle : ∀ c ∈ C, k ≤ c := fun c hc => Finset.min'_le C c hc
  have hkin : k ∈ C := Finset.min'_mem C hCnon
  obtain ⟨M, hM, hTeq⟩ := by
    rw [hCdef] at hkin
    exact Finset.mem_image.mp hkin
  have hMcard : ∀ Y ∈ S, M.card ≤ Y.card := by
    intro Y hY
    rw [hTeq]
    exact hkle (Y.card) (Finset.mem_image_of_mem (fun Y => Y.card) hY)
  have hMsub : M ⊆ X := (Finset.mem_filter.mp hM).2
  have hMminim : ∀ T ∈ pool a n, ¬ T ⊂ M := by
    intro T hT hsub
    have hTsub : T ⊆ X := Finset.Subset.trans (Finset.ssubset_iff_subset_ne.mp hsub |>.1) hMsub
    have hTS : T ∈ S := Finset.mem_filter.mpr ⟨hT, hTsub⟩
    have hMleT : M.card ≤ T.card := hMcard T hTS
    have hlt : T.card < M.card := Finset.card_lt_card hsub
    omega
  have hMF : M ∈ F a n := by
    have hMpool : M ∈ pool a n := (Finset.mem_filter.mp hM).1
    exact Finset.mem_filter.mpr ⟨hMpool, hMminim⟩
  exact ⟨M, hMF, hMsub⟩

/-- If `b` shares a prime with every family member at stage `n`, then `b` hits
    every term `a i` with `i ≤ n`. -/
theorem family_hit_all_terms (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) (b : ℕ)
    (hb : ∀ M, M ∈ F a n → (Pn b ∩ M).Nonempty) :
    ∀ i, i ≤ n → 1 < Nat.gcd b (a i) := by
  intro i hin
  have hP : P a i ∈ pool a n := by
    rw [pool]
    exact Finset.mem_image_of_mem (fun j => P a j) (Finset.mem_range.mpr (by omega))
  obtain ⟨M, hM, hsub⟩ := pool_has_family a n (P a i) hP
  have hMnon : (Pn b ∩ M).Nonempty := hb M hM
  obtain ⟨p, hp⟩ := hMnon
  rw [Finset.mem_inter] at hp
  have hpp : p.Prime := (Nat.mem_primeFactors).mp hp.1 |>.1
  have hpb : p ∣ b := (Nat.mem_primeFactors).mp hp.1 |>.2.1
  have hpi : p ∣ a i := by
    have hpM : p ∈ M := hp.2
    have hpP : p ∈ P a i := hsub hpM
    exact (Nat.mem_primeFactors).mp hpP |>.2.1
  have hpg : p ∣ Nat.gcd b (a i) := Nat.dvd_gcd hpb hpi
  have hpos : 0 < Nat.gcd b (a i) := Nat.gcd_pos_of_pos_right b (Nat.zero_lt_of_lt (ha.1 i))
  have hle : p ≤ Nat.gcd b (a i) := Nat.le_of_dvd hpos hpg
  have h2 : 2 ≤ p := hpp.two_le
  omega

/-- In the `(B)` setup with the induction hypothesis, `q` is not a factor of any
    family member at stage `n - 1`. -/
theorem q_not_in_family (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hadd : added a n) (q : ℕ) (hq : q.Prime) (hqb : a 0 < q)
    (hIH : ∀ j, added a j → j < n → ∀ r, r.Prime → r ∣ a j → r ≤ a 0)
    (M : Finset ℕ) (hM : M ∈ F a (n - 1)) : q ∉ M := by
  obtain ⟨j, hjn, hjeq, hj0⟩ := F_desc a (n - 1) M hM
  have hjlt : j < n := Nat.lt_of_le_of_lt hjn (Nat.sub_lt hadd.1 (Nat.zero_lt_one))
  by_contra hqin
  have hqinM : q ∈ M := hqin
  have hqd : q ∣ a j := by
    rw [hjeq.symm] at hqinM
    exact (Nat.mem_primeFactors).mp hqinM |>.2.1
  by_cases h0 : j = 0
  · have hqA : q ∣ a 0 := by simpa [h0] using hqd
    have hqle : q ≤ a 0 := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha.1 0)) hqA
    exact (Nat.lt_irrefl q) (Nat.lt_of_le_of_lt hqle hqb)
  · have haddj : added a j := hj0.resolve_left h0
    have hqr : q ≤ a 0 := hIH j haddj hjlt q hq hqd
    exact (Nat.lt_irrefl q) (Nat.lt_of_le_of_lt hqr hqb)

/-- In the `(B)` setup with the induction hypothesis, `m = a n / q` shares a prime
    with every family member at stage `n - 1`. -/
theorem m_hits_family (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hadd : added a n) (q : ℕ) (hq : q.Prime) (hqb : a 0 < q) (hqd : q ∣ a n)
    (hIH : ∀ j, added a j → j < n → ∀ r, r.Prime → r ∣ a j → r ≤ a 0)
    (M : Finset ℕ) (hM : M ∈ F a (n - 1)) : (Pn (a n / q) ∩ M).Nonempty := by
  set m := a n / q with hm
  obtain ⟨j, hjn, hjeq, hj0⟩ := F_desc a (n - 1) M hM
  have hjlt : j ≤ n - 1 := hjn
  have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hadd.1
  have hain : 1 < Nat.gcd (a n) (a j) := by
    simpa [hidx] using (ha.2 (n - 1)).2.1 j hjlt
  have hnon : (Pn (a n) ∩ Pn (a j)).Nonempty :=
    (gcd_int (a n) (a j) (ha.1 n) (ha.1 j)).mp hain
  dsimp [P] at hjeq
  have hMnon : (Pn (a n) ∩ M).Nonempty := by simpa [hjeq] using hnon
  have hqnot : q ∉ M := q_not_in_family a ha n hadd q hq hqb hIH M hM
  have hmq : q * m = a n := by rw [← Nat.mul_div_cancel' hqd]
  have hmn0 : m ≠ 0 := by
    have hapos : 1 < a n := ha.1 n
    by_contra h
    have heq : a n = 0 := by simpa [h, Nat.mul_zero] using hmq.symm
    omega
  have hPqm : Pn (q * m) = Pn q ∪ Pn m := by
    simpa [Pn] using Nat.primeFactors_mul hq.pos.ne' hmn0
  have hPq : Pn q = {q} := by simpa [Pn] using hq.primeFactors
  have hPna : Pn (a n) = {q} ∪ Pn m := by simp [hmq.symm, hPqm, hPq]
  rw [hPna] at hMnon
  obtain ⟨p, hp⟩ := hMnon
  rw [Finset.mem_inter] at hp
  obtain ⟨hpU, hpM⟩ := hp
  by_cases hpq : p = q
  · exfalso
    exact hqnot (by simpa [hpq] using hpM)
  · have h : p = q ∨ p ∈ Pn m := by simpa using hpU
    exact ⟨p, Finset.mem_inter.mpr ⟨h.resolve_left hpq, hpM⟩⟩

/-- In the `(B)` setup with the induction hypothesis, `m = a n / q` hits every term
    `a i` with `i < n`. -/
theorem m_hits_prev (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hadd : added a n) (q : ℕ) (hq : q.Prime) (hqb : a 0 < q) (hqd : q ∣ a n)
    (hIH : ∀ j, added a j → j < n → ∀ r, r.Prime → r ∣ a j → r ≤ a 0) :
    ∀ i < n, 1 < Nat.gcd (a n / q) (a i) := by
  set m := a n / q with hm
  have hmfam : ∀ M, M ∈ F a (n - 1) → (Pn m ∩ M).Nonempty := by
    intro M hM
    exact m_hits_family a ha n hadd q hq hqb hqd hIH M hM
  intro i hin
  have hit : 1 < Nat.gcd m (a i) := family_hit_all_terms a ha (n - 1) m hmfam i (by omega)
  simpa [hm] using hit

/-- In the `(B)` setup with the induction hypothesis: either `m = a n / q < a 0`,
    or `m` itself is a term `a t` for some `t < n`. -/
theorem m_lt_or_term (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hadd : added a n) (q : ℕ) (hq : q.Prime) (hqb : a 0 < q) (hqd : q ∣ a n)
    (hIH : ∀ j, added a j → j < n → ∀ r, r.Prime → r ∣ a j → r ≤ a 0) :
    a 0 > a n / q ∨ ∃ t < n, a t = a n / q := by
  set m := a n / q with hm
  have hmprev : ∀ i < n, 1 < Nat.gcd m (a i) := m_hits_prev a ha n hadd q hq hqb hqd hIH
  by_cases hlt : m < a 0
  · exact Or.inl (by simpa [hm] using hlt)
  · have hge : a 0 ≤ m := Nat.le_of_not_lt hlt
    have hmq : q * m = a n := by rw [← Nat.mul_div_cancel' hqd]
    have hmpos : 0 < m := Nat.le_of_lt (Nat.lt_of_lt_of_le (ha.1 0) hge)
    have hmn : m < a n := by
      have hm1 : 1 * m < q * m := mul_lt_mul_of_pos_right hq.one_lt hmpos
      simpa [hmq.symm] using hm1
    -- m cannot lie strictly between a (n - 1) and a n: m shares a prime with
    -- every earlier term, but the gap property demands a coprime term there
    have hnotgt : ¬ (a (n - 1) < m) := by
      by_contra h
      have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hadd.1
      have hmall : ∀ i ≤ n - 1, 1 < Nat.gcd m (a i) := by
        intro i hi
        have hisucc : i + 1 ≤ n := by simpa [hsub1] using Nat.add_le_add_right hi 1
        exact hmprev i (Nat.lt_of_succ_le hisucc)
      have hidx : n - 1 + 1 = n := hsub1
      have hfail : ∃ i ≤ n - 1, Nat.gcd m (a i) = 1 :=
        (ha.2 (n - 1)).2.2 m h (by simpa [hidx] using hmn)
      obtain ⟨i, hi, hgc⟩ := hfail
      have hmalli : 1 < Nat.gcd m (a i) := hmall i hi
      rw [hgc] at hmalli
      exact (Nat.lt_irrefl 1) hmalli
    have hle : m ≤ a (n - 1) := Nat.le_of_not_lt hnotgt
    -- If m is not a term, it lies strictly between two consecutive terms
    -- a t < m < a (t + 1), again contradicting the gap property
    have hterm : ∃ t < n, a t = m := by
      by_contra hnt
      have hltm : m < a (n - 1) := by
        by_contra h
        have heq : m = a (n - 1) := by omega
        exact hnt ⟨n - 1, Nat.sub_lt hadd.1 (Nat.zero_lt_one), heq.symm⟩
      set T := (Finset.range n).filter (fun t => a t ≤ m) with hTdef
      have hTnon : T.Nonempty := ⟨0, by
        rw [hTdef]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hadd.1, hge⟩⟩
      set t := T.max' hTnon with htdef
      have htn : t ∈ T := Finset.max'_mem T hTnon
      have htlt : t < n := Finset.mem_range.mp (Finset.mem_filter.mp htn).1
      have htle : a t ≤ m := (Finset.mem_filter.mp htn).2
      have htnp1 : t + 1 < n := by
        by_contra h
        have htn1 : n - 1 ≤ t := by omega
        have hle2 : a (n - 1) ≤ a t := nondec a ha (n - 1) t htn1
        have hmt : m < a t := Nat.lt_of_lt_of_le hltm hle2
        exact (Nat.lt_irrefl (a t)) (Nat.lt_of_le_of_lt htle hmt)
      have hgt : m < a (t + 1) := by
        by_contra h
        have hle2 : a (t + 1) ≤ m := by omega
        have htnp1T : t + 1 ∈ T := by
          rw [hTdef]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htnp1, hle2⟩
        have hmax' : t + 1 ≤ t := Finset.le_max' T (t + 1) htnp1T
        omega
      have htl : a t < m := by
        by_contra h
        have heq : a t = m := by omega
        exact hnt ⟨t, htlt, heq⟩
      have hmall : ∀ i ≤ t, 1 < Nat.gcd m (a i) := fun i hi => hmprev i (by omega)
      have hfail : ∃ i ≤ t, Nat.gcd m (a i) = 1 := (ha.2 t).2.2 m htl hgt
      obtain ⟨i, hi, hgc⟩ := hfail
      have hmalli : 1 < Nat.gcd m (a i) := hmall i hi
      rw [hgc] at hmalli
      exact (Nat.lt_irrefl 1) hmalli
    exact Or.inr (by simpa [hm] using hterm)

/-- The primes at most `a 0`. -/
def S (a : ℕ → ℕ) : Finset ℕ := (Finset.range (a 0 + 1)).filter Nat.Prime

/-- `U a` : the union of all family members `F a n`. -/
def U (a : ℕ → ℕ) : Set (Finset ℕ) := ⋃ n, (F a n : Set (Finset ℕ))

/-- A Finset that is exactly `U a`: its members are the subsets of `S a`
    that belong to `U a`. -/
noncomputable def U_fin (a : ℕ → ℕ) : Finset (Finset ℕ) :=
    (Finset.powerset (S a)).filter (fun M => M ∈ U a)

/-- `L a` : a multiple of every prime that occurs in a member of `U a`. -/
noncomputable def L (a : ℕ → ℕ) : ℕ := (U_fin a).prod (fun M => M.prod id)

/-- `R a` : the residues `r < L a` that hit every member of `U a`. -/
noncomputable def R (a : ℕ → ℕ) : Finset ℕ :=
    (Finset.range (L a)).filter (fun r => ∀ M ∈ U_fin a, ∃ p ∈ M, p ∣ r)

/-- If `a 0 < b < a n` and `b` shares a prime with every term `a i` with
    `i < n`, then `b` is itself a term: `b = a j` for some `j < n`. -/
theorem between_is_earlier_term (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hn : 1 ≤ n) (b : ℕ) (hbA : a 0 < b) (hlt : b < a n)
    (hhit : ∀ i < n, 1 < Nat.gcd b (a i)) :
    ∃ j < n, a j = b := by
  -- b does not lie strictly between a (n - 1) and a n: the gap property
  -- would give a term with index at most n - 1 that is coprime to b
  have hle : b ≤ a (n - 1) := by
    by_contra h
    have hab : a (n - 1) < b := Nat.not_le.mp h
    have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hfail : ∃ i ≤ n - 1, Nat.gcd b (a i) = 1 :=
      (ha.2 (n - 1)).2.2 b hab (by simpa [hidx] using hlt)
    obtain ⟨i, hi, hgc⟩ := hfail
    have hmalli : 1 < Nat.gcd b (a i) := hhit i (by omega)
    rw [hgc] at hmalli
    exact (Nat.lt_irrefl 1) hmalli
  -- take the first index t with b ≤ a t
  set T := (Finset.range n).filter (fun t => b ≤ a t) with hTdef
  have hTnon : T.Nonempty := ⟨n - 1, by
    rw [hTdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt hn (Nat.zero_lt_one)), hle⟩⟩
  set t := T.min' hTnon with htdef
  have htn : t ∈ T := Finset.min'_mem T hTnon
  have htlt : t < n := Finset.mem_range.mp (Finset.mem_filter.mp htn).1
  have hbt : b ≤ a t := (Finset.mem_filter.mp htn).2
  have htnz : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    have hbA' : b ≤ a 0 := by simpa [ht0] using hbt
    exact (Nat.lt_irrefl b) (Nat.lt_of_le_of_lt hbA' hbA)
  -- a (t - 1) < b: otherwise t - 1 would be an earlier member of T
  have htl : a (t - 1) < b := by
    by_contra h
    have hle2 : b ≤ a (t - 1) := by omega
    have htpT : t - 1 ∈ T := by
      rw [hTdef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle2⟩
    have hmin' : t ≤ t - 1 := Finset.min'_le T (t - 1) htpT
    omega
  by_cases heq : a t = b
  · exact ⟨t, htlt, heq⟩
  · have hbt' : b < a t := by
      by_contra h
      have heq' : a t = b := by omega
      exact heq heq'
    -- b lies strictly between two consecutive terms, against the gap property
    have hidx : t - 1 + 1 = t := Nat.sub_add_cancel htnz
    have hfail : ∃ i ≤ t - 1, Nat.gcd b (a i) = 1 :=
      (ha.2 (t - 1)).2.2 b htl (by simpa [hidx] using hbt')
    obtain ⟨i, hi, hgc⟩ := hfail
    have hmalli : 1 < Nat.gcd b (a i) := hhit i (by omega)
    rw [hgc] at hmalli
    exfalso
    exact (Nat.lt_irrefl 1) hmalli

/-- In the `(B)` setup: a multiple `b` of `m = a n / q` with `a 0 < b < a n`
    whose prime set is contained in `P(m) ∪ {q}` would have to be an earlier
    term `a j` with `P(a j) ⊆ P(a n)`, contradicting the change stage. -/
theorem b_between_contradicts (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a)
    (n : ℕ) (hadd : added a n) (q : ℕ) (hq : q.Prime) (hqb : a 0 < q) (hqd : q ∣ a n)
    (hmprev : ∀ i < n, 1 < Nat.gcd (a n / q) (a i))
    (b : ℕ) (hmd : a n / q ∣ b) (hbA : a 0 < b) (hblt : b < a n)
    (hPb : Pn b ⊆ Pn (a n / q) ∪ {q}) :
    False := by
  set m := a n / q with hm
  have hbp_hits : ∀ i < n, 1 < Nat.gcd b (a i) := by
    intro i hin
    set g := Nat.gcd m (a i) with hgdef
    have hgm : 1 < g := by simpa [hgdef] using hmprev i hin
    have hgb : g ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left m (a i)) hmd
    have hga : g ∣ a i := Nat.gcd_dvd_right m (a i)
    have hgg : g ∣ Nat.gcd b (a i) := Nat.dvd_gcd hgb hga
    have hgpos : 0 < Nat.gcd b (a i) := Nat.gcd_pos_of_pos_right b (Nat.zero_lt_of_lt (ha.1 i))
    exact (Nat.le_trans hgm (Nat.le_of_dvd hgpos hgg))
  obtain ⟨j, hj, hjb⟩ := between_is_earlier_term a ha n hadd.1 b hbA hblt hbp_hits
  have hmq : q * m = a n := by rw [← Nat.mul_div_cancel' hqd]
  have hmn0 : m ≠ 0 := by
    by_contra h
    have heq : a n = 0 := by simpa [h, Nat.mul_zero] using hmq.symm
    omega
  have hPan : P a n = Pn m ∪ {q} := by
    have hPqm : Pn (q * m) = Pn q ∪ Pn m := by
      simpa [Pn] using Nat.primeFactors_mul hq.pos.ne' hmn0
    have hPq : Pn q = {q} := by simpa [Pn] using hq.primeFactors
    have h1 : Pn (a n) = Pn m ∪ {q} := by
      calc Pn (a n) = Pn (q * m) := by rw [hmq.symm]
        _ = Pn q ∪ Pn m := hPqm
        _ = {q} ∪ Pn m := by rw [hPq]
        _ = Pn m ∪ {q} := Finset.union_comm _ _
    simpa [P] using h1
  have hPj : P a j = Pn b := by simpa [P, hjb.symm] using rfl
  have hsub : P a j ⊆ P a n := by
    rw [hPj, hPan]
    exact hPb
  exact (hadd.2 j hj) hsub

/-- `(B)`: at every change stage `j < n`, every prime divisor of `a j` is
    at most `a 0`. -/
theorem B_all (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) :
    ∀ j, added a j → j < n → ∀ q, q.Prime → q ∣ a j → q ≤ a 0 := by
  induction n with
  | zero =>
    intro j haddj hjlt q _ _
    omega
  | succ k ih =>
    intro j haddj hjlt q hp hqd
    by_cases hjlt' : j < k
    · exact ih j haddj hjlt' q hp hqd
    · have hjk : j = k := by omega
      rw [hjk] at haddj hqd hjlt
      by_contra hqle
      have hqb : a 0 < q := Nat.not_le.mp hqle
      set m := a k / q with hm
      have hmq : q * m = a k := by rw [← Nat.mul_div_cancel' hqd]
      have hm0 : m ≠ 0 := by
        by_contra h
        have heq : a k = 0 := by simpa [h, Nat.mul_zero] using hmq.symm
        have hpos : 0 < a k := Nat.zero_lt_of_lt (ha.1 k)
        rw [heq] at hpos
        exact (Nat.lt_irrefl 0) hpos
      have hmprev : ∀ i < k, 1 < Nat.gcd m (a i) :=
        m_hits_prev a ha k haddj q hp hqb hqd ih
      by_cases hm1 : m = 1
      · -- a k = q, a prime: it shares gcd q > 1 with a 0, so q | a 0 ≤ ...
        have hqak : a k = q := by
          rw [hm1] at hmq
          simpa [Nat.mul_one] using hmq.symm
        have hg0 : 1 < Nat.gcd q (a 0) := by
          have hsub1 : k - 1 + 1 = k := Nat.sub_add_cancel haddj.1
          simpa [hqak, hsub1] using (ha.2 (k - 1)).2.1 0 (Nat.zero_le (k - 1))
        have hgq : Nat.gcd q (a 0) = q := by
          have hdvd : Nat.gcd q (a 0) ∣ q := Nat.gcd_dvd_left q (a 0)
          exact Or.resolve_left (hp.eq_one_or_self_of_dvd (Nat.gcd q (a 0)) hdvd) (Nat.ne_of_gt hg0)
        have hqA : q ∣ a 0 := by simpa [hgq] using Nat.gcd_dvd_right q (a 0)
        have hle : q ≤ a 0 := Nat.le_of_dvd (Nat.zero_lt_of_lt (ha.1 0)) hqA
        exact (Nat.lt_irrefl q) (Nat.lt_of_le_of_lt hle hqb)
      · -- m ≥ 2: pick a prime p | m and take b = m * p^F with F = (q - 1).log p.
        -- Then p^(F+1) ≥ q > a 0 and p^F ≤ q - 1, so a 0 < b < a k while b
        -- shares a prime with every earlier term; b is an earlier term whose
        -- prime set is contained in P(m) ∪ {q} = P(a k).
        have hm2 : 2 ≤ m := by
          by_contra h
          have hlt : m < 2 := by omega
          have hmn0 : 0 ≤ m := Nat.zero_le m
          by_cases hm0c : m = 0
          · exact hm0 hm0c
          · have hm1c : m = 1 := by omega
            exact hm1 hm1c
        have hm2pos : 0 < m := by omega
        obtain ⟨p, hp2, hpd⟩ := Nat.exists_prime_and_dvd hm1
        set F := Nat.log p (q - 1) with hFdef
        set b := m * p ^ F with hbdef
        have hFnz : q - 1 ≠ 0 := by
          by_contra h
          have hq2 : 2 ≤ q := hp.two_le
          omega
        have hFle : p ^ F ≤ q - 1 := by
          simpa [hFdef] using Nat.pow_log_le_self p hFnz
        have hFpl : q ≤ p ^ (F + 1) := by
          by_contra h
          have hlt : p ^ (F + 1) < q := by omega
          have hlt2 : p ^ (F + 1) ≤ q - 1 := by omega
          have hFle1 : F + 1 ≤ Nat.log p (q - 1) := Nat.le_log_of_pow_le hp2.one_lt hlt2
          rw [hFdef] at hFle1
          omega
        have hbA : a 0 < b := by
          by_contra h
          have hbA' : b ≤ a 0 := by omega
          have hbp' : b * p ≤ a 0 * p := Nat.mul_le_mul_right p hbA'
          have hmA' : a 0 * p < m * q := by
            calc a 0 * p < q * p := mul_lt_mul_of_pos_right hqb hp2.pos
              _ = p * q := by rw [Nat.mul_comm]
              _ ≤ m * q := Nat.mul_le_mul_right q (Nat.le_of_dvd hm2pos hpd)
          have hmqb : m * q ≤ b * p := by
            rw [hbdef]
            calc m * q ≤ m * p ^ (F + 1) := Nat.mul_le_mul_left m hFpl
              _ = m * p ^ F * p := by rw [Nat.pow_succ, Nat.mul_assoc]
          exact (Nat.lt_irrefl (b * p)) (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hbp' hmA') hmqb)
        have hblt : b < a k := by
          calc b = m * p ^ F := hbdef
            _ ≤ m * (q - 1) := Nat.mul_le_mul_left m hFle
            _ < m * q := by
              have hq1 : q - 1 < q := by
                have hq2 : 2 ≤ q := hp.two_le
                omega
              exact Nat.mul_lt_mul_of_pos_left hq1 hm2pos
            _ = a k := by rw [hmq.symm, Nat.mul_comm]
        have hPb : Pn b ⊆ Pn m ∪ {q} := by
          rw [hbdef]
          have h1 : Pn (m * p ^ F) = Pn m ∪ Pn (p ^ F) := by
            simpa [Pn] using
              Nat.primeFactors_mul hm0 (Nat.ne_of_gt (Nat.pow_pos_iff.mpr (Or.inl hp2.pos)))
          rw [h1]
          intro x hx
          obtain (hpm | hpp) := Finset.mem_union.mp hx
          · exact Finset.mem_union.mpr (Or.inl hpm)
          · by_cases hF0 : F = 0
            · rw [hF0, Nat.pow_zero] at hpp
              have hP1 : Pn 1 = ∅ := by simpa [Pn] using Nat.primeFactors_one
              rw [hP1] at hpp
              exfalso
              exact (Finset.notMem_empty x) hpp
            · have h2 : Pn (p ^ F) = {p} := by simpa [Pn] using Nat.primeFactors_prime_pow hF0 hp2
              rw [h2] at hpp
              have hxp : x = p := by simpa using hpp
              have hpPm : p ∈ Pn m := (Nat.mem_primeFactors).mpr ⟨hp2, hpd, hm0⟩
              exact Finset.mem_union.mpr (Or.inl (by simpa [hxp] using hpPm))
        have hmd : a k / q ∣ b := by
          rw [← hm]
          simpa [hbdef] using Nat.dvd_mul_right m (p ^ F)
        exact b_between_contradicts a ha k haddj q hp hqb hqd hmprev b hmd hbA hblt hPb

/-- `L a` is positive. -/
theorem L_pos (a : ℕ → ℕ) : 0 < L a := by
  rw [L, U_fin]
  apply Finset.prod_pos
  intro M hM
  apply Finset.prod_pos
  intro p hp
  have hMsub : M ⊆ S a := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hpS : p ∈ S a := hMsub hp
  have hpPr : p.Prime := by
    rw [S] at hpS
    exact (Finset.mem_filter.mp hpS).2
  exact Nat.zero_lt_of_lt (Nat.Prime.one_lt hpPr)

/-- Every member of the family `F a n` is a subset of `S a`: at stage `n` the
    family only knows about primes `≤ a 0`. -/
theorem F_in_powerset (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (n : ℕ) :
    F a n ⊆ Finset.powerset (S a) := by
  intro M hM
  obtain ⟨j, hjn, hjeq, hj0⟩ := F_desc a n M hM
  have hPsub : P a j ⊆ S a := by
    intro p hp
    have hpP : p ∈ P a j := by simpa [hjeq] using hp
    have hpd : p ∣ a j := Nat.dvd_of_mem_primeFactors hpP
    have hpPr : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hple : p ≤ a 0 := by
      by_cases hjj0 : j = 0
      · exact Nat.le_of_dvd (Nat.zero_lt_of_lt (ha.1 0)) (by simpa [hjj0] using hpd)
      · exact B_all a ha (j + 1) j (hj0.resolve_left hjj0) (by omega) p hpPr hpd
    rw [S]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpPr⟩
  simpa [hjeq] using hPsub

/-- `U a` and `U_fin a` are the same collection. -/
theorem U_mem_U_fin (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (M : Finset ℕ) :
    M ∈ U a ↔ M ∈ U_fin a := by
  constructor
  · intro hM
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hM
    rw [U_fin]
    exact Finset.mem_filter.mpr ⟨F_in_powerset a ha n hn, hM⟩
  · intro hM
    exact (Finset.mem_filter.mp hM).2

/-- A member of `U a` is the prime set of a term, hence nonempty. -/
theorem U_mem_nonempty (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (M : Finset ℕ) (hM : M ∈ U a) :
    M.Nonempty := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hM
  have hMpool : M ∈ pool a n := (Finset.mem_filter.mp hn).1
  rw [pool] at hMpool
  obtain ⟨k, hk, hMk⟩ := Finset.mem_image.mp hMpool
  have hMnon : (P a k).Nonempty := by
    rw [P]
    exact (Nat.nonempty_primeFactors).mpr (ha.1 k)
  simpa [hMk] using hMnon

/-- `R a ⊆ Finset.range (L a)`. -/
theorem R_subset_range (a : ℕ → ℕ) : R a ⊆ Finset.range (L a) := by
  rw [R]
  intro r hr
  exact (Finset.mem_filter.mp hr).1

/-- `R a` is nonempty (`0 ∈ R a`). -/
theorem R_nonempty (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) : (R a).Nonempty := by
  rw [R]
  refine ⟨0, ?_⟩
  refine (Finset.mem_filter).mpr ⟨Finset.mem_range.mpr (L_pos a), ?_⟩
  intro M hM
  obtain ⟨p, hpM⟩ := U_mem_nonempty a ha M (Finset.mem_filter.mp hM).2
  exact ⟨p, hpM, Nat.dvd_zero p⟩

/-- If `p` is a prime member of `M ∈ U_fin a`, then `p ∣ L a`. -/
theorem L_dvd_of_Ufin (a : ℕ → ℕ) (M : Finset ℕ) (hM : M ∈ U_fin a) (p : ℕ) (hp : p ∈ M) :
    p ∣ L a := by
  rw [L]
  have h1 : p ∣ M.prod id := by
    rw [← Finset.insert_erase hp, Finset.prod_insert (Finset.notMem_erase p M)]
    exact Nat.dvd_mul_right p _
  have h2 : p ∣ (U_fin a).prod (fun M' => M'.prod id) := by
    rw [← Finset.insert_erase hM, Finset.prod_insert (Finset.notMem_erase M (U_fin a))]
    exact Nat.dvd_mul_right_of_dvd h1 _
  exact h2

/-- If `p ∣ L a`, then `p ∣ b ↔ p ∣ b % L a`. -/
theorem mod_dvd_iff_dvd (a : ℕ → ℕ) (M : Finset ℕ) (hM : M ∈ U_fin a) (p : ℕ) (hp : p ∈ M) (b : ℕ) :
    p ∣ b ↔ p ∣ b % L a := by
  have hpL : p ∣ L a := L_dvd_of_Ufin a M hM p hp
  have hpdq : p ∣ (b / L a) * L a := Nat.dvd_mul_left_of_dvd hpL (b / L a)
  constructor
  · intro h
    have hmod : b % L a = b - (b / L a) * L a := by
      have h : b = b % L a + (b / L a) * L a := (Nat.mod_add_div' b (L a)).symm
      rw [Nat.sub_eq_of_eq_add h]
    rw [hmod]
    exact Nat.dvd_sub h hpdq
  · intro h
    rw [← Nat.mod_add_div' b (L a)]
    exact Nat.dvd_add h hpdq

/-- Each family `F a n` contains a member contained in `P a n`. -/
theorem pool_top_has_min (a : ℕ → ℕ) (n : ℕ) : ∃ M ∈ F a n, M ⊆ P a n := by
  set T := (pool a n).filter (fun X => X ⊆ P a n) with hTdef
  have hTnon : T.Nonempty := by
    have hPn : P a n ∈ pool a n := by
      rw [pool]
      exact (Finset.mem_image_of_mem (fun i => P a i) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    have hPnT : P a n ∈ T := Finset.mem_filter.mpr ⟨hPn, Finset.Subset.refl _⟩
    exact ⟨P a n, hPnT⟩
  set C := T.image (fun X => X.card) with hCdef
  have hCnon : C.Nonempty := Finset.image_nonempty.mpr hTnon
  set k := C.min' hCnon with hkdef
  have hkle : ∀ c ∈ C, k ≤ c := fun c hc => Finset.min'_le C c hc
  have hkin : k ∈ C := Finset.min'_mem C hCnon
  obtain ⟨M, hM, hTeq⟩ := by
    rw [hCdef] at hkin
    exact Finset.mem_image.mp hkin
  have hMcard : ∀ X ∈ T, M.card ≤ X.card := by
    intro X hX
    rw [hTeq]
    exact hkle (X.card) (Finset.mem_image_of_mem (fun X => X.card) hX)
  have hMf : M ∈ (pool a n).filter (fun X => X ⊆ P a n) := by simpa [hTdef] using hM
  have hMsub : M ⊆ P a n := (Finset.mem_filter.mp hMf).2
  have hMinF : M ∈ F a n := by
    have hMpool : M ∈ pool a n := (Finset.mem_filter.mp hMf).1
    refine Finset.mem_filter.mpr ⟨hMpool, ?_⟩
    intro X hX hsub
    have hXinT : X ∈ T := by
      rw [hTdef]
      exact Finset.mem_filter.mpr ⟨hX, Finset.Subset.trans hsub.1 hMsub⟩
    have hlt : X.card < M.card := Finset.card_lt_card hsub
    have hle : M.card ≤ X.card := hMcard X hXinT
    omega
  exact ⟨M, hMinF, hMsub⟩

/-- For `b > 1`, `b` hits every term iff `b` hits every member of `U a`. -/
theorem admissible_iff_U (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a) (b : ℕ) (hb : 1 < b) :
    (∀ i, 1 < Nat.gcd b (a i)) ↔ (∀ M ∈ U a, ∃ p ∈ M, p ∣ b) := by
  constructor
  · intro hadm
    intro M hM
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hM
    obtain ⟨j, hjn, hjeq, hj0⟩ := F_desc a n M hn
    obtain ⟨p, hp⟩ := (gcd_int b (a j) hb (ha.1 j)).mp (hadm j)
    rw [Finset.mem_inter] at hp
    have hjeq' : Pn (a j) = M := by simpa [P] using hjeq
    exact ⟨p, by simpa [hjeq'] using hp.2, Nat.dvd_of_mem_primeFactors hp.1⟩
  · intro hU
    intro i
    obtain ⟨M, hMF, hMsub⟩ := pool_top_has_min a i
    obtain ⟨p, hpM, hpdb⟩ := hU M (Set.mem_iUnion.mpr ⟨i, hMF⟩)
    have hpMsub : p ∈ P a i := hMsub hpM
    have hpai : p ∣ a i := Nat.dvd_of_mem_primeFactors hpMsub
    have hpg : p ∣ Nat.gcd b (a i) := Nat.dvd_gcd hpdb hpai
    have hp2 : 1 < p := (Nat.prime_of_mem_primeFactors hpMsub).one_lt
    have hpos : 0 < Nat.gcd b (a i) := Nat.gcd_pos_of_pos_right b (Nat.zero_lt_of_lt (ha.1 i))
    have hge : p ≤ Nat.gcd b (a i) := Nat.le_of_dvd hpos hpg
    omega

end Submission.Obl.p6__admissible_periodic

open Submission.Obl.p6__admissible_periodic

theorem Submission.p6.admissible_periodic : ∀ (a : ℕ → ℕ) (ha : IMO2026P6.IsValidSeq a), ∃ L : ℕ, 0 < L ∧ ∃ R : Finset ℕ, R ⊆ Finset.range L ∧ R.Nonempty ∧ ∀ b, 2 ≤ b → ((∀ i, 1 < Nat.gcd b (a i)) ↔ b % L ∈ R) := by
  intro a ha
  use L a, L_pos a
  use R a
  refine ⟨R_subset_range a, R_nonempty a ha, ?_⟩
  intro b hb
  constructor
  · intro hadm
    have hb2 : 1 < b := by omega
    rw [R]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b (L_pos a)), ?_⟩
    intro M hM
    have hMU : M ∈ U a := (Finset.mem_filter.mp hM).2
    obtain ⟨p, hpM, hpdb⟩ := (admissible_iff_U a ha b hb2).mp hadm M hMU
    exact ⟨p, hpM, (mod_dvd_iff_dvd a M hM p hpM b).mp hpdb⟩
  · intro hR
    have hR' : b % L a ∈ R a := hR
    have hcond : ∀ M ∈ U_fin a, ∃ p ∈ M, p ∣ b % L a := by
      rw [R] at hR'
      exact (Finset.mem_filter.mp hR').2
    intro i
    obtain ⟨M, hMF, hMsub⟩ := pool_top_has_min a i
    have hMfin : M ∈ U_fin a := (U_mem_U_fin a ha M).mp (Set.mem_iUnion.mpr ⟨i, hMF⟩)
    obtain ⟨p, hpM, hpdm⟩ := hcond M hMfin
    have hpb : p ∣ b := (mod_dvd_iff_dvd a M hMfin p hpM b).mpr hpdm
    have hpMsub : p ∈ P a i := hMsub hpM
    have hpai : p ∣ a i := Nat.dvd_of_mem_primeFactors hpMsub
    have hpg : p ∣ Nat.gcd b (a i) := Nat.dvd_gcd hpb hpai
    have hp2 : 1 < p := (Nat.prime_of_mem_primeFactors hpMsub).one_lt
    have hpos : 0 < Nat.gcd b (a i) := Nat.gcd_pos_of_pos_right b (Nat.zero_lt_of_lt (ha.1 i))
    have hge : p ≤ Nat.gcd b (a i) := Nat.le_of_dvd hpos hpg
    omega
