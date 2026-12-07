import Mathlib
import ChallengeDeps
import Submission.Helpers

open Polynomial

namespace Submission.Obl.Root

/-- If two products of linear factors `X + a i` agree, where both `a` and `b` are
nondecreasing, then `a = b`. -/
theorem prod_X_add_C_inj {n : ℕ} (a b : Fin n → ℕ)
    (ha : Monotone a) (hb : Monotone b)
    (h : ∏ i : Fin n, (X + C (a i : ℤ)) = ∏ i : Fin n, (X + C (b i : ℤ))) :
    a = b := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have hmem : ∃ i : Fin (n + 1), a i = b 0 := by
      have h0 : (∏ i : Fin (n + 1), (X + C (a i : ℤ))).eval (-(b 0 : ℤ)) = 0 := by
        rw [h, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
      rw [Polynomial.eval_prod] at h0
      have h0' : ∏ i : Fin (n + 1), ((a i : ℤ) - b 0) = 0 := by
        simpa [neg_add_eq_sub] using h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0'
      exact ⟨i, by omega⟩
    obtain ⟨i, hi⟩ := hmem
    have ha0 : a 0 ≤ b 0 := by
      calc a 0 ≤ a i := ha (Fin.zero_le i)
        _ = b 0 := hi
    have hmem' : ∃ j : Fin (n + 1), b j = a 0 := by
      have h0 : (∏ i : Fin (n + 1), (X + C (b i : ℤ))).eval (-(a 0 : ℤ)) = 0 := by
        rw [← h, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
      rw [Polynomial.eval_prod] at h0
      have h0' : ∏ i : Fin (n + 1), ((b i : ℤ) - a 0) = 0 := by
        simpa [neg_add_eq_sub] using h0
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0'
      exact ⟨j, by omega⟩
    obtain ⟨j, hj⟩ := hmem'
    have hb0 : b 0 ≤ a 0 := by
      calc b 0 ≤ b j := hb (Fin.zero_le j)
        _ = a 0 := hj
    have h00 : a 0 = b 0 := le_antisymm ha0 hb0
    have htail : ∏ i : Fin n, (X + C (a i.succ : ℤ)) = ∏ i : Fin n, (X + C (b i.succ : ℤ)) := by
      have h' := h
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ] at h'
      rw [h00] at h'
      exact mul_left_cancel₀ (Polynomial.X_add_C_ne_zero (b 0 : ℤ)) h'
    have ha' : Monotone fun i : Fin n => a i.succ := by
      intro i j hij
      exact ha (by simpa [Fin.val_succ] using hij)
    have hb' : Monotone fun i : Fin n => b i.succ := by
      intro i j hij
      exact hb (by simpa [Fin.val_succ] using hij)
    have hih := ih (fun i => a i.succ) (fun i => b i.succ) ha' hb' htail
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h00
    · intro j
      exact congrFun hih j

/-- A monotone sequence of naturals that is bounded above is eventually constant. -/
lemma eventually_const_of_monotone_bounded {f : ℕ → ℕ} (hmono : Monotone f)
    (hbd : ∃ B, ∀ n, f n ≤ B) : ∃ N c, ∀ n, N ≤ n → f n = c := by
  obtain ⟨B, hB⟩ := hbd
  let g : ℕ → ℕ := fun n => B - f n
  have hg : Antitone g := fun a b hab => Nat.sub_le_sub_left (hmono hab) B
  have hne : (g '' Set.univ).Nonempty := ⟨g 0, 0, Set.mem_univ _, rfl⟩
  obtain ⟨N, -, hN⟩ :=
    (Set.mem_image g Set.univ (sInf (g '' Set.univ))).mp (Nat.sInf_mem hne)
  refine ⟨N, f N, fun n hn => ?_⟩
  have h2 : sInf (g '' Set.univ) ≤ g n := Nat.sInf_le ⟨n, Set.mem_univ _, rfl⟩
  have hgn : g n = g N := by
    rw [← hN] at h2
    exact le_antisymm (hg hn) h2
  have h1' : f n = B - g n := (Nat.sub_sub_self (hB n)).symm
  have h2' : f N = B - g N := (Nat.sub_sub_self (hB N)).symm
  rw [h1', h2', hgn]


/-- Sum of the (nonnegative) lower coefficients of `P`. -/
noncomputable def coefSum (P : ℤ[X]) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (P.coeff i).toNat

/-- The monic polynomial with roots at `-r i`. -/
noncomputable def Qpoly (k : ℕ) (r : Fin k → ℕ) : ℤ[X] :=
  ∏ i : Fin k, (X + C (r i : ℤ))

lemma Qpoly_eval {k : ℕ} (r : Fin k → ℕ) (x : ℤ) :
    (Qpoly k r).eval x = ∏ i : Fin k, (x + (r i : ℤ)) := by
  rw [Qpoly, Polynomial.eval_prod]
  simp

/-- The local pattern: differences of the following `k` terms from `A n`. -/
def lpat (A : ℕ → ℕ) (k : ℕ) (n : ℕ) (i : Fin k) : ℕ :=
  A (n + (i : ℕ) + 1) - A n


/-- Coefficients of a product of polynomials with nonnegative coefficients are nonnegative. -/
lemma coeff_mul_nonneg {p q : ℤ[X]} (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n) :
    ∀ n, 0 ≤ (p * q).coeff n := by
  intro n
  rw [Polynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro x hx
  exact mul_nonneg (hp x.1) (hq x.2)

lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (hf : ∀ i ∈ s, ∀ n, 0 ≤ (f i).coeff n) :
    ∀ n, 0 ≤ (∏ i ∈ s, f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => intro n; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    exact coeff_mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

section Main

variable {k : ℕ} {P : ℤ[X]} {A : ℕ → ℕ}

variable (hk : 2 ≤ k) (hPmonic : P.Monic) (hPdeg : P.degree = k)
  (hPcoeff : ∀ n, n ≤ k → 0 ≤ P.coeff n) (hApos : ∀ n, 1 ≤ A n)
  (hrec : ∀ n, P.eval (A n : ℤ) = ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ))

include hk hPmonic hPdeg hPcoeff hApos hrec

lemma natDegree_eq : P.natDegree = k := by
  rw [← Polynomial.degree_eq_iff_natDegree_eq]
  · exact hPdeg
  · rintro rfl
    simp at hPdeg

lemma coeff_k : P.coeff k = 1 := by
  rw [← natDegree_eq hk hPmonic hPdeg hPcoeff hApos hrec]
  exact hPmonic.coeff_natDegree

lemma coeff_eq_zero_of_lt {i : ℕ} (hi : k < i) : P.coeff i = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_eq hk hPmonic hPdeg hPcoeff hApos hrec]; exact hi)

lemma coeff_nonneg (i : ℕ) : 0 ≤ P.coeff i := by
  by_cases hi : i ≤ k
  · exact hPcoeff i hi
  · rw [coeff_eq_zero_of_lt hk hPmonic hPdeg hPcoeff hApos hrec (by omega)]

lemma eval_eq (x : ℤ) :
    P.eval x = x ^ k + ∑ i ∈ Finset.range k, P.coeff i * x ^ i := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  rw [show P.natDegree = k from natDegree_eq hk hPmonic hPdeg hPcoeff hApos hrec]
  rw [coeff_k hk hPmonic hPdeg hPcoeff hApos hrec]
  ring

lemma eval_lt_eval {x y : ℤ} (hx : 0 < x) (hxy : x < y) : P.eval x < P.eval y := by
  have hx0 : (0:ℤ) ≤ x := le_of_lt hx
  have hsum : 0 ≤ ∑ i ∈ Finset.range k, P.coeff i * (y ^ i - x ^ i) := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg (coeff_nonneg hk hPmonic hPdeg hPcoeff hApos hrec i)
    exact sub_nonneg.mpr (pow_le_pow_left₀ hx0 (le_of_lt hxy) i)
  have hsum_eq : (∑ i ∈ Finset.range k, P.coeff i * y ^ i) -
      (∑ i ∈ Finset.range k, P.coeff i * x ^ i) =
      ∑ i ∈ Finset.range k, P.coeff i * (y ^ i - x ^ i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hpow : 0 < y ^ k - x ^ k := by
    have hlt : x ^ k < y ^ k := pow_lt_pow_left₀ hxy hx0 (by omega)
    omega
  have heq : P.eval y - P.eval x = (y ^ k - x ^ k) +
      ∑ i ∈ Finset.range k, P.coeff i * (y ^ i - x ^ i) := by
    have h2 : P.eval y - P.eval x = (y ^ k - x ^ k) +
        ((∑ i ∈ Finset.range k, P.coeff i * y ^ i) -
         (∑ i ∈ Finset.range k, P.coeff i * x ^ i)) := by
      rw [eval_eq hk hPmonic hPdeg hPcoeff hApos hrec,
          eval_eq hk hPmonic hPdeg hPcoeff hApos hrec]
      ring
    rw [h2, hsum_eq]
  linarith

/-- One-step backward propagation of a tail minimum. -/
lemma tail_min_step {N t : ℕ} (hNt : N < t)
    (hmin : ∀ j, N ≤ j → A t ≤ A j) : A (t - 1) = A t := by
  have ht : 1 ≤ t := by omega
  have ht' : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hle : A t ≤ A (t - 1) := hmin (t - 1) (by omega)
  have hprod : ∏ i ∈ Finset.range k, (A (t - 1 + i + 1) : ℤ) ≤
      ∏ i ∈ Finset.range k, (A (t + i + 1) : ℤ) := by
    have hk' : k = (k - 1) + 1 := by omega
    have hleft : ∏ i ∈ Finset.range k, (A (t - 1 + i + 1) : ℤ) =
        (∏ i ∈ Finset.range (k - 1), (A (t - 1 + (i + 1) + 1) : ℤ)) *
          (A (t - 1 + 0 + 1) : ℤ) := by
      conv_lhs => rw [hk']
      rw [Finset.prod_range_succ']
    have hright : ∏ i ∈ Finset.range k, (A (t + i + 1) : ℤ) =
        (∏ i ∈ Finset.range (k - 1), (A (t + i + 1) : ℤ)) *
          (A (t + (k - 1) + 1) : ℤ) := by
      conv_lhs => rw [hk']
      rw [Finset.prod_range_succ]
    have hmid : (∏ i ∈ Finset.range (k - 1), (A (t - 1 + (i + 1) + 1) : ℤ)) =
        (∏ i ∈ Finset.range (k - 1), (A (t + i + 1) : ℤ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact congrArg (fun n => (A n : ℤ)) (by omega)
    rw [hleft, hright, hmid]
    simp only [ht']
    have hC : (0:ℤ) ≤ ∏ i ∈ Finset.range (k - 1), (A (t + i + 1) : ℤ) := by
      apply Finset.prod_nonneg
      intro i hi
      exact_mod_cast Nat.zero_le (A (t + i + 1))
    have hAt : (A t : ℤ) ≤ (A (t + (k - 1) + 1) : ℤ) := by
      exact_mod_cast hmin (t + (k - 1) + 1) (by omega)
    exact mul_le_mul_of_nonneg_left hAt hC
  have hPle : P.eval (A (t - 1) : ℤ) ≤ P.eval (A t : ℤ) := by
    rw [hrec (t - 1), hrec t]
    exact hprod
  have hAle : A (t - 1) ≤ A t := by
    by_contra hcon
    push Not at hcon
    have hxpos : (0:ℤ) < (A t : ℤ) := by
      have h1 := hApos t
      omega
    have hlt : P.eval (A t : ℤ) < P.eval (A (t - 1) : ℤ) :=
      eval_lt_eval hk hPmonic hPdeg hPcoeff hApos hrec hxpos (by exact_mod_cast hcon)
    linarith
  exact le_antisymm hAle hle


/-- Iterating the one-step propagation: the first element of a shifted sequence equals
any tail minimum. -/
lemma tail_min_eq {N t : ℕ} (hNt : N ≤ t)
    (hmin : ∀ j, N ≤ j → A t ≤ A j) : A N = A t := by
  induction t, hNt using Nat.le_induction with
  | base => rfl
  | succ t hNt ih =>
    have hstep : A t = A (t + 1) :=
      tail_min_step hk hPmonic hPdeg hPcoeff hApos hrec (by omega) hmin
    have hmin' : ∀ j, N ≤ j → A t ≤ A j := by
      intro j hj
      rw [hstep]
      exact hmin j hj
    rw [← hstep]
    exact ih hmin'

/-- Every tail of `A` attains its minimum. -/
lemma exists_tail_min (N : ℕ) : ∃ t, N ≤ t ∧ ∀ j, N ≤ j → A t ≤ A j := by
  have hne : (A '' {j : ℕ | N ≤ j}).Nonempty :=
    ⟨A N, ⟨N, by simp, rfl⟩⟩
  obtain ⟨t, htN, ht⟩ := (Set.mem_image A {j : ℕ | N ≤ j} (sInf (A '' {j : ℕ | N ≤ j}))).mp (Nat.sInf_mem hne)
  exact ⟨t, htN, fun j hj => by rw [ht]; exact Nat.sInf_le ⟨j, hj, rfl⟩⟩

/-- The sequence `A` is nondecreasing. -/
lemma monotone_A : Monotone A := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨t, htN, htmin⟩ := exists_tail_min hk hPmonic hPdeg hPcoeff hApos hrec n
  obtain ⟨s, hsN, hsmin⟩ := exists_tail_min hk hPmonic hPdeg hPcoeff hApos hrec (n + 1)
  have h1 : A n = A t := tail_min_eq hk hPmonic hPdeg hPcoeff hApos hrec htN htmin
  have h2 : A (n + 1) = A s := tail_min_eq hk hPmonic hPdeg hPcoeff hApos hrec hsN hsmin
  rw [h1, h2]
  exact htmin s (le_trans (Nat.le_succ n) hsN)


/-- Bounded case: if `A` is bounded above, it is constant. -/
lemma bounded_const (hbd : ∃ B, ∀ n, A n ≤ B) : ∃ c, ∀ n, A n = c := by
  obtain ⟨N, c, hNc⟩ :=
    eventually_const_of_monotone_bounded
      (monotone_A hk hPmonic hPdeg hPcoeff hApos hrec) hbd
  -- P(c) = c^k because the recurrence at a far index involves only c's.
  have hcpos : (0:ℤ) < (c:ℤ) := by
    have := hApos N
    rw [hNc N le_rfl] at this
    omega
  have hPc : P.eval (c : ℤ) = (c : ℤ) ^ k := by
    have h1 := hrec N
    rw [show A N = c from hNc N le_rfl] at h1
    have hprod : ∏ i ∈ Finset.range k, (A (N + i + 1) : ℤ) = (c : ℤ) ^ k := by
      calc ∏ i ∈ Finset.range k, (A (N + i + 1) : ℤ)
          = ∏ i ∈ Finset.range k, (c : ℤ) := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [hNc (N + i + 1) (by omega)]
        _ = (c : ℤ) ^ k := by simp
    rw [hprod] at h1
    exact h1
  -- Hence all lower coefficients vanish and P = X^k.
  have hsum0 : ∑ i ∈ Finset.range k, P.coeff i * (c : ℤ) ^ i = 0 := by
    have h := eval_eq hk hPmonic hPdeg hPcoeff hApos hrec (c : ℤ)
    rw [hPc] at h
    linarith
  have hcoeff0 : ∀ i, i < k → P.coeff i = 0 := by
    intro i hi
    have hmem : i ∈ Finset.range k := Finset.mem_range.mpr hi
    have hterm : P.coeff i * (c : ℤ) ^ i = 0 := by
      have h := Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (coeff_nonneg hk hPmonic hPdeg hPcoeff hApos hrec j)
          (pow_nonneg (le_of_lt hcpos) j)) |>.mp hsum0
      exact h i hmem
    have hcpos' : (0:ℤ) < (c : ℤ) ^ i := pow_pos hcpos i
    rcases mul_eq_zero.mp hterm with h | h
    · exact h
    · exact absurd h (ne_of_gt hcpos')
  have hPpow : ∀ x : ℤ, P.eval x = x ^ k := by
    intro x
    rw [eval_eq hk hPmonic hPdeg hPcoeff hApos hrec]
    have hzero : ∑ i ∈ Finset.range k, P.coeff i * x ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hcoeff0 i (Finset.mem_range.mp hi), zero_mul]
    rw [hzero, add_zero]
  -- Therefore consecutive values are equal.
  have hstep : ∀ n, A (n + 1) = A n := by
    intro n
    have h1 : P.eval (A n : ℤ) = ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ) := hrec n
    rw [hPpow (A n : ℤ)] at h1
    have hle : A n ≤ A (n + 1) := monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (Nat.le_succ n)
    by_contra hne
    have hlt : A n < A (n + 1) := lt_of_le_of_ne hle (fun h => hne h.symm)
    -- peel the first factor
    have hk' : k = (k - 1) + 1 := by omega
    have hpeel : ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ) =
        (∏ i ∈ Finset.range (k - 1), (A (n + (i + 1) + 1) : ℤ)) * (A (n + 1) : ℤ) := by
      conv_lhs => rw [hk']
      rw [Finset.prod_range_succ']
    rw [hpeel] at h1
    have hCge_nat : A n ^ (k - 1) ≤ ∏ i ∈ Finset.range (k - 1), A (n + (i + 1) + 1) := by
      have hconst : ∏ i ∈ Finset.range (k - 1), A n = A n ^ (k - 1) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [← hconst]
      apply Finset.prod_le_prod
      intro i hi
      exact monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega)
    have hCge : (A n : ℤ) ^ (k - 1) ≤ ∏ i ∈ Finset.range (k - 1), (A (n + (i + 1) + 1) : ℤ) := by
      exact_mod_cast hCge_nat
    have hxpos : (0:ℤ) < (A n : ℤ) ^ (k - 1) := by
      apply pow_pos
      have := hApos n
      omega
    have hlt2 : (A n : ℤ) ^ k < (∏ i ∈ Finset.range (k - 1), (A (n + (i + 1) + 1) : ℤ)) * (A (n + 1) : ℤ) := by
      have h1' : (A n : ℤ) ^ k = (A n : ℤ) ^ (k - 1) * (A n : ℤ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ]
      rw [h1']
      have hlt3 : (A n : ℤ) < (A (n + 1) : ℤ) := by exact_mod_cast hlt
      have hstrict : (A n : ℤ) ^ (k - 1) * (A n : ℤ) <
          (A n : ℤ) ^ (k - 1) * (A (n + 1) : ℤ) :=
        mul_lt_mul_of_pos_left hlt3 hxpos
      have hle2 : (A n : ℤ) ^ (k - 1) * (A (n + 1) : ℤ) ≤
          (∏ i ∈ Finset.range (k - 1), (A (n + (i + 1) + 1) : ℤ)) * (A (n + 1) : ℤ) := by
        apply mul_le_mul_of_nonneg_right hCge
        exact_mod_cast Nat.zero_le (A (n + 1))
      linarith
    rw [h1] at hlt2
    exact absurd hlt2 (lt_irrefl _)
  -- A is constant.
  refine ⟨A 0, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [hstep n, ih]


lemma coeffSum_cast : ((coefSum P k : ℕ) : ℤ) = ∑ i ∈ Finset.range k, P.coeff i := by
  rw [coefSum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Int.toNat_of_nonneg (coeff_nonneg hk hPmonic hPdeg hPcoeff hApos hrec i)).symm ▸ rfl

lemma eval_le (x : ℤ) (hx : 1 ≤ x) :
    P.eval x ≤ x ^ k + (coefSum P k : ℤ) * x ^ (k - 1) := by
  have hle : ∑ i ∈ Finset.range k, P.coeff i * x ^ i ≤
      ∑ i ∈ Finset.range k, P.coeff i * x ^ (k - 1) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi')
      (coeff_nonneg hk hPmonic hPdeg hPcoeff hApos hrec i)
  have hS : ∑ i ∈ Finset.range k, P.coeff i * x ^ (k - 1) =
      (coefSum P k : ℤ) * x ^ (k - 1) := by
    rw [← Finset.sum_mul, ← coeffSum_cast hk hPmonic hPdeg hPcoeff hApos hrec]
  rw [eval_eq hk hPmonic hPdeg hPcoeff hApos hrec]
  linarith

/-- Lower bound for the product of the next `k` terms. -/
lemma prod_ge (n : ℕ) :
    (A n : ℤ) ^ (k - 1) * (A (n + k) : ℤ) ≤
      ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ) := by
  have hk' : k = (k - 1) + 1 := by omega
  have hpeel : ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ) =
      (∏ i ∈ Finset.range (k - 1), (A (n + i + 1) : ℤ)) * (A (n + (k - 1) + 1) : ℤ) := by
    conv_lhs => rw [hk']
    rw [Finset.prod_range_succ]
  rw [hpeel]
  have hidx : n + (k - 1) + 1 = n + k := by omega
  rw [hidx]
  have hnat : A n ^ (k - 1) ≤ ∏ i ∈ Finset.range (k - 1), A (n + i + 1) := by
    have hconst : ∏ i ∈ Finset.range (k - 1), A n = A n ^ (k - 1) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [← hconst]
    apply Finset.prod_le_prod
    intro i hi
    exact monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega)
  have hnat' : A n ^ (k - 1) * A (n + k) ≤
      (∏ i ∈ Finset.range (k - 1), A (n + i + 1)) * A (n + k) :=
    Nat.mul_le_mul_right _ hnat
  exact_mod_cast hnat'

/-- The gaps are bounded: `A (n+k) ≤ A n + coefSum`. -/
lemma gap_bound (n : ℕ) : A (n + k) ≤ A n + coefSum P k := by
  have hx : (1:ℤ) ≤ (A n : ℤ) := by exact_mod_cast hApos n
  have hxpos : (0:ℤ) < (A n : ℤ) ^ (k - 1) := pow_pos (by omega) _
  have hlow := prod_ge hk hPmonic hPdeg hPcoeff hApos hrec n
  have hup : (∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ)) ≤
      (A n : ℤ) ^ k + (coefSum P k : ℤ) * (A n : ℤ) ^ (k - 1) := by
    have h := eval_le hk hPmonic hPdeg hPcoeff hApos hrec (A n : ℤ) hx
    rwa [hrec n] at h
  have hxk : (A n : ℤ) ^ k = (A n : ℤ) ^ (k - 1) * (A n : ℤ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  have hcomb : (A n : ℤ) ^ k + (coefSum P k : ℤ) * (A n : ℤ) ^ (k - 1) =
      (A n : ℤ) ^ (k - 1) * ((A n : ℤ) + (coefSum P k : ℤ)) := by
    rw [hxk]; ring
  have hfinal : (A n : ℤ) ^ (k - 1) * (A (n + k) : ℤ) ≤
      (A n : ℤ) ^ (k - 1) * ((A n : ℤ) + (coefSum P k : ℤ)) := by
    rw [← hcomb]
    exact le_trans hlow hup
  have hdiv : (A (n + k) : ℤ) ≤ (A n : ℤ) + (coefSum P k : ℤ) :=
    le_of_mul_le_mul_left hfinal hxpos
  exact_mod_cast hdiv

/-- Every one-step difference is at most `coefSum`. -/
lemma diff_le_coefSum (n : ℕ) : A (n + 1) ≤ A n + coefSum P k := by
  refine le_trans ?_ (gap_bound hk hPmonic hPdeg hPcoeff hApos hrec n)
  exact monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega)


lemma lpat_le (n : ℕ) (i : Fin k) :
    lpat A k n i ≤ coefSum P k := by
  have h1 : A (n + (i : ℕ) + 1) ≤ A (n + k) :=
    monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by have := i.2; omega)
  have h2 : A (n + k) ≤ A n + coefSum P k :=
    gap_bound hk hPmonic hPdeg hPcoeff hApos hrec n
  rw [lpat]
  omega

lemma lpat_mono (n : ℕ) : Monotone (lpat A k n) := by
  intro i j hij
  rw [lpat, lpat]
  apply Nat.sub_le_sub_right
  exact monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by have := hij; omega)

lemma hrec_fin (n : ℕ) :
    P.eval (A n : ℤ) = ∏ i : Fin k, (A (n + (i : ℕ) + 1) : ℤ) := by
  rw [hrec n, Finset.prod_range]

lemma pat_eval (n : ℕ) :
    P.eval (A n : ℤ) = ∏ i : Fin k, ((A n + lpat A k n i : ℕ) : ℤ) := by
  rw [hrec_fin hk hPmonic hPdeg hPcoeff hApos hrec n]
  apply Finset.prod_congr rfl
  intro i hi
  have hle : A n ≤ A (n + (i : ℕ) + 1) :=
    monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega)
  rw [lpat, Nat.add_sub_of_le hle]

/-- If `A` is unbounded, the image of an infinite set under `A` is infinite. -/
lemma image_infinite_of_unbounded (hunb : ∀ B, ∃ m, B < A m) {s : Set ℕ}
    (hs : s.Infinite) : (A '' s).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨m₀, hm₀⟩ := hunb B
  obtain ⟨m, hm_s, hm_gt⟩ := Set.Infinite.exists_gt hs m₀
  have h1 : A m ≤ B := hB ⟨m, hm_s, rfl⟩
  have h2 : A m₀ ≤ A m :=
    monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (le_of_lt hm_gt)
  omega


/-- The recurrence as evaluation of the explicit polynomial `Qpoly`. -/
lemma P_eq_Qpoly (p : Fin k → ℕ)
    (hinf : Set.Infinite {n : ℕ | ∀ i : Fin k, lpat A k n i = p i})
    (hunb : ∀ B, ∃ m, B < A m) :
    P = Qpoly k p := by
  apply Polynomial.eq_of_infinite_eval_eq
  have himgNat : (A '' {n : ℕ | ∀ i : Fin k, lpat A k n i = p i}).Infinite :=
    image_infinite_of_unbounded hk hPmonic hPdeg hPcoeff hApos hrec hunb hinf
  have hinjZ : Set.InjOn (fun y : ℕ => (y : ℤ))
      (A '' {n : ℕ | ∀ i : Fin k, lpat A k n i = p i}) := by
    intro a _ b _ hab
    exact Nat.cast_injective hab
  have himgZ : ((fun y : ℕ => (y : ℤ)) ''
      (A '' {n : ℕ | ∀ i : Fin k, lpat A k n i = p i})).Infinite :=
    Set.Infinite.image hinjZ himgNat
  apply Set.Infinite.mono _ himgZ
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨n, hn, rfl⟩ := hy
  show P.eval (A n : ℤ) = (Qpoly k p).eval (A n : ℤ)
  rw [pat_eval hk hPmonic hPdeg hPcoeff hApos hrec n, Qpoly_eval]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hn i]
  push_cast
  ring

/-- Eventually the local pattern is the fixed pattern `p`. -/
lemma eventually_lpat_eq (p : Fin k → ℕ)
    (hp_le : ∀ i, p i ≤ coefSum P k)
    (hmono_p : Monotone p)
    (hP : P = Qpoly k p)
    (hunb : ∀ B, ∃ m, B < A m) :
    ∃ N, ∀ n, N ≤ n → lpat A k n = p := by
  by_contra h
  push Not at h
  set Bad : Set ℕ := {n | lpat A k n ≠ p} with hBad_def
  have hBad : Bad.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro a
    obtain ⟨n, hn, hne⟩ := h (a + 1)
    exact ⟨n, hne, by omega⟩
  haveI : Infinite Bad := Set.infinite_coe_iff.mpr hBad
  let patF : ℕ → Fin k → Fin (coefSum P k + 1) :=
    fun n i => ⟨lpat A k n i, Nat.lt_succ_of_le (lpat_le hk hPmonic hPdeg hPcoeff hApos hrec n i)⟩
  let pF : Fin k → Fin (coefSum P k + 1) :=
    fun i => ⟨p i, Nat.lt_succ_of_le (hp_le i)⟩
  let f : Bad → (Fin k → Fin (coefSum P k + 1)) := fun n => patF n.1
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber f
  have hr' : (f ⁻¹' {r}).Infinite := Set.infinite_coe_iff.mp hr
  have hfiber : Set.Infinite {n : ℕ | n ∈ Bad ∧ patF n = r} := by
    have hinj : Set.InjOn (fun n : Bad => (n : ℕ)) (f ⁻¹' {r}) := by
      intro a _ b _ hab
      exact Subtype.ext hab
    have himg := Set.Infinite.image hinj hr'
    have hset : ((fun n : Bad => (n : ℕ)) '' (f ⁻¹' {r})) =
        {n : ℕ | n ∈ Bad ∧ patF n = r} := by
      ext n
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hm' : f m = r := hm
        exact ⟨m.2, by simpa [f] using hm'⟩
      · rintro ⟨hnBad, hnF⟩
        exact ⟨⟨n, hnBad⟩, by simpa [f] using hnF, rfl⟩
    rwa [hset] at himg
  let rval : Fin k → ℕ := fun i => (r i : ℕ)
  have hDne : Qpoly k rval - Qpoly k p ≠ 0 := by
    intro hD
    have hEq : Qpoly k rval = Qpoly k p := sub_eq_zero.mp hD
    obtain ⟨n, hnBad, hnF⟩ := hfiber.nonempty
    have hrn : ∀ i : Fin k, lpat A k n i = rval i := by
      intro i
      have h := congrFun hnF i
      exact congrArg Fin.val h
    have hrmono : Monotone rval := by
      have hfun : rval = lpat A k n := _root_.funext (fun i => (hrn i).symm)
      rw [hfun]
      exact lpat_mono hk hPmonic hPdeg hPcoeff hApos hrec n
    have heqfun : rval = p :=
      prod_X_add_C_inj rval p hrmono hmono_p (by simpa only [Qpoly] using hEq)
    have hpatp : lpat A k n = p := by
      funext i
      rw [hrn i, congrFun heqfun i]
    exact hnBad hpatp
  have hroots : Set.Infinite {x : ℤ | (Qpoly k rval - Qpoly k p).IsRoot x} := by
    have himgNat : (A '' {n : ℕ | n ∈ Bad ∧ patF n = r}).Infinite :=
      image_infinite_of_unbounded hk hPmonic hPdeg hPcoeff hApos hrec hunb hfiber
    have hinjZ : Set.InjOn (fun y : ℕ => (y : ℤ))
        (A '' {n : ℕ | n ∈ Bad ∧ patF n = r}) := by
      intro a _ b _ hab
      exact Nat.cast_injective hab
    have himgZ : ((fun y : ℕ => (y : ℤ)) ''
        (A '' {n : ℕ | n ∈ Bad ∧ patF n = r})).Infinite :=
      Set.Infinite.image hinjZ himgNat
    apply Set.Infinite.mono _ himgZ
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨n, hn, rfl⟩ := hy
    obtain ⟨hnBad, hnF⟩ := hn
    have hrn : ∀ i : Fin k, lpat A k n i = rval i := by
      intro i
      have h := congrFun hnF i
      exact congrArg Fin.val h
    show (Qpoly k rval - Qpoly k p).eval (A n : ℤ) = 0
    rw [Polynomial.eval_sub, Qpoly_eval, Qpoly_eval, sub_eq_zero]
    have h1 : P.eval (A n : ℤ) = ∏ i : Fin k, ((A n : ℤ) + ((p i : ℕ) : ℤ)) := by
      rw [hP, Qpoly_eval]
    have h2 : P.eval (A n : ℤ) = ∏ i : Fin k, ((A n : ℤ) + ((rval i : ℕ) : ℤ)) := by
      rw [pat_eval hk hPmonic hPdeg hPcoeff hApos hrec n]
      apply Finset.prod_congr rfl
      intro i hi
      rw [hrn i]
      push_cast
      ring
    rw [← h1, h2]
  exact hDne (Polynomial.eq_zero_of_infinite_isRoot _ hroots)


/-- The unbounded case: the sequence is an arithmetic progression. -/
lemma main_unbounded (hunb : ∀ B, ∃ m, B < A m) :
    ∃ a₀ d : ℕ, ∀ m : ℕ, A m = a₀ + d * m := by
  let patF : ℕ → Fin k → Fin (coefSum P k + 1) :=
    fun n i => ⟨lpat A k n i, Nat.lt_succ_of_le (lpat_le hk hPmonic hPdeg hPcoeff hApos hrec n i)⟩
  obtain ⟨pF, hpinf⟩ := Finite.exists_infinite_fiber patF
  have hpinf' : (patF ⁻¹' {pF}).Infinite := Set.infinite_coe_iff.mp hpinf
  let p : Fin k → ℕ := fun i => (pF i : ℕ)
  have hp_le : ∀ i, p i ≤ coefSum P k := fun i => Nat.lt_succ_iff.mp (pF i).2
  have hset : (patF ⁻¹' {pF}) = {n : ℕ | ∀ i : Fin k, lpat A k n i = p i} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h i
      have := congrFun h i
      exact congrArg Fin.val this
    · intro h
      funext i
      exact Fin.ext (h i)
  have hinf : Set.Infinite {n : ℕ | ∀ i : Fin k, lpat A k n i = p i} := by
    rw [← hset]
    exact hpinf'
  have hpmono : Monotone p := by
    obtain ⟨n, hn⟩ := hpinf'.nonempty
    have hpn : p = lpat A k n := by
      funext i
      have h := congrFun hn i
      exact (congrArg Fin.val h).symm
    rw [hpn]
    exact lpat_mono hk hPmonic hPdeg hPcoeff hApos hrec n
  have hP : P = Qpoly k p := P_eq_Qpoly hk hPmonic hPdeg hPcoeff hApos hrec p hinf hunb
  obtain ⟨N, hN⟩ := eventually_lpat_eq hk hPmonic hPdeg hPcoeff hApos hrec p hp_le hpmono hP hunb
  let d : ℕ := p ⟨0, by omega⟩
  have hbN : ∀ n, N ≤ n → A (n + 1) - A n = d := by
    intro n hn
    have h1 := hN n hn
    have h2 := congrFun h1 ⟨0, by omega⟩
    simpa [lpat, d] using h2
  have hgap_sum : ∀ j, A (N + j) = A N + j * d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : A (N + j + 1) = A (N + j) + d := by
        have h1 := hbN (N + j) (by omega)
        have h2 := monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega : N + j ≤ N + j + 1)
        omega
      have hidx : N + (j + 1) = N + j + 1 := by omega
      rw [hidx, hstep, ih]
      ring
  have hp_eq : ∀ i : Fin k, p i = ((i : ℕ) + 1) * d := by
    intro i
    have h1 : lpat A k N i = p i := congrFun (hN N le_rfl) i
    have h2 : lpat A k N i = A (N + (i : ℕ) + 1) - A N := rfl
    have h3 : A (N + ((i : ℕ) + 1)) = A N + ((i : ℕ) + 1) * d := hgap_sum ((i : ℕ) + 1)
    have hidx : N + (i : ℕ) + 1 = N + ((i : ℕ) + 1) := by omega
    rw [h2, hidx, h3] at h1
    omega
  have hgap_all : ∀ n, A (n + 1) - A n = d := by
    by_contra hall
    push Not at hall
    let E : Finset ℕ := (Finset.range N).filter (fun m => A (m + 1) - A m ≠ d)
    have hEne : E.Nonempty := by
      obtain ⟨n, hn⟩ := hall
      have hnlt : n < N := by
        by_contra hge
        exact hn (hbN n (by omega))
      exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnlt, hn⟩⟩
    let n₀ : ℕ := E.max' hEne
    have hn₀E : n₀ ∈ E := Finset.max'_mem E hEne
    have hn₀lt : n₀ < N := Finset.mem_range.mp (Finset.mem_filter.mp hn₀E).1
    have hb₀ : A (n₀ + 1) - A n₀ ≠ d := (Finset.mem_filter.mp hn₀E).2
    have hb_after : ∀ m, n₀ < m → A (m + 1) - A m = d := by
      intro m hm
      by_cases hmN : m < N
      · have hnotE : m ∉ E := by
          intro hmem
          have := Finset.le_max' E m hmem
          omega
        by_contra hne
        exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hne⟩)
      · exact hbN m (by omega)
    set e : ℕ := A (n₀ + 1) - A n₀ with he
    have heNE : e ≠ d := by rw [he]; exact hb₀
    have hAe : A (n₀ + 1) = A n₀ + e := by
      have hle := monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega : n₀ ≤ n₀ + 1)
      have he' : e = A (n₀ + 1) - A n₀ := rfl
      omega
    have hgap_formula : ∀ j, 1 ≤ j → A (n₀ + j) = A n₀ + e + (j - 1) * d := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · subst hj0
          rw [hAe]
          simp
        · have hprev : A (n₀ + j) = A n₀ + e + (j - 1) * d := ih hjpos
          have hstep : A (n₀ + (j + 1)) = A (n₀ + j) + d := by
            have hidxj : n₀ + (j + 1) = n₀ + j + 1 := by omega
            rw [hidxj]
            have h1 := hb_after (n₀ + j) (by omega)
            have h2 := monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega : n₀ + j ≤ n₀ + j + 1)
            omega
          have hidx2 : (j + 1) - 1 = j := by omega
          rw [hstep, hprev, hidx2]
          have hd : (j - 1) * d + d = j * d := by
            calc (j - 1) * d + d = (j - 1) * d + 1 * d := by rw [Nat.one_mul]
              _ = ((j - 1) + 1) * d := by rw [Nat.add_mul]
              _ = j * d := by rw [Nat.sub_add_cancel hjpos]
          rw [Nat.add_assoc, hd]
    -- product identity
    have hleft_eq : (∏ i : Fin k, ((A n₀ : ℤ) + ((((i : ℕ) + 1) * d : ℕ) : ℤ))) =
        ∏ i : Fin k, ((A n₀ : ℤ) + ((d : ℤ) + (i : ℤ) * (d : ℤ))) := by
      apply Finset.prod_congr rfl
      intro i hi
      push_cast
      ring
    have hprod_eq : (∏ i : Fin k, ((A n₀ : ℤ) + ((d : ℤ) + (i : ℤ) * (d : ℤ)))) =
        ∏ i : Fin k, ((A n₀ : ℤ) + ((e : ℤ) + (i : ℤ) * (d : ℤ))) := by
      have h1 : P.eval (A n₀ : ℤ) =
          ∏ i : Fin k, ((A n₀ : ℤ) + ((((i : ℕ) + 1) * d : ℕ) : ℤ)) := by
        rw [hP, Qpoly_eval]
        apply Finset.prod_congr rfl
        intro i hi
        rw [hp_eq i]
      have h2 : P.eval (A n₀ : ℤ) =
          ∏ i : Fin k, ((A n₀ : ℤ) + ((e : ℤ) + (i : ℤ) * (d : ℤ))) := by
        rw [hrec_fin hk hPmonic hPdeg hPcoeff hApos hrec n₀]
        apply Finset.prod_congr rfl
        intro i hi
        have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
        have hg := hgap_formula ((i : ℕ) + 1) hi1
        have hidx : n₀ + (i : ℕ) + 1 = n₀ + ((i : ℕ) + 1) := by omega
        rw [hidx, hg]
        have hsub : ((i : ℕ) + 1) - 1 = (i : ℕ) := by omega
        rw [hsub]
        push_cast
        ring
      rw [← hleft_eq, ← h1, h2]
    -- strict comparison
    have hxpos : (0:ℤ) < (A n₀ : ℤ) := by have := hApos n₀; omega
    rcases lt_or_gt_of_ne heNE with heLt | hdLt
    · -- e < d
      have hcmp : (∏ i : Fin k, ((A n₀ : ℤ) + ((e : ℤ) + (i : ℤ) * (d : ℤ)))) <
          ∏ i : Fin k, ((A n₀ : ℤ) + ((d : ℤ) + (i : ℤ) * (d : ℤ))) := by
        apply Finset.prod_lt_prod₀
        · intro i hi
          have h1 : (0:ℤ) ≤ (e : ℤ) := by positivity
          have h2 : (0:ℤ) ≤ (i : ℤ) * (d : ℤ) := by positivity
          linarith
        · intro i hi
          have : (e : ℤ) < (d : ℤ) := by exact_mod_cast heLt
          linarith
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by push_cast; linarith⟩
      linarith
    · -- d < e
      have hcmp : (∏ i : Fin k, ((A n₀ : ℤ) + ((d : ℤ) + (i : ℤ) * (d : ℤ)))) <
          ∏ i : Fin k, ((A n₀ : ℤ) + ((e : ℤ) + (i : ℤ) * (d : ℤ))) := by
        apply Finset.prod_lt_prod₀
        · intro i hi
          have h1 : (0:ℤ) ≤ (d : ℤ) := by positivity
          have h2 : (0:ℤ) ≤ (i : ℤ) * (d : ℤ) := by positivity
          linarith
        · intro i hi
          have : (d : ℤ) < (e : ℤ) := by exact_mod_cast hdLt
          linarith
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by push_cast; linarith⟩
      linarith
  refine ⟨A 0, d, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : A (m + 1) = A m + d := by
      have h1 := hgap_all m
      have h2 := monotone_A hk hPmonic hPdeg hPcoeff hApos hrec (by omega : m ≤ m + 1)
      omega
    rw [hstep, ih]
    ring

end Main



/-- The coercion of a product of positive naturals to `ℤ` is the product of the coercions. -/
lemma pnat_prod_cast {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℤ) = ∏ i ∈ s, ((f i : ℕ+) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have h1 : ((f a * ∏ i ∈ s, f i : ℕ+) : ℕ) = (f a : ℕ) * ((∏ i ∈ s, f i : ℕ+) : ℕ) :=
      PNat.mul_coe _ _
    have h2 : (((f a * ∏ i ∈ s, f i : ℕ+) : ℕ) : ℤ) =
        ((f a : ℕ) : ℤ) * (((∏ i ∈ s, f i : ℕ+) : ℕ) : ℤ) := by
      rw [h1]; push_cast; ring
    calc ((f a * ∏ i ∈ s, f i : ℕ+) : ℤ)
        = (((f a * ∏ i ∈ s, f i : ℕ+) : ℕ) : ℤ) := rfl
      _ = ((f a : ℕ) : ℤ) * (((∏ i ∈ s, f i : ℕ+) : ℕ) : ℤ) := h2
      _ = ((f a : ℕ+) : ℤ) * ((∏ i ∈ s, f i : ℕ+) : ℤ) := rfl
      _ = ((f a : ℕ+) : ℤ) * ∏ i ∈ s, ((f i : ℕ+) : ℤ) := by rw [ih]

/-- Construction direction: an arithmetic progression admits such a polynomial. -/
lemma exists_P_of_arith {k : ℕ} {a : ℕ+ → ℕ+} {a₀ d : ℕ}
    (ha : ∀ m : ℕ, (a ⟨m + 1, Nat.succ_pos m⟩).val = a₀ + d * m) :
    ∃ P : ℤ[X], P.Monic ∧ P.degree = k ∧
      (∀ n, n ≤ k → 0 ≤ P.coeff n) ∧
      ∀ n : ℕ+, P.eval ((a n : ℤ)) =
        ((∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩ : ℕ+) : ℤ) := by
  refine ⟨∏ i ∈ Finset.range k, (X + C ((((i + 1) * d : ℕ) : ℤ))), ?_, ?_, ?_, ?_⟩
  · exact monic_prod_of_monic _ _ (fun i hi => monic_X_add_C _)
  · have hne : ∀ i ∈ Finset.range k, (X + C ((((i + 1) * d : ℕ) : ℤ))) ≠ 0 :=
      fun i hi => Polynomial.X_add_C_ne_zero _
    have hnat : (∏ i ∈ Finset.range k, (X + C ((((i + 1) * d : ℕ) : ℤ)))).natDegree = k := by
      rw [Polynomial.natDegree_prod (Finset.range k) (fun i => X + C ((((i + 1) * d : ℕ) : ℤ))) hne]
      have hone : ∀ i ∈ Finset.range k,
          (X + C ((((i + 1) * d : ℕ) : ℤ))).natDegree = 1 :=
        fun i hi => Polynomial.natDegree_X_add_C _
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hPne : (∏ i ∈ Finset.range k, (X + C ((((i + 1) * d : ℕ) : ℤ)))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      exact Polynomial.X_add_C_ne_zero _
    rw [Polynomial.degree_eq_natDegree hPne, hnat]
  · intro n hn
    refine coeff_prod_nonneg _ _ (fun i hi m => ?_) n
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    by_cases h1 : 1 = m
    · subst h1; simp
    · by_cases h2 : m = 0
      · subst h2; simp
      · simp [h1, h2]
  · intro n
    rw [Polynomial.eval_prod, pnat_prod_cast]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hN1 : 1 ≤ (n : ℕ) := n.pos
    have hsub : (⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n :=
      Subtype.ext (Nat.sub_add_cancel hN1)
    have han := ha ((n : ℕ) - 1)
    rw [hsub] at han
    have hsub2 : (⟨(n : ℕ) + i + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨n + i + 1, Nat.succ_pos _⟩ :=
      Subtype.ext (by simp)
    have hterm := ha ((n : ℕ) + i)
    rw [hsub2] at hterm
    have hcast1 : ((a n : ℕ+) : ℤ) = (a₀ : ℤ) + (d : ℤ) * (((n : ℕ) : ℤ) - 1) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) han
      push_cast at h
      rw [Nat.cast_sub hN1] at h
      norm_num at h
      exact h
    have hcast2 : ((a ⟨n + i + 1, Nat.succ_pos _⟩ : ℕ+) : ℤ) =
        (a₀ : ℤ) + (d : ℤ) * (((n : ℕ) : ℤ) + (i : ℤ)) := by
      have h := congrArg (fun x : ℕ => (x : ℤ)) hterm
      push_cast at h
      exact h
    have harith : (a₀ : ℤ) + (d : ℤ) * (((n : ℕ) : ℤ) - 1) + ((((i : ℕ) + 1) * d : ℕ) : ℤ) =
        (a₀ : ℤ) + (d : ℤ) * (((n : ℕ) : ℤ) + (i : ℤ)) := by
      push_cast
      ring
    rw [hcast1, hcast2, harith]


end Submission.Obl.Root

open Imo2023P3 Polynomial

namespace Submission

theorem imo2023_p3 {k : ℕ} (hk : 2 ≤ k) (a : ℕ+ → ℕ+) :
    a ∈ SolutionSet hk ↔
    (∃ P : Polynomial ℤ, P.Monic ∧ P.degree = k ∧
     (∀ n, n ≤ k → 0 ≤ P.coeff n) ∧
      ∀ n : ℕ+,
        P.eval ((a n) : ℤ) =
        ∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩) := by
  constructor
  · intro ha
    obtain ⟨a₀, d, ha'⟩ := ha
    exact Submission.Obl.Root.exists_P_of_arith (k := k) ha'
  · rintro ⟨P, hPmonic, hPdeg, hPcoeff, hrec⟩
    let A : ℕ → ℕ := fun m => (a ⟨m + 1, Nat.succ_pos m⟩).val
    have hApos : ∀ n, 1 ≤ A n := fun n => (a ⟨n + 1, Nat.succ_pos n⟩).pos
    have hrecA : ∀ n, P.eval (A n : ℤ) = ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ) := by
      intro n
      have h := hrec ⟨n + 1, Nat.succ_pos n⟩
      rw [Submission.Obl.Root.pnat_prod_cast] at h
      have hL : ((a ⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℤ) = (A n : ℤ) := rfl
      rw [hL] at h
      have hR : (∏ i ∈ Finset.range k,
            ((a ⟨↑(⟨n + 1, Nat.succ_pos n⟩ : ℕ+) + i + 1, Nat.succ_pos _⟩ : ℕ+) : ℤ)) =
          ∏ i ∈ Finset.range k, (A (n + i + 1) : ℤ) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hsub : (⟨↑(⟨n + 1, Nat.succ_pos n⟩ : ℕ+) + i + 1, Nat.succ_pos _⟩ : ℕ+) =
            ⟨(n + i + 1) + 1, Nat.succ_pos _⟩ := by
          apply Subtype.ext
          show (n + 1) + i + 1 = (n + i + 1) + 1
          omega
        rw [hsub]
      exact h.trans hR
    by_cases hb : ∃ B, ∀ n, A n ≤ B
    · obtain ⟨c, hc⟩ :=
        Submission.Obl.Root.bounded_const hk hPmonic hPdeg hPcoeff hApos hrecA hb
      exact ⟨c, 0, fun m => by
        change A m = c + 0 * m
        rw [hc m]
        ring⟩
    · push Not at hb
      obtain ⟨a₀, d, hd⟩ :=
        Submission.Obl.Root.main_unbounded hk hPmonic hPdeg hPcoeff hApos hrecA hb
      exact ⟨a₀, d, fun m => hd m⟩

end Submission
