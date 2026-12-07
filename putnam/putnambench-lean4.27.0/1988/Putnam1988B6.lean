import Mathlib

private lemma putnam_1988_b6_tri_two_mul (n : ℤ) :
    2 * ((n * (n + 1)) / 2) = n * (n + 1) := by
  exact Int.two_mul_ediv_two_of_even (even_iff_two_dvd.mpr (Int.two_dvd_mul_add_one n))

private lemma putnam_1988_b6_zmod_three_tri {m : ℤ}
    (h : (m : ZMod 3) * ((m : ZMod 3) + 1) = 2) :
    (m : ZMod 3) = 1 := by
  revert h
  generalize (m : ZMod 3) = r
  fin_cases r
  · intro h
    have hfalse : ¬ ((0 : ZMod 3) * (0 + 1) = 2) := by native_decide
    exact False.elim (hfalse h)
  · intro _
    change (1 : ZMod 3) = 1
    rfl
  · intro h
    have hfalse : ¬ ((2 : ZMod 3) * (2 + 1) = 2) := by native_decide
    exact False.elim (hfalse h)

private lemma putnam_1988_b6_tri_step {trinums : Set ℤ}
    (htrinums : trinums = {t : ℤ | ∃ n : ℤ, t ≥ 0 ∧ t = (n * (n + 1)) / 2})
    (t : ℤ) : (9 * t + 1) ∈ trinums ↔ t ∈ trinums := by
  rw [htrinums]
  constructor
  · rintro ⟨m, hnonneg, hm⟩
    have hprod : 2 * (9 * t + 1) = m * (m + 1) := by
      rw [hm]
      exact putnam_1988_b6_tri_two_mul m
    have hcast := congrArg (fun z : ℤ => (z : ZMod 3)) hprod
    have h9 : (9 : ZMod 3) = 0 := by native_decide
    have hleft : (2 : ZMod 3) * (9 * (t : ZMod 3) + 1) = 2 := by
      rw [h9]
      norm_num
    have hmod_prod : (m : ZMod 3) * ((m : ZMod 3) + 1) = 2 := by
      simpa [hleft] using hcast.symm
    have hm_mod_m : (m : ZMod 3) = 1 :=
      putnam_1988_b6_zmod_three_tri hmod_prod
    have hdiv : (3 : ℤ) ∣ (m - 1) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub 1 m 3).mp hm_mod_m.symm
    rcases hdiv with ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · omega
    · have hn2 : 2 * ((n * (n + 1)) / 2) = n * (n + 1) :=
        putnam_1988_b6_tri_two_mul n
      have hm_eq : m = 3 * n + 1 := by omega
      rw [hm_eq] at hprod
      have ht2 : 2 * t = n * (n + 1) := by
        nlinarith
      omega
  · rintro ⟨n, hnonneg, hn⟩
    refine ⟨3 * n + 1, ?_, ?_⟩
    · omega
    · have hn2 : 2 * ((n * (n + 1)) / 2) = n * (n + 1) :=
        putnam_1988_b6_tri_two_mul n
      have h3n2 : 2 * (((3 * n + 1) * ((3 * n + 1) + 1)) / 2) =
          (3 * n + 1) * ((3 * n + 1) + 1) :=
        putnam_1988_b6_tri_two_mul (3 * n + 1)
      have htarget2 :
          2 * (9 * t + 1) = (3 * n + 1) * ((3 * n + 1) + 1) := by
        nlinarith
      omega

private def putnam_1988_b6_geom (n : ℕ) : ℤ :=
  (Finset.range n).sum (fun i => (9 : ℤ) ^ i)

private lemma putnam_1988_b6_iterate_affine (n : ℕ) (t : ℤ) :
    (fun x : ℤ => 9 * x + 1)^[n] t =
      (9 : ℤ) ^ n * t + putnam_1988_b6_geom n := by
  induction n generalizing t with
  | zero =>
      simp [putnam_1988_b6_geom]
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      rw [ih (9 * t + 1)]
      simp [putnam_1988_b6_geom, Finset.sum_range_succ, pow_succ]
      ring

private lemma putnam_1988_b6_iterate_mem {trinums : Set ℤ}
    (htrinums : trinums = {t : ℤ | ∃ n : ℤ, t ≥ 0 ∧ t = (n * (n + 1)) / 2})
    (n : ℕ) (t : ℤ) :
    (fun x : ℤ => 9 * x + 1)^[n] t ∈ trinums ↔ t ∈ trinums := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih (9 * t + 1)).trans (putnam_1988_b6_tri_step htrinums t)

private def putnam_1988_b6_pair (n : ℕ) : ℤ × ℤ :=
  ((9 : ℤ) ^ n, putnam_1988_b6_geom n)

/--
Prove that there exist an infinite number of ordered pairs $(a,b)$ of integers such that for every positive integer $t$, the number $at+b$ is a triangular number if and only if $t$ is a triangular number. (The triangular numbers are the $t_n=n(n+1)/2$ with $n$ in $\{0,1,2,\dots\}$.)
-/
theorem putnam_1988_b6
(trinums : Set ℤ)
(htrinums : trinums = {t : ℤ | ∃ n : ℤ, t ≥ 0 ∧ t = (n * (n + 1)) / 2})
: {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums}.encard = ⊤ :=
by
  let good : Set (ℤ × ℤ) :=
    {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums}
  have hp_mem : ∀ n : ℕ, putnam_1988_b6_pair n ∈ good := by
    intro n t ht
    have hmem := putnam_1988_b6_iterate_mem htrinums n t
    have haff := putnam_1988_b6_iterate_affine n t
    simpa [good, putnam_1988_b6_pair, haff] using hmem
  have hp_inj : Function.Injective putnam_1988_b6_pair := by
    intro n m hnm
    have hfst : (9 : ℤ) ^ n = (9 : ℤ) ^ m := congrArg Prod.fst hnm
    exact Int.pow_right_injective (a := 9) (by norm_num) hfst
  have hinf : good.Infinite :=
    Set.infinite_of_injective_forall_mem hp_inj hp_mem
  exact Set.encard_eq_top_iff.mpr hinf
