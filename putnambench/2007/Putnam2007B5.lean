import Mathlib

open Set Nat Function
open scoped BigOperators

noncomputable section

private noncomputable def putnam_2007_b5_root (k r : ℕ) : Polynomial ℝ :=
  Polynomial.C ((k : ℝ)⁻¹) * (Polynomial.X : Polynomial ℝ) -
    Polynomial.C ((r : ℝ) / (k : ℝ))

private noncomputable def putnam_2007_b5_poly (k : ℕ) : Polynomial (Polynomial ℝ) :=
  ∏ r ∈ Finset.range k,
    ((Polynomial.X : Polynomial (Polynomial ℝ)) - Polynomial.C (putnam_2007_b5_root k r))

private lemma putnam_2007_b5_poly_monic (k : ℕ) : (putnam_2007_b5_poly k).Monic := by
  unfold putnam_2007_b5_poly
  exact Polynomial.monic_prod_of_monic _ _ (by
    intro r hr
    exact Polynomial.monic_X_sub_C _)

private lemma putnam_2007_b5_poly_natDegree (k : ℕ) : (putnam_2007_b5_poly k).natDegree = k := by
  unfold putnam_2007_b5_poly
  rw [Polynomial.natDegree_prod_of_monic]
  · simp
  · intro r hr
    exact Polynomial.monic_X_sub_C _

private lemma putnam_2007_b5_poly_coeff_top (k : ℕ) : (putnam_2007_b5_poly k).coeff k = 1 := by
  have hc := Polynomial.Monic.coeff_natDegree (putnam_2007_b5_poly_monic k)
  simpa [putnam_2007_b5_poly_natDegree k] using hc

private lemma putnam_2007_b5_floor_eq_ediv (k : ℕ) (n : ℤ) :
    ⌊(n : ℝ) / (k : ℝ)⌋ = n / (k : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

private lemma putnam_2007_b5_exists_zero_factor (k : ℕ) (hk : k > 0) (n : ℤ) :
    ∃ r ∈ Finset.range k,
      ((⌊(n : ℝ) / (k : ℝ)⌋ : ℝ) - (putnam_2007_b5_root k r).eval (n : ℝ) = 0) := by
  let r : ℕ := (n % (k : ℤ)).toNat
  have hkZpos : 0 < (k : ℤ) := by exact_mod_cast hk
  have hnonneg : 0 ≤ n % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZpos)
  have hrz : (r : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨r, ?_, ?_⟩
  · have hlt : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hkZpos
    exact Finset.mem_range.mpr ((Int.toNat_lt hnonneg).2 hlt)
  · have hkRne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
    have hdecompZ : (k : ℤ) * (n / (k : ℤ)) + (r : ℤ) = n := by
      rw [hrz, Int.mul_ediv_add_emod]
    have hdecompR : (k : ℝ) * ((n / (k : ℤ) : ℤ) : ℝ) + (r : ℝ) = (n : ℝ) := by
      exact_mod_cast hdecompZ
    have hroot : (putnam_2007_b5_root k r).eval (n : ℝ) = ((n / (k : ℤ) : ℤ) : ℝ) := by
      unfold putnam_2007_b5_root
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hdecompR]
      field_simp [hkRne]
      ring
    rw [putnam_2007_b5_floor_eq_ediv k n]
    exact sub_eq_zero.mpr hroot.symm

private lemma putnam_2007_b5_poly_eval_eval_zero (k : ℕ) (hk : k > 0) (n : ℤ) :
    ((putnam_2007_b5_poly k).eval
      (Polynomial.C ((⌊(n : ℝ) / (k : ℝ)⌋ : ℝ)))).eval (n : ℝ) = 0 := by
  obtain ⟨r, hrmem, hzero⟩ := putnam_2007_b5_exists_zero_factor k hk n
  have hprod :
      ((putnam_2007_b5_poly k).eval
        (Polynomial.C ((⌊(n : ℝ) / (k : ℝ)⌋ : ℝ)))).eval (n : ℝ) =
        ∏ r ∈ Finset.range k,
          (((⌊(n : ℝ) / (k : ℝ)⌋ : ℝ) - (putnam_2007_b5_root k r).eval (n : ℝ))) := by
    unfold putnam_2007_b5_poly
    simp [Polynomial.eval_prod]
  rw [hprod]
  exact Finset.prod_eq_zero hrmem hzero

private lemma putnam_2007_b5_main_identity (k : ℕ) (hk : k > 0) (n : ℤ) :
    (⌊(n : ℝ) / (k : ℝ)⌋ : ℝ) ^ k =
      ∑ i ∈ Finset.range k,
        ((-(putnam_2007_b5_poly k).coeff i).eval (n : ℝ)) *
          (⌊(n : ℝ) / (k : ℝ)⌋ : ℝ) ^ i := by
  let q : ℝ := (⌊(n : ℝ) / (k : ℝ)⌋ : ℝ)
  let x : ℝ := (n : ℝ)
  have hdeglt : (putnam_2007_b5_poly k).natDegree < k + 1 := by
    rw [putnam_2007_b5_poly_natDegree]
    exact Nat.lt_succ_self k
  have hexpand :
      ((putnam_2007_b5_poly k).eval (Polynomial.C q)).eval x =
        ∑ i ∈ Finset.range (k + 1), ((putnam_2007_b5_poly k).coeff i).eval x * q ^ i := by
    rw [Polynomial.eval_eq_sum_range' hdeglt]
    simp [Polynomial.eval_finset_sum]
  have hsum_zero :
      (∑ i ∈ Finset.range (k + 1), ((putnam_2007_b5_poly k).coeff i).eval x * q ^ i) = 0 := by
    rw [← hexpand]
    exact putnam_2007_b5_poly_eval_eval_zero k hk n
  have hsplit :
      (∑ i ∈ Finset.range (k + 1), ((putnam_2007_b5_poly k).coeff i).eval x * q ^ i) =
        (∑ i ∈ Finset.range k, ((putnam_2007_b5_poly k).coeff i).eval x * q ^ i) + q ^ k := by
    rw [Finset.sum_range_succ]
    simp [putnam_2007_b5_poly_coeff_top]
  have hrel :
      (∑ i ∈ Finset.range k, ((putnam_2007_b5_poly k).coeff i).eval x * q ^ i) + q ^ k = 0 := by
    rwa [hsplit] at hsum_zero
  have hneg :
      (∑ i ∈ Finset.range k, ((-(putnam_2007_b5_poly k).coeff i).eval x) * q ^ i) =
        - (∑ i ∈ Finset.range k, ((putnam_2007_b5_poly k).coeff i).eval x * q ^ i) := by
    simp [Finset.sum_neg_distrib]
  rw [hneg]
  linarith

/--
Let $k$ be a positive integer. Prove that there exist polynomials $P_0(n), P_1(n), \dots, P_{k-1}(n)$ (which may depend on $k$) such that for any integer $n$,
\[
\left\lfloor \frac{n}{k} \right\rfloor^k = P_0(n) + P_1(n) \left\lfloor
\frac{n}{k} \right\rfloor + \cdots + P_{k-1}(n) \left\lfloor \frac{n}{k}
\right\rfloor^{k-1}.
\]
($\lfloor a \rfloor$ means the largest integer $\leq a$.)
-/
theorem putnam_2007_b5
(k : ℕ) (kpos : k > 0) :
(∃ P : Finset.range k → Polynomial ℝ, ∀ n : ℤ, ⌊(n : ℝ) / k⌋ ^ k = ∑ i : Finset.range k, (P i).eval (n : ℝ) * ⌊(n : ℝ) / k⌋ ^ (i : ℕ)) :=
by
  refine ⟨fun i => - (putnam_2007_b5_poly k).coeff (i : ℕ), ?_⟩
  intro n
  let q : ℝ := (⌊(n : ℝ) / (k : ℝ)⌋ : ℝ)
  have hmain := putnam_2007_b5_main_identity k kpos n
  have hsum :
      (∑ i : Finset.range k,
        ((-(putnam_2007_b5_poly k).coeff (i : ℕ)).eval (n : ℝ)) * q ^ (i : ℕ)) =
      ∑ i ∈ Finset.range k,
        ((-(putnam_2007_b5_poly k).coeff i).eval (n : ℝ)) * q ^ i := by
    exact Finset.sum_coe_sort (Finset.range k)
      (fun i : ℕ => ((-(putnam_2007_b5_poly k).coeff i).eval (n : ℝ)) * q ^ i)
  change q ^ k = ∑ i : Finset.range k,
      ((-(putnam_2007_b5_poly k).coeff (i : ℕ)).eval (n : ℝ)) * q ^ (i : ℕ)
  exact hmain.trans hsum.symm
