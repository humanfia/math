import Mathlib

private def putnam_2008_a3_expList {n : ℕ} (s : Fin n → ℕ) (p : ℕ) : List ℕ :=
  List.ofFn fun i => (s i).factorization p

private def putnam_2008_a3_expScoreAt {n : ℕ} (p : ℕ) (s : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, i.val * (s i).factorization p

private def putnam_2008_a3_totalScore {n : ℕ} (a s : Fin n → ℕ) : ℕ :=
  ∑ p ∈ (∏ i : Fin n, a i).primeFactors, putnam_2008_a3_expScoreAt p s

private def putnam_2008_a3_goodStep {n : ℕ} (s s' : Fin n → ℕ) : Prop :=
  ∃ j k : Fin n, j < k ∧ ¬(s j ∣ s k) ∧
    s' j = Nat.gcd (s j) (s k) ∧ s' k = Nat.lcm (s j) (s k) ∧
    ∀ i : Fin n, i ≠ j → i ≠ k → s' i = s i

private lemma putnam_2008_a3_goodStep_pos {n : ℕ} {s s' : Fin n → ℕ}
    (hspos : ∀ i : Fin n, 0 < s i) (hstep : putnam_2008_a3_goodStep s s') :
    ∀ i : Fin n, 0 < s' i := by
  rcases hstep with ⟨j, k, _, _, hj, hk, hrest⟩
  intro i
  by_cases hij : i = j
  · subst i
    rw [hj]
    exact Nat.gcd_pos_of_pos_left _ (hspos j)
  · by_cases hik : i = k
    · subst i
      rw [hk]
      exact Nat.lcm_pos (hspos j) (hspos k)
    · rw [hrest i hij hik]
      exact hspos i

private lemma putnam_2008_a3_goodStep_expList_perm {n : ℕ} {s s' : Fin n → ℕ}
    (hspos : ∀ i : Fin n, 0 < s i) (hstep : putnam_2008_a3_goodStep s s') :
    ∀ p : ℕ, List.Perm (putnam_2008_a3_expList s' p) (putnam_2008_a3_expList s p) := by
  classical
  rintro p
  rcases hstep with ⟨j, k, _, _, hj, hk, hrest⟩
  have hsj0 : s j ≠ 0 := (hspos j).ne'
  have hsk0 : s k ≠ 0 := (hspos k).ne'
  let old : Fin n → ℕ := fun i => (s i).factorization p
  let new : Fin n → ℕ := fun i => (s' i).factorization p
  change List.Perm (List.ofFn new) (List.ofFn old)
  by_cases hle : old j ≤ old k
  · have hfun : new = old := by
      funext i
      by_cases hij : i = j
      · subst i
        dsimp [new, old]
        rw [hj, Nat.factorization_gcd hsj0 hsk0]
        exact min_eq_left hle
      · by_cases hik : i = k
        · subst i
          dsimp [new, old]
          rw [hk, Nat.factorization_lcm hsj0 hsk0]
          exact max_eq_right hle
        · dsimp [new, old]
          rw [hrest i hij hik]
    rw [hfun]
  · have hge : old k ≤ old j := le_of_not_ge hle
    have hfun : new = old ∘ Equiv.swap j k := by
      funext i
      by_cases hij : i = j
      · subst i
        dsimp [new]
        rw [hj, Nat.factorization_gcd hsj0 hsk0]
        simpa [old, Equiv.swap_apply_left] using min_eq_right hge
      · by_cases hik : i = k
        · subst i
          dsimp [new]
          rw [hk, Nat.factorization_lcm hsj0 hsk0]
          simpa [old, Equiv.swap_apply_right] using max_eq_left hge
        · dsimp [new, old]
          rw [hrest i hij hik]
          simp [Equiv.swap_apply_of_ne_of_ne hij hik]
    rw [hfun]
    exact (Equiv.swap j k).ofFn_comp_perm old

private lemma putnam_2008_a3_terminal_expList_sorted {n : ℕ} {s : Fin n → ℕ}
    {cont : (Fin n → ℕ) → Prop}
    (hcont : ∀ s, cont s ↔ ∃ j k : Fin n, j < k ∧ ¬(s j ∣ s k))
    (hspos : ∀ i : Fin n, 0 < s i) (hterminal : ¬ cont s) (p : ℕ) :
    (putnam_2008_a3_expList s p).SortedLE := by
  have hdiv : ∀ {i j : Fin n}, i ≤ j → s i ∣ s j := by
    intro i j hij
    by_cases heq : i = j
    · subst j
      exact dvd_rfl
    · have hlt : i < j := lt_of_le_of_ne hij heq
      by_contra hndiv
      exact hterminal ((hcont s).2 ⟨i, j, hlt, hndiv⟩)
  have hmono : Monotone (fun i : Fin n => (s i).factorization p) := by
    intro i j hij
    exact ((Nat.factorization_le_iff_dvd (hspos i).ne' (hspos j).ne').2 (hdiv hij)) p
  simpa [putnam_2008_a3_expList] using hmono.sortedLE_ofFn

private lemma putnam_2008_a3_terminal_eq_of_expList_perm {n : ℕ} {s r : Fin n → ℕ}
    {cont : (Fin n → ℕ) → Prop}
    (hcont : ∀ s, cont s ↔ ∃ j k : Fin n, j < k ∧ ¬(s j ∣ s k))
    (hspos : ∀ i : Fin n, 0 < s i) (hrpos : ∀ i : Fin n, 0 < r i)
    (hsterm : ¬ cont s) (hrterm : ¬ cont r)
    (hperm : ∀ p : ℕ, List.Perm (putnam_2008_a3_expList s p) (putnam_2008_a3_expList r p)) :
    s = r := by
  funext i
  apply Nat.eq_of_factorization_eq (hspos i).ne' (hrpos i).ne'
  intro p
  have hs_sorted := putnam_2008_a3_terminal_expList_sorted hcont hspos hsterm p
  have hr_sorted := putnam_2008_a3_terminal_expList_sorted hcont hrpos hrterm p
  have hlist : putnam_2008_a3_expList s p = putnam_2008_a3_expList r p :=
    List.Perm.eq_of_sortedLE hs_sorted hr_sorted (hperm p)
  have hfun : (fun i : Fin n => (s i).factorization p) =
      (fun i : Fin n => (r i).factorization p) := by
    apply List.ofFn_injective
    simpa [putnam_2008_a3_expList] using hlist
  exact congrFun hfun i

private lemma putnam_2008_a3_sum_weight_update_finset {n : ℕ} (S : Finset (Fin n))
    (f : Fin n → ℕ) {i : Fin n} (hi : i ∈ S) (b : ℕ) :
    (∑ x ∈ S, x.val * Function.update f i b x) =
      i.val * b + ∑ x ∈ S.erase i, x.val * f x := by
  classical
  have hfun : (fun x : Fin n => x.val * Function.update f i b x) =
      Function.update (fun x : Fin n => x.val * f x) i (i.val * b) := by
    funext x
    by_cases hxi : x = i
    · subst x
      simp
    · simp [Function.update_of_ne hxi]
  change (∑ x ∈ S, (fun x : Fin n => x.val * Function.update f i b x) x) = _
  rw [hfun, Finset.sum_update_of_mem hi]
  simp [Finset.sdiff_singleton_eq_erase]

private lemma putnam_2008_a3_sum_weight_erase_two {n : ℕ} (f : Fin n → ℕ)
    {j k : Fin n} (hjk : j ≠ k) :
    (∑ i : Fin n, i.val * f i) =
      k.val * f k + (j.val * f j + ∑ x ∈ (Finset.univ.erase k).erase j, x.val * f x) := by
  classical
  have h1 := putnam_2008_a3_sum_weight_update_finset
    (S := (Finset.univ : Finset (Fin n))) f (i := k) (Finset.mem_univ k) (f k)
  simp only [Function.update_eq_self] at h1
  rw [h1]
  have hjmem : j ∈ (Finset.univ.erase k : Finset (Fin n)) := by
    simp [hjk]
  have h2 := putnam_2008_a3_sum_weight_update_finset
    (S := (Finset.univ.erase k : Finset (Fin n))) f (i := j) hjmem (f j)
  simp only [Function.update_eq_self] at h2
  rw [h2]

private lemma putnam_2008_a3_swapped_weight_decomp {n : ℕ} (f : Fin n → ℕ)
    {j k : Fin n} (hjk : j ≠ k) :
    (∑ i : Fin n, i.val * (f (Equiv.swap j k i))) =
      k.val * f j + (j.val * f k + ∑ x ∈ (Finset.univ.erase k).erase j, x.val * f x) := by
  classical
  let g : Fin n → ℕ := Function.update (Function.update f j (f k)) k (f j)
  have hswap : (fun i : Fin n => f (Equiv.swap j k i)) = g := by
    funext i
    by_cases hij : i = j
    · subst i
      dsimp [g]
      rw [Equiv.swap_apply_left]
      rw [Function.update_of_ne hjk, Function.update_self]
    · by_cases hik : i = k
      · subst i
        dsimp [g]
        rw [Equiv.swap_apply_right]
        rw [Function.update_self]
      · dsimp [g]
        rw [Function.update_of_ne hik, Function.update_of_ne hij]
        simp [Equiv.swap_apply_of_ne_of_ne hij hik]
  change (∑ i : Fin n, i.val * (fun i : Fin n => f (Equiv.swap j k i)) i) = _
  rw [hswap]
  dsimp [g]
  rw [putnam_2008_a3_sum_weight_update_finset
    (S := (Finset.univ : Finset (Fin n))) (Function.update f j (f k))
    (i := k) (Finset.mem_univ k) (f j)]
  have hjmem : j ∈ (Finset.univ.erase k : Finset (Fin n)) := by
    simp [hjk]
  rw [putnam_2008_a3_sum_weight_update_finset
    (S := (Finset.univ.erase k : Finset (Fin n))) f (i := j) hjmem (f k)]

private lemma putnam_2008_a3_weighted_sum_swap_le {n : ℕ} (f : Fin n → ℕ) {j k : Fin n}
    (hjk : j < k) (hfk : f k ≤ f j) :
    (∑ i : Fin n, i.val * f i) ≤ (∑ i : Fin n, i.val * (f (Equiv.swap j k i))) := by
  rw [putnam_2008_a3_sum_weight_erase_two f (ne_of_lt hjk),
    putnam_2008_a3_swapped_weight_decomp f (ne_of_lt hjk)]
  let d := f j - f k
  have hfj : f j = f k + d := by omega
  rw [hfj]
  nlinarith [show (0 : ℕ) ≤ d by omega, show (j.val : ℕ) ≤ k.val by omega]

private lemma putnam_2008_a3_weighted_sum_swap_lt {n : ℕ} (f : Fin n → ℕ) {j k : Fin n}
    (hjk : j < k) (hfk : f k < f j) :
    (∑ i : Fin n, i.val * f i) < (∑ i : Fin n, i.val * (f (Equiv.swap j k i))) := by
  rw [putnam_2008_a3_sum_weight_erase_two f (ne_of_lt hjk),
    putnam_2008_a3_swapped_weight_decomp f (ne_of_lt hjk)]
  let d := f j - f k
  have hfj : f j = f k + d := by omega
  have hdpos : 0 < d := by omega
  rw [hfj]
  nlinarith [show (j.val : ℕ) < k.val from hjk, hdpos]

private lemma putnam_2008_a3_goodStep_expScoreAt_le {n : ℕ} {s s' : Fin n → ℕ}
    (hspos : ∀ i : Fin n, 0 < s i) (hstep : putnam_2008_a3_goodStep s s') (p : ℕ) :
    putnam_2008_a3_expScoreAt p s ≤ putnam_2008_a3_expScoreAt p s' := by
  classical
  rcases hstep with ⟨j, k, hjk, hndvd, hj, hk, hrest⟩
  have hsj0 : s j ≠ 0 := (hspos j).ne'
  have hsk0 : s k ≠ 0 := (hspos k).ne'
  let old : Fin n → ℕ := fun i => (s i).factorization p
  let new : Fin n → ℕ := fun i => (s' i).factorization p
  change (∑ i : Fin n, i.val * old i) ≤ (∑ i : Fin n, i.val * new i)
  by_cases hle : old j ≤ old k
  · have hfun : new = old := by
      funext i
      by_cases hij : i = j
      · subst i
        dsimp [new, old]
        rw [hj, Nat.factorization_gcd hsj0 hsk0]
        exact min_eq_left hle
      · by_cases hik : i = k
        · subst i
          dsimp [new, old]
          rw [hk, Nat.factorization_lcm hsj0 hsk0]
          exact max_eq_right hle
        · dsimp [new, old]
          rw [hrest i hij hik]
    rw [hfun]
  · have hge : old k ≤ old j := le_of_not_ge hle
    have hfun : new = old ∘ Equiv.swap j k := by
      funext i
      by_cases hij : i = j
      · subst i
        dsimp [new]
        rw [hj, Nat.factorization_gcd hsj0 hsk0]
        simpa [old, Equiv.swap_apply_left] using min_eq_right hge
      · by_cases hik : i = k
        · subst i
          dsimp [new]
          rw [hk, Nat.factorization_lcm hsj0 hsk0]
          simpa [old, Equiv.swap_apply_right] using max_eq_left hge
        · dsimp [new, old]
          rw [hrest i hij hik]
          simp [Equiv.swap_apply_of_ne_of_ne hij hik]
    rw [hfun]
    exact putnam_2008_a3_weighted_sum_swap_le old hjk hge

private lemma putnam_2008_a3_goodStep_expScoreAt_lt_of_pair {n : ℕ} {s s' : Fin n → ℕ}
    (hspos : ∀ i : Fin n, 0 < s i) {j k : Fin n} (hjk : j < k)
    (hj : s' j = Nat.gcd (s j) (s k)) (hk : s' k = Nat.lcm (s j) (s k))
    (hrest : ∀ i : Fin n, i ≠ j → i ≠ k → s' i = s i) {p : ℕ}
    (hpjk : (s k).factorization p < (s j).factorization p) :
    putnam_2008_a3_expScoreAt p s < putnam_2008_a3_expScoreAt p s' := by
  classical
  have hsj0 : s j ≠ 0 := (hspos j).ne'
  have hsk0 : s k ≠ 0 := (hspos k).ne'
  let old : Fin n → ℕ := fun i => (s i).factorization p
  let new : Fin n → ℕ := fun i => (s' i).factorization p
  change (∑ i : Fin n, i.val * old i) < (∑ i : Fin n, i.val * new i)
  have hgt : old k < old j := by simpa [old] using hpjk
  have hfun : new = old ∘ Equiv.swap j k := by
    funext i
    by_cases hij : i = j
    · subst i
      dsimp [new]
      rw [hj, Nat.factorization_gcd hsj0 hsk0]
      have hle : old k ≤ old j := le_of_lt hgt
      simpa [old, Equiv.swap_apply_left] using min_eq_right hle
    · by_cases hik : i = k
      · subst i
        dsimp [new]
        rw [hk, Nat.factorization_lcm hsj0 hsk0]
        have hle : old k ≤ old j := le_of_lt hgt
        simpa [old, Equiv.swap_apply_right] using max_eq_left hle
      · dsimp [new, old]
        rw [hrest i hij hik]
        simp [Equiv.swap_apply_of_ne_of_ne hij hik]
  rw [hfun]
  exact putnam_2008_a3_weighted_sum_swap_lt old hjk hgt

private lemma putnam_2008_a3_initial_primeFactors_of_perm {n : ℕ} {a s : Fin n → ℕ}
    (apos : ∀ i : Fin n, 0 < a i)
    (hperm : ∀ p : ℕ, List.Perm (putnam_2008_a3_expList s p) (putnam_2008_a3_expList a p))
    {p : ℕ} {j : Fin n} (hpj : 0 < (s j).factorization p) :
    p ∈ (∏ i : Fin n, a i).primeFactors := by
  have hmem_s : (s j).factorization p ∈ putnam_2008_a3_expList s p := by
    simp [putnam_2008_a3_expList]
  have hmem_a : (s j).factorization p ∈ putnam_2008_a3_expList a p :=
    (hperm p).mem_iff.1 hmem_s
  rw [putnam_2008_a3_expList, List.mem_ofFn] at hmem_a
  rcases hmem_a with ⟨i, hi⟩
  have haipos : 0 < (a i).factorization p := by
    simpa [← hi] using hpj
  have hfac : 0 < (∏ i : Fin n, a i).factorization p := by
    rw [Nat.factorization_prod_apply]
    · exact Finset.sum_pos' (fun x hx => Nat.zero_le _) ⟨i, Finset.mem_univ i, haipos⟩
    · intro x hx
      exact (apos x).ne'
  simpa [← Nat.support_factorization] using Finsupp.mem_support_iff.2 hfac.ne'

private lemma putnam_2008_a3_goodStep_totalScore_lt {n : ℕ} (a : Fin n → ℕ) {s s' : Fin n → ℕ}
    (apos : ∀ i : Fin n, 0 < a i) (hspos : ∀ i : Fin n, 0 < s i)
    (hperm : ∀ p : ℕ, List.Perm (putnam_2008_a3_expList s p) (putnam_2008_a3_expList a p))
    (hstep : putnam_2008_a3_goodStep s s') :
    putnam_2008_a3_totalScore a s < putnam_2008_a3_totalScore a s' := by
  classical
  rcases hstep with ⟨j, k, hjk, hndvd, hj, hk, hrest⟩
  have hsj0 : s j ≠ 0 := (hspos j).ne'
  have hsk0 : s k ≠ 0 := (hspos k).ne'
  have hnotle : ¬ (s j).factorization ≤ (s k).factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hsj0 hsk0).1 hle)
  rw [Finsupp.le_def] at hnotle
  push_neg at hnotle
  rcases hnotle with ⟨p, hp⟩
  have hpjpos : 0 < (s j).factorization p := lt_of_le_of_lt (Nat.zero_le _) hp
  have hpmem : p ∈ (∏ i : Fin n, a i).primeFactors :=
    putnam_2008_a3_initial_primeFactors_of_perm apos hperm hpjpos
  unfold putnam_2008_a3_totalScore
  refine Finset.sum_lt_sum ?_ ⟨p, hpmem, ?_⟩
  · intro q hq
    exact putnam_2008_a3_goodStep_expScoreAt_le hspos
      ⟨j, k, hjk, hndvd, hj, hk, hrest⟩ q
  · exact putnam_2008_a3_goodStep_expScoreAt_lt_of_pair hspos hjk hj hk hrest hp

private lemma putnam_2008_a3_expScoreAt_le_of_perm {n : ℕ} {a s : Fin n → ℕ} {p : ℕ}
    (hperm : List.Perm (putnam_2008_a3_expList s p) (putnam_2008_a3_expList a p)) :
    putnam_2008_a3_expScoreAt p s ≤ n * ∑ i : Fin n, (a i).factorization p := by
  calc
    putnam_2008_a3_expScoreAt p s ≤ ∑ i : Fin n, n * (s i).factorization p := by
      unfold putnam_2008_a3_expScoreAt
      exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (Nat.le_of_lt i.isLt)
    _ = n * ∑ i : Fin n, (s i).factorization p := by
      rw [Finset.mul_sum]
    _ = n * ∑ i : Fin n, (a i).factorization p := by
      have hsum : (∑ i : Fin n, (s i).factorization p) =
          ∑ i : Fin n, (a i).factorization p := by
        rw [← List.sum_ofFn, ← List.sum_ofFn]
        exact hperm.sum_eq
      rw [hsum]

private lemma putnam_2008_a3_totalScore_bound {n : ℕ} (a s : Fin n → ℕ)
    (hperm : ∀ p : ℕ, List.Perm (putnam_2008_a3_expList s p) (putnam_2008_a3_expList a p)) :
    putnam_2008_a3_totalScore a s ≤
      ∑ p ∈ (∏ i : Fin n, a i).primeFactors, n * ∑ i : Fin n, (a i).factorization p := by
  unfold putnam_2008_a3_totalScore
  exact Finset.sum_le_sum fun p hp => putnam_2008_a3_expScoreAt_le_of_perm (hperm p)

/--
Start with a finite sequence $a_1, a_2, \dots, a_n$ of positive integers. If possible, choose two indices $j < k$ such that $a_j$ does not divide $a_k$, and replace $a_j$ and $a_k$ by $\mathrm{gcd}(a_j, a_k)$ and $\mathrm{lcm}(a_j, a_k)$, respectively. Prove that if this process is repeated, it must eventually stop and the final sequence does not depend on the choices made.
-/
theorem putnam_2008_a3
      (n : ℕ) (npos : n > 0)
      (a : Fin n → ℕ)
      (apos : ∀ i : Fin n, a i > 0)
      (cont : (Fin n → ℕ) → Prop)
      (hcont : ∀ s, cont s ↔ ∃ j k : Fin n, j < k ∧ ¬(s j ∣ s k))
      (init trans : (ℕ → Fin n → ℕ) → Prop)
      (hinit : ∀ P, init P ↔ P 0 = a)
      (htrans : ∀ P, trans P ↔ ∀ t : ℕ, cont (P t) →
            ∃ j k : Fin n, j < k ∧ ¬(P t j ∣ P t k) ∧ P (t + 1) j = Nat.gcd (P t j) (P t k) ∧ P (t + 1) k = Nat.lcm (P t j) (P t k) ∧
            ∀ i : Fin n, i ≠ j → i ≠ k → P (t + 1) i = P t i) :
      (∃ f, ∀ P, init P → trans P → ∃ t : ℕ, ¬cont (P t) ∧ P t = f) :=
by
  classical
  have _hnpos : n > 0 := npos
  have terminal_for_process :
      ∀ P : ℕ → Fin n → ℕ, init P → trans P →
        ∃ t : ℕ, ¬cont (P t) ∧ (∀ i : Fin n, 0 < P t i) ∧
          ∀ p : ℕ, List.Perm (putnam_2008_a3_expList (P t) p)
            (putnam_2008_a3_expList a p) := by
    intro P hPinit hPtrans
    have hP0 : P 0 = a := (hinit P).1 hPinit
    have step_of : ∀ t : ℕ, cont (P t) → putnam_2008_a3_goodStep (P t) (P (t + 1)) := by
      intro t ht
      exact (htrans P).1 hPtrans t ht
    have props_until :
        ∀ t : ℕ, (∀ u : ℕ, u < t → cont (P u)) →
          (∀ i : Fin n, 0 < P t i) ∧
            ∀ p : ℕ, List.Perm (putnam_2008_a3_expList (P t) p)
              (putnam_2008_a3_expList a p) := by
      intro t
      induction t with
      | zero =>
          intro hbefore
          constructor
          · intro i
            rw [hP0]
            exact apos i
          · intro p
            rw [hP0]
      | succ t ih =>
          intro hbefore
          have hbefore_t : ∀ u : ℕ, u < t → cont (P u) := by
            intro u hu
            exact hbefore u (Nat.lt_trans hu (Nat.lt_succ_self t))
          have htcont : cont (P t) := hbefore t (Nat.lt_succ_self t)
          rcases ih hbefore_t with ⟨hpos_t, hperm_t⟩
          have hstep := step_of t htcont
          constructor
          · exact putnam_2008_a3_goodStep_pos hpos_t hstep
          · intro p
            exact (putnam_2008_a3_goodStep_expList_perm hpos_t hstep p).trans (hperm_t p)
    have not_all_cont : ¬∀ t : ℕ, cont (P t) := by
      intro hall
      let B : ℕ :=
        ∑ p ∈ (∏ i : Fin n, a i).primeFactors, n * ∑ i : Fin n, (a i).factorization p
      have hinc : ∀ t : ℕ,
          putnam_2008_a3_totalScore a (P t) < putnam_2008_a3_totalScore a (P (t + 1)) := by
        intro t
        rcases props_until t (fun u hu => hall u) with ⟨hpos_t, hperm_t⟩
        exact putnam_2008_a3_goodStep_totalScore_lt a apos hpos_t hperm_t
          (step_of t (hall t))
      have hlow : ∀ t : ℕ,
          putnam_2008_a3_totalScore a (P 0) + t ≤ putnam_2008_a3_totalScore a (P t) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            have hstep_lt := hinc t
            have hstep_le : putnam_2008_a3_totalScore a (P t) + 1 ≤
                putnam_2008_a3_totalScore a (P (t + 1)) := Nat.succ_le_of_lt hstep_lt
            omega
      have hprops_big := props_until (B + 1) (fun u hu => hall u)
      have hbound : putnam_2008_a3_totalScore a (P (B + 1)) ≤ B := by
        simpa [B] using putnam_2008_a3_totalScore_bound a (P (B + 1)) hprops_big.2
      have hlow_big := hlow (B + 1)
      omega
    have hexists : ∃ t : ℕ, ¬cont (P t) := by
      push_neg at not_all_cont
      exact not_all_cont
    let t0 : ℕ := Nat.find hexists
    have ht0term : ¬cont (P t0) := Nat.find_spec hexists
    have hbefore : ∀ u : ℕ, u < t0 → cont (P u) := by
      intro u hu
      by_contra hucont
      exact (Nat.find_min hexists hu) hucont
    rcases props_until t0 hbefore with ⟨hpos, hperm⟩
    exact ⟨t0, ht0term, hpos, hperm⟩
  by_cases hproc : ∃ P : ℕ → Fin n → ℕ, init P ∧ trans P
  · rcases hproc with ⟨P₀, hP₀init, hP₀trans⟩
    rcases terminal_for_process P₀ hP₀init hP₀trans with
      ⟨t₀, ht₀term, ht₀pos, ht₀perm⟩
    refine ⟨P₀ t₀, ?_⟩
    intro P hPinit hPtrans
    rcases terminal_for_process P hPinit hPtrans with ⟨t, htterm, htpos, htperm⟩
    refine ⟨t, htterm, ?_⟩
    exact putnam_2008_a3_terminal_eq_of_expList_perm hcont htpos ht₀pos htterm ht₀term
      (fun p => (htperm p).trans (ht₀perm p).symm)
  · refine ⟨a, ?_⟩
    intro P hPinit hPtrans
    exact False.elim (hproc ⟨P, hPinit, hPtrans⟩)
