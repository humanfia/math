import Mathlib

open Function
open Finset Equiv Equiv.Perm

private def putnam_2015_b5_goodCond (n : ℕ) (p : Equiv.Perm ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 (n - 1), Nat.dist (p i) (p (i + 1)) ≤ 2

private def putnam_2015_b5_goodCondFin (n : ℕ) (p : Equiv.Perm ℕ) : Prop :=
  ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
    Nat.dist (p (i.1 + 1)) (p (i.1 + 2)) ≤ 2

private instance putnam_2015_b5_goodCondFin_decidable (n : ℕ) :
    DecidablePred (putnam_2015_b5_goodCondFin n) := by
  intro p
  unfold putnam_2015_b5_goodCondFin
  infer_instance

private lemma putnam_2015_b5_goodCondFin_iff {n : ℕ} {p : Equiv.Perm ℕ} :
    putnam_2015_b5_goodCondFin n p ↔ putnam_2015_b5_goodCond n p := by
  constructor
  · intro h i hi
    have hiFin : i - 1 < n - 1 := by
      rw [Finset.mem_Icc] at hi
      omega
    have hfin := h ⟨i - 1, hiFin⟩ (by simp)
    have hi_eq : i - 1 + 1 = i := by
      rw [Finset.mem_Icc] at hi
      omega
    have hi1_eq : i - 1 + 2 = i + 1 := by
      rw [Finset.mem_Icc] at hi
      omega
    simpa [putnam_2015_b5_goodCondFin, hi_eq, hi1_eq] using hfin
  · intro h i _
    exact h (i.1 + 1) (by
      rw [Finset.mem_Icc]
      omega)

private def putnam_2015_b5_goodPermsFin (n : ℕ) : Finset (Equiv.Perm ℕ) :=
  (permsOfFinset (Finset.Icc 1 n)).filter (putnam_2015_b5_goodCondFin n)

private noncomputable def putnam_2015_b5_goodPerms (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (permsOfFinset (Finset.Icc 1 n)).filter (putnam_2015_b5_goodCond n)

private lemma putnam_2015_b5_goodPerms_eq_fin (n : ℕ) :
    putnam_2015_b5_goodPerms n = putnam_2015_b5_goodPermsFin n := by
  classical
  ext p
  rw [putnam_2015_b5_goodPerms, putnam_2015_b5_goodPermsFin]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hperm, hgood⟩
    exact ⟨hperm, putnam_2015_b5_goodCondFin_iff.mpr hgood⟩
  · rintro ⟨hperm, hfin⟩
    exact ⟨hperm, putnam_2015_b5_goodCondFin_iff.mp hfin⟩

private noncomputable def putnam_2015_b5_U (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter (fun p => p (n - 1) = n - 1 ∧ p n = n)

private noncomputable def putnam_2015_b5_V (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter (fun p => p (n - 1) = n ∧ p n = n - 1)

private noncomputable def putnam_2015_b5_W (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter
    (fun p => p 1 = n - 1 ∧ p (n - 1) = n - 2 ∧ p n = n)

private noncomputable def putnam_2015_b5_T (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter
    (fun p => p 1 ≠ n - 1 ∧ p (n - 1) = n - 2 ∧ p n = n)

private noncomputable def putnam_2015_b5_S (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter
    (fun p => ∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n - 1 ∧ p (i + 1) = n)

private noncomputable def putnam_2015_b5_endingTop (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter (fun p => p n = n)

private def putnam_2015_b5_benchSet (n : ℕ) :
    Set (Finset.Icc 1 n → Finset.Icc 1 n) :=
  {pi | Bijective pi ∧
    ∀ i j : Finset.Icc 1 n, Nat.dist i j = 1 → Nat.dist (pi i) (pi j) ≤ 2}

private noncomputable def putnam_2015_b5_extendBench {n : ℕ}
    (pi : Finset.Icc 1 n → Finset.Icc 1 n) (hpi : Bijective pi) : Equiv.Perm ℕ :=
  Equiv.Perm.ofSubtype (Equiv.ofBijective pi hpi)

private lemma putnam_2015_b5_extendBench_apply {n : ℕ}
    (pi : Finset.Icc 1 n → Finset.Icc 1 n) (hpi : Bijective pi)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 n) :
    putnam_2015_b5_extendBench pi hpi x = (pi ⟨x, hx⟩ : ℕ) := by
  rw [putnam_2015_b5_extendBench]
  exact Equiv.Perm.ofSubtype_apply_of_mem (Equiv.ofBijective pi hpi) hx

private lemma putnam_2015_b5_extendBench_fix {n : ℕ}
    (pi : Finset.Icc 1 n → Finset.Icc 1 n) (hpi : Bijective pi)
    {x : ℕ} (hx : x ∉ Finset.Icc 1 n) :
    putnam_2015_b5_extendBench pi hpi x = x := by
  rw [putnam_2015_b5_extendBench]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (Equiv.ofBijective pi hpi) hx

private lemma putnam_2015_b5_extendBench_mem_perms {n : ℕ}
    (pi : Finset.Icc 1 n → Finset.Icc 1 n) (hpi : Bijective pi) :
    putnam_2015_b5_extendBench pi hpi ∈ permsOfFinset (Finset.Icc 1 n) := by
  rw [mem_perms_of_finset_iff]
  intro x hxmove
  by_contra hxnot
  exact hxmove (putnam_2015_b5_extendBench_fix pi hpi hxnot)

private lemma putnam_2015_b5_bench_adj_iff_goodCond {n : ℕ}
    {pi : Finset.Icc 1 n → Finset.Icc 1 n} (hpi : Bijective pi)
    (hcond : ∀ i j : Finset.Icc 1 n, Nat.dist i j = 1 →
      Nat.dist (pi i) (pi j) ≤ 2) :
    putnam_2015_b5_goodCond n (putnam_2015_b5_extendBench pi hpi) := by
  intro i hi
  have hi_mem : i ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at hi ⊢
    omega
  have hi1_mem : i + 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at hi ⊢
    omega
  have hd :
      Nat.dist (⟨i, hi_mem⟩ : Finset.Icc 1 n) (⟨i + 1, hi1_mem⟩ : Finset.Icc 1 n) = 1 := by
    change Nat.dist i (i + 1) = 1
    unfold Nat.dist
    omega
  have h := hcond ⟨i, hi_mem⟩ ⟨i + 1, hi1_mem⟩ hd
  simpa [putnam_2015_b5_extendBench_apply pi hpi hi_mem,
    putnam_2015_b5_extendBench_apply pi hpi hi1_mem] using h

private lemma putnam_2015_b5_extendBench_mem_good {n : ℕ}
    {pi : Finset.Icc 1 n → Finset.Icc 1 n}
    (h : pi ∈ putnam_2015_b5_benchSet n) :
    putnam_2015_b5_extendBench pi h.1 ∈ putnam_2015_b5_goodPerms n := by
  classical
  rw [putnam_2015_b5_goodPerms]
  simp only [Finset.mem_filter]
  exact ⟨putnam_2015_b5_extendBench_mem_perms pi h.1,
    putnam_2015_b5_bench_adj_iff_goodCond h.1 h.2⟩

private lemma putnam_2015_b5_perm_maps_Icc {n x : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n))
    (hx : x ∈ Finset.Icc 1 n) : p x ∈ Finset.Icc 1 n := by
  by_cases hpx : p x = x
  · simpa [hpx] using hx
  · by_contra hnot
    have hfix : p (p x) = p x := by
      by_contra hmove
      exact hnot ((mem_perms_of_finset_iff.mp hp) hmove)
    exact hpx (p.injective hfix)

private lemma putnam_2015_b5_perm_symm_mem_permsOfFinset {s : Finset ℕ}
    {p : Equiv.Perm ℕ} (hp : p ∈ permsOfFinset s) :
    p.symm ∈ permsOfFinset s := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  by_contra hxnot
  have hfix : p x = x := by
    by_contra hmove
    exact hxnot ((mem_perms_of_finset_iff.mp hp) hmove)
  have : p.symm x = x := by
    calc
      p.symm x = p.symm (p x) := congrArg p.symm hfix.symm
      _ = x := p.symm_apply_apply x
  exact hx this

private lemma putnam_2015_b5_mul_mem_permsOfFinset {s : Finset ℕ}
    {p q : Equiv.Perm ℕ} (hp : p ∈ permsOfFinset s) (hq : q ∈ permsOfFinset s) :
    p * q ∈ permsOfFinset s := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  by_contra hxnot
  have hqfix : q x = x := by
    by_contra hmove
    exact hxnot ((mem_perms_of_finset_iff.mp hq) hmove)
  have hpfix : p (q x) = q x := by
    rw [hqfix]
    by_contra hmove
    exact hxnot ((mem_perms_of_finset_iff.mp hp) hmove)
  exact hx (by simpa [Equiv.Perm.mul_apply, hqfix] using hpfix)

private lemma putnam_2015_b5_swap_mem_perms_Icc_succ (n : ℕ) (hn : 1 ≤ n) :
    (Equiv.swap n (n + 1) : Equiv.Perm ℕ) ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  rw [Equiv.swap_apply_def] at hx
  by_cases hxn : x = n
  · rw [hxn, Finset.mem_Icc]
    omega
  · by_cases hxN : x = n + 1
    · rw [hxN, Finset.mem_Icc]
      omega
    · simp [hxn, hxN] at hx

private def putnam_2015_b5_reverseIccEquiv (n : ℕ) :
    Finset.Icc 1 n ≃ Finset.Icc 1 n where
  toFun x := ⟨n + 1 - (x : ℕ), by
    have hx := Finset.mem_Icc.mp x.property
    rw [Finset.mem_Icc]
    omega⟩
  invFun x := ⟨n + 1 - (x : ℕ), by
    have hx := Finset.mem_Icc.mp x.property
    rw [Finset.mem_Icc]
    omega⟩
  left_inv x := by
    apply Subtype.ext
    have hx := Finset.mem_Icc.mp x.property
    simp
    omega
  right_inv x := by
    apply Subtype.ext
    have hx := Finset.mem_Icc.mp x.property
    simp
    omega

private noncomputable def putnam_2015_b5_reversePerm (n : ℕ) : Equiv.Perm ℕ :=
  Equiv.Perm.ofSubtype (putnam_2015_b5_reverseIccEquiv n)

private lemma putnam_2015_b5_reversePerm_apply_mem {n x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) :
    putnam_2015_b5_reversePerm n x = n + 1 - x := by
  rw [putnam_2015_b5_reversePerm]
  simpa [putnam_2015_b5_reverseIccEquiv] using
    Equiv.Perm.ofSubtype_apply_of_mem (putnam_2015_b5_reverseIccEquiv n) hx

private lemma putnam_2015_b5_reversePerm_apply_notMem {n x : ℕ}
    (hx : x ∉ Finset.Icc 1 n) :
    putnam_2015_b5_reversePerm n x = x := by
  rw [putnam_2015_b5_reversePerm]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (putnam_2015_b5_reverseIccEquiv n) hx

private lemma putnam_2015_b5_reversePerm_mem_perms (n : ℕ) :
    putnam_2015_b5_reversePerm n ∈ permsOfFinset (Finset.Icc 1 n) := by
  rw [mem_perms_of_finset_iff]
  intro x hxmove
  by_contra hxnot
  exact hxmove (putnam_2015_b5_reversePerm_apply_notMem hxnot)

private lemma putnam_2015_b5_reversePerm_apply_apply (n x : ℕ) :
    putnam_2015_b5_reversePerm n (putnam_2015_b5_reversePerm n x) = x := by
  by_cases hx : x ∈ Finset.Icc 1 n
  · have hx' : n + 1 - x ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Icc] at hx
      omega
    rw [putnam_2015_b5_reversePerm_apply_mem hx,
      putnam_2015_b5_reversePerm_apply_mem hx']
    rw [Finset.mem_Icc] at hx
    omega
  · rw [putnam_2015_b5_reversePerm_apply_notMem hx,
      putnam_2015_b5_reversePerm_apply_notMem hx]

private lemma putnam_2015_b5_reversePerm_mul_self (n : ℕ) :
    putnam_2015_b5_reversePerm n * putnam_2015_b5_reversePerm n = 1 := by
  ext x
  simp [Equiv.Perm.mul_apply, putnam_2015_b5_reversePerm_apply_apply]

private def putnam_2015_b5_restrictPerm {n : ℕ} (p : Equiv.Perm ℕ)
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) :
    Finset.Icc 1 n → Finset.Icc 1 n :=
  fun x => ⟨p x, putnam_2015_b5_perm_maps_Icc hp x.property⟩

private lemma putnam_2015_b5_restrictPerm_bijective {n : ℕ} (p : Equiv.Perm ℕ)
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) :
    Bijective (putnam_2015_b5_restrictPerm p hp) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact p.injective (by simpa [putnam_2015_b5_restrictPerm] using congrArg Subtype.val hxy)
  · intro y
    refine ⟨⟨p.symm y, ?_⟩, ?_⟩
    · exact putnam_2015_b5_perm_maps_Icc (p := p.symm)
        (putnam_2015_b5_perm_symm_mem_permsOfFinset hp) y.property
    · apply Subtype.ext
      simp [putnam_2015_b5_restrictPerm]

private lemma putnam_2015_b5_nat_dist_eq_one_cases {a b : ℕ}
    (h : Nat.dist a b = 1) : a + 1 = b ∨ b + 1 = a := by
  unfold Nat.dist at h
  omega

private lemma putnam_2015_b5_goodCond_to_bench_adj {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) (hgood : putnam_2015_b5_goodCond n p) :
    ∀ i j : Finset.Icc 1 n, Nat.dist i j = 1 →
      Nat.dist ((putnam_2015_b5_restrictPerm p hp) i)
        ((putnam_2015_b5_restrictPerm p hp) j) ≤ 2 := by
  intro i j hij
  rcases putnam_2015_b5_nat_dist_eq_one_cases hij with h | h
  · have hi_range : (i : ℕ) ∈ Finset.Icc 1 (n - 1) := by
      rw [Finset.mem_Icc]
      have hi_bounds := Finset.mem_Icc.mp i.property
      have hj_bounds := Finset.mem_Icc.mp j.property
      omega
    have hadj := hgood i hi_range
    have hj_eq : (j : ℕ) = (i : ℕ) + 1 := h.symm
    simpa [putnam_2015_b5_restrictPerm, hj_eq] using hadj
  · have hj_range : (j : ℕ) ∈ Finset.Icc 1 (n - 1) := by
      rw [Finset.mem_Icc]
      have hi_bounds := Finset.mem_Icc.mp i.property
      have hj_bounds := Finset.mem_Icc.mp j.property
      omega
    have hadj := hgood j hj_range
    have hi_eq : (i : ℕ) = (j : ℕ) + 1 := h.symm
    rw [Nat.dist_comm]
    simpa [putnam_2015_b5_restrictPerm, hi_eq] using hadj

private lemma putnam_2015_b5_perm_fix_of_notMem {s : Finset ℕ} {p : Equiv.Perm ℕ}
    {x : ℕ} (hp : p ∈ permsOfFinset s) (hx : x ∉ s) : p x = x := by
  by_contra hmove
  exact hx ((mem_perms_of_finset_iff.mp hp) hmove)

private lemma putnam_2015_b5_mem_perms_Icc_succ_of_mem {n : ℕ}
    {p : Equiv.Perm ℕ} (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) :
    p ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  have hxold : x ∈ Finset.Icc 1 n := (mem_perms_of_finset_iff.mp hp) hx
  rw [Finset.mem_Icc] at hxold ⊢
  omega

private lemma putnam_2015_b5_mem_perms_Icc_of_fix_succ {n : ℕ}
    {p : Equiv.Perm ℕ} (hp : p ∈ permsOfFinset (Finset.Icc 1 (n + 1)))
    (hfix : p (n + 1) = n + 1) :
    p ∈ permsOfFinset (Finset.Icc 1 n) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  have hxlarge : x ∈ Finset.Icc 1 (n + 1) := (mem_perms_of_finset_iff.mp hp) hx
  have hxne : x ≠ n + 1 := by
    intro h
    subst x
    exact hx hfix
  rw [Finset.mem_Icc] at hxlarge ⊢
  omega

private lemma putnam_2015_b5_goodCond_succ_of_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hgood : putnam_2015_b5_goodCond n p)
    (hfix : p (n + 1) = n + 1)
    (hlast : Nat.dist (p n) (n + 1) ≤ 2) :
    putnam_2015_b5_goodCond (n + 1) p := by
  intro i hi
  rw [Finset.mem_Icc] at hi
  by_cases hin : i = n
  · subst i
    simpa [hfix] using hlast
  · have hiold : i ∈ Finset.Icc 1 (n - 1) := by
      rw [Finset.mem_Icc]
      omega
    exact hgood i hiold

private lemma putnam_2015_b5_goodCond_of_succ_fix {n : ℕ} {p : Equiv.Perm ℕ}
    (hgood : putnam_2015_b5_goodCond (n + 1) p) :
    putnam_2015_b5_goodCond n p := by
  intro i hi
  exact hgood i (by
    rw [Finset.mem_Icc] at hi ⊢
    omega)

private lemma putnam_2015_b5_good_mem_perms {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_goodPerms n) :
    p ∈ permsOfFinset (Finset.Icc 1 n) := by
  classical
  have h : p ∈ permsOfFinset (Finset.Icc 1 n) ∧ putnam_2015_b5_goodCond n p := by
    simpa [putnam_2015_b5_goodPerms] using hp
  exact h.1

private lemma putnam_2015_b5_good_cond {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_goodPerms n) :
    putnam_2015_b5_goodCond n p := by
  classical
  have h : p ∈ permsOfFinset (Finset.Icc 1 n) ∧ putnam_2015_b5_goodCond n p := by
    simpa [putnam_2015_b5_goodPerms] using hp
  exact h.2

private lemma putnam_2015_b5_mem_U_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_U n) :
    p ∈ putnam_2015_b5_goodPerms n := by
  classical
  have h : p ∈ putnam_2015_b5_goodPerms n ∧ p (n - 1) = n - 1 ∧ p n = n := by
    simpa [putnam_2015_b5_U] using hp
  exact h.1

private lemma putnam_2015_b5_mem_V_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_V n) :
    p ∈ putnam_2015_b5_goodPerms n := by
  classical
  have h : p ∈ putnam_2015_b5_goodPerms n ∧ p (n - 1) = n ∧ p n = n - 1 := by
    simpa [putnam_2015_b5_V] using hp
  exact h.1

private lemma putnam_2015_b5_mem_W_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_W n) :
    p ∈ putnam_2015_b5_goodPerms n := by
  classical
  have h :
      p ∈ putnam_2015_b5_goodPerms n ∧
        (p 1 = n - 1 ∧ p (n - 1) = n - 2 ∧ p n = n) := by
    simpa [putnam_2015_b5_W] using hp
  exact h.1

private lemma putnam_2015_b5_mem_T_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_T n) :
    p ∈ putnam_2015_b5_goodPerms n := by
  classical
  have h :
      p ∈ putnam_2015_b5_goodPerms n ∧
        (p 1 ≠ n - 1 ∧ p (n - 1) = n - 2 ∧ p n = n) := by
    simpa [putnam_2015_b5_T] using hp
  exact h.1

private lemma putnam_2015_b5_mem_S_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S n) :
    p ∈ putnam_2015_b5_goodPerms n := by
  classical
  have h :
      p ∈ putnam_2015_b5_goodPerms n ∧
        (∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n - 1 ∧ p (i + 1) = n) := by
    simpa [putnam_2015_b5_S] using hp
  exact h.1

private lemma putnam_2015_b5_good_succ_of_last_eq_n {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_goodPerms n) (hlast : p n = n) :
    p ∈ putnam_2015_b5_goodPerms (n + 1) := by
  classical
  rw [putnam_2015_b5_goodPerms]
  simp only [Finset.mem_filter]
  have hpmem := putnam_2015_b5_good_mem_perms hp
  have hfix : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem hpmem (by
      rw [Finset.mem_Icc]
      omega)
  refine ⟨putnam_2015_b5_mem_perms_Icc_succ_of_mem hpmem, ?_⟩
  refine putnam_2015_b5_goodCond_succ_of_good
    (putnam_2015_b5_good_cond hp) hfix ?_
  rw [hlast]
  unfold Nat.dist
  omega

private lemma putnam_2015_b5_good_succ_of_last_eq_pred {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_goodPerms n) (hlast : p n = n - 1) :
    p ∈ putnam_2015_b5_goodPerms (n + 1) := by
  classical
  rw [putnam_2015_b5_goodPerms]
  simp only [Finset.mem_filter]
  have hpmem := putnam_2015_b5_good_mem_perms hp
  have hfix : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem hpmem (by
      rw [Finset.mem_Icc]
      omega)
  refine ⟨putnam_2015_b5_mem_perms_Icc_succ_of_mem hpmem, ?_⟩
  refine putnam_2015_b5_goodCond_succ_of_good
    (putnam_2015_b5_good_cond hp) hfix ?_
  rw [hlast]
  unfold Nat.dist
  omega

private lemma putnam_2015_b5_good_of_succ_fix_top {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_goodPerms (n + 1)) (hfix : p (n + 1) = n + 1) :
    p ∈ putnam_2015_b5_goodPerms n := by
  classical
  rw [putnam_2015_b5_goodPerms]
  simp only [Finset.mem_filter]
  have hpmem := putnam_2015_b5_good_mem_perms hp
  exact ⟨putnam_2015_b5_mem_perms_Icc_of_fix_succ hpmem hfix,
    putnam_2015_b5_goodCond_of_succ_fix (putnam_2015_b5_good_cond hp)⟩

private lemma putnam_2015_b5_reverse_good_mem {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_goodPerms n) :
    p * putnam_2015_b5_reversePerm n ∈ putnam_2015_b5_goodPerms n := by
  classical
  rw [putnam_2015_b5_goodPerms]
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · exact putnam_2015_b5_mul_mem_permsOfFinset
      (putnam_2015_b5_good_mem_perms hp)
      (putnam_2015_b5_reversePerm_mem_perms n)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hi_mem : i ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      omega
    have hi1_mem : i + 1 ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      omega
    have hri :
        putnam_2015_b5_reversePerm n i = n + 1 - i :=
      putnam_2015_b5_reversePerm_apply_mem hi_mem
    have hri1 :
        putnam_2015_b5_reversePerm n (i + 1) = n - i := by
      rw [putnam_2015_b5_reversePerm_apply_mem hi1_mem]
      omega
    have hidx : n - i ∈ Finset.Icc 1 (n - 1) := by
      rw [Finset.mem_Icc]
      omega
    have hgood := putnam_2015_b5_good_cond hp (n - i) hidx
    have hsucc : n - i + 1 = n + 1 - i := by omega
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hri, hri1]
    rw [hsucc] at hgood
    simpa [Nat.dist_comm] using hgood

private lemma putnam_2015_b5_reverse_no_fixed (n : ℕ) (hn : 2 ≤ n)
    (p : Equiv.Perm ℕ) :
    p * putnam_2015_b5_reversePerm n ≠ p := by
  intro h
  have hfirst := congrArg (fun e : Equiv.Perm ℕ => e 1) h
  have hrev1 : putnam_2015_b5_reversePerm n 1 = n := by
    rw [putnam_2015_b5_reversePerm_apply_mem (by
      rw [Finset.mem_Icc]
      omega)]
    omega
  have hp_eq : p n = p 1 := by
    simpa [Equiv.Perm.mul_apply, hrev1] using hfirst
  have hn1 : n = 1 := p.injective hp_eq
  omega

private def putnam_2015_b5_cutMap (n i j : ℕ) : ℕ :=
  if j < n - i + 1 then n + 1 - j
  else if j = n - i + 1 then n + 1
  else n + 2 - j

private def putnam_2015_b5_cutInvMap (n i j : ℕ) : ℕ :=
  if j ≤ i then n + 2 - j
  else if j = n + 1 then n - i + 1
  else n + 1 - j

private lemma putnam_2015_b5_cutMap_mem {n i j : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutMap n i j ∈ Finset.Icc 1 (n + 1) := by
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_Icc] at hj ⊢
  unfold putnam_2015_b5_cutMap
  split_ifs <;> omega

private lemma putnam_2015_b5_cutInvMap_mem {n i j : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutInvMap n i j ∈ Finset.Icc 1 (n + 1) := by
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_Icc] at hj ⊢
  unfold putnam_2015_b5_cutInvMap
  split_ifs <;> omega

private lemma putnam_2015_b5_cutInv_cutMap {n i j : ℕ}
    (_hi : i ∈ Finset.Ico 2 (n - 1)) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutInvMap n i (putnam_2015_b5_cutMap n i j) = j := by
  rw [Finset.mem_Icc] at hj
  unfold putnam_2015_b5_cutInvMap putnam_2015_b5_cutMap
  split_ifs <;> omega

private lemma putnam_2015_b5_cutMap_cutInv {n i j : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hj : j ∈ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutMap n i (putnam_2015_b5_cutInvMap n i j) = j := by
  rw [Finset.mem_Ico] at hi
  rw [Finset.mem_Icc] at hj
  unfold putnam_2015_b5_cutInvMap putnam_2015_b5_cutMap
  split_ifs <;> omega

private def putnam_2015_b5_cutEquiv (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    Finset.Icc 1 (n + 1) ≃ Finset.Icc 1 (n + 1) where
  toFun x := ⟨putnam_2015_b5_cutMap n i x,
    putnam_2015_b5_cutMap_mem hi x.property⟩
  invFun x := ⟨putnam_2015_b5_cutInvMap n i x,
    putnam_2015_b5_cutInvMap_mem hi x.property⟩
  left_inv x := by
    apply Subtype.ext
    exact putnam_2015_b5_cutInv_cutMap hi x.property
  right_inv x := by
    apply Subtype.ext
    exact putnam_2015_b5_cutMap_cutInv hi x.property

private noncomputable def putnam_2015_b5_cutPerm (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1)) : Equiv.Perm ℕ :=
  Equiv.Perm.ofSubtype (putnam_2015_b5_cutEquiv n i hi)

private noncomputable def putnam_2015_b5_cutInvPerm (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1)) : Equiv.Perm ℕ :=
  Equiv.Perm.ofSubtype (putnam_2015_b5_cutEquiv n i hi).symm

private lemma putnam_2015_b5_cutPerm_apply_mem {n i x : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hx : x ∈ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutPerm n i hi x = putnam_2015_b5_cutMap n i x := by
  rw [putnam_2015_b5_cutPerm]
  simpa [putnam_2015_b5_cutEquiv] using
    Equiv.Perm.ofSubtype_apply_of_mem (putnam_2015_b5_cutEquiv n i hi) hx

private lemma putnam_2015_b5_cutPerm_apply_notMem {n i x : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hx : x ∉ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutPerm n i hi x = x := by
  rw [putnam_2015_b5_cutPerm]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (putnam_2015_b5_cutEquiv n i hi) hx

private lemma putnam_2015_b5_cutInvPerm_apply_mem {n i x : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hx : x ∈ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutInvPerm n i hi x = putnam_2015_b5_cutInvMap n i x := by
  rw [putnam_2015_b5_cutInvPerm]
  simpa [putnam_2015_b5_cutEquiv] using
    Equiv.Perm.ofSubtype_apply_of_mem (putnam_2015_b5_cutEquiv n i hi).symm hx

private lemma putnam_2015_b5_cutInvPerm_apply_notMem {n i x : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) (hx : x ∉ Finset.Icc 1 (n + 1)) :
    putnam_2015_b5_cutInvPerm n i hi x = x := by
  rw [putnam_2015_b5_cutInvPerm]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (putnam_2015_b5_cutEquiv n i hi).symm hx

private lemma putnam_2015_b5_cutPerm_mem_perms {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutPerm n i hi ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := by
  rw [mem_perms_of_finset_iff]
  intro x hxmove
  by_contra hxnot
  exact hxmove (putnam_2015_b5_cutPerm_apply_notMem hi hxnot)

private lemma putnam_2015_b5_cutInvPerm_mem_perms {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutInvPerm n i hi ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := by
  rw [mem_perms_of_finset_iff]
  intro x hxmove
  by_contra hxnot
  exact hxmove (putnam_2015_b5_cutInvPerm_apply_notMem hi hxnot)

private lemma putnam_2015_b5_cutPerm_eq_of_eq {n i j : ℕ}
    (hij : i = j) (hi : i ∈ Finset.Ico 2 (n - 1))
    (hj : j ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutPerm n i hi = putnam_2015_b5_cutPerm n j hj := by
  subst j
  congr

private lemma putnam_2015_b5_cutPerm_apply_wit {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutPerm n i hi (n - i) = i + 1 := by
  rw [putnam_2015_b5_cutPerm_apply_mem hi (by
    rw [Finset.mem_Icc]
    rw [Finset.mem_Ico] at hi
    omega)]
  unfold putnam_2015_b5_cutMap
  rw [if_pos (by omega)]
  have hibounds := Finset.mem_Ico.mp hi
  omega

private lemma putnam_2015_b5_cutPerm_apply_wit_succ {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutPerm n i hi ((n - i) + 1) = n + 1 := by
  rw [putnam_2015_b5_cutPerm_apply_mem hi (by
    rw [Finset.mem_Icc]
    rw [Finset.mem_Ico] at hi
    omega)]
  unfold putnam_2015_b5_cutMap
  split_ifs <;> omega

private lemma putnam_2015_b5_cutInvPerm_apply_top {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutInvPerm n i hi (n + 1) = n - i + 1 := by
  rw [putnam_2015_b5_cutInvPerm_apply_mem hi (by
    rw [Finset.mem_Icc]
    omega)]
  unfold putnam_2015_b5_cutInvMap
  rw [if_neg (by
    rw [Finset.mem_Ico] at hi
    omega), if_pos rfl]

private lemma putnam_2015_b5_cutInvPerm_apply_wit {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutInvPerm n i hi i = n + 2 - i := by
  rw [putnam_2015_b5_cutInvPerm_apply_mem hi (by
    rw [Finset.mem_Icc]
    rw [Finset.mem_Ico] at hi
    omega)]
  unfold putnam_2015_b5_cutInvMap
  rw [if_pos (by omega)]

private lemma putnam_2015_b5_cutInvPerm_apply_wit_succ {n i : ℕ}
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutInvPerm n i hi (i + 1) = n + 1 - (i + 1) := by
  rw [putnam_2015_b5_cutInvPerm_apply_mem hi (by
    rw [Finset.mem_Icc]
    rw [Finset.mem_Ico] at hi
    omega)]
  unfold putnam_2015_b5_cutInvMap
  rw [if_neg (by omega), if_neg (by
    rw [Finset.mem_Ico] at hi
    omega)]

private lemma putnam_2015_b5_cutInv_mul_cut (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutInvPerm n i hi * putnam_2015_b5_cutPerm n i hi = 1 := by
  ext x
  by_cases hx : x ∈ Finset.Icc 1 (n + 1)
  · have hmap : putnam_2015_b5_cutMap n i x ∈ Finset.Icc 1 (n + 1) :=
      putnam_2015_b5_cutMap_mem hi hx
    rw [Equiv.Perm.mul_apply, putnam_2015_b5_cutPerm_apply_mem hi hx,
      putnam_2015_b5_cutInvPerm_apply_mem hi hmap,
      putnam_2015_b5_cutInv_cutMap hi hx]
    simp
  · rw [Equiv.Perm.mul_apply, putnam_2015_b5_cutPerm_apply_notMem hi hx,
      putnam_2015_b5_cutInvPerm_apply_notMem hi hx]
    simp

private lemma putnam_2015_b5_cut_mul_cutInv (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1)) :
    putnam_2015_b5_cutPerm n i hi * putnam_2015_b5_cutInvPerm n i hi = 1 := by
  ext x
  by_cases hx : x ∈ Finset.Icc 1 (n + 1)
  · have hmap : putnam_2015_b5_cutInvMap n i x ∈ Finset.Icc 1 (n + 1) :=
      putnam_2015_b5_cutInvMap_mem hi hx
    rw [Equiv.Perm.mul_apply, putnam_2015_b5_cutInvPerm_apply_mem hi hx,
      putnam_2015_b5_cutPerm_apply_mem hi hmap,
      putnam_2015_b5_cutMap_cutInv hi hx]
    simp
  · rw [Equiv.Perm.mul_apply, putnam_2015_b5_cutInvPerm_apply_notMem hi hx,
      putnam_2015_b5_cutPerm_apply_notMem hi hx]
    simp

private lemma putnam_2015_b5_last_pred_of_good_last {n : ℕ} (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n) (hpn : p n = n) :
    p (n - 1) = n - 1 ∨ p (n - 1) = n - 2 := by
  have hmempos : n - 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    omega
  have himage :=
    putnam_2015_b5_perm_maps_Icc (p := p) (putnam_2015_b5_good_mem_perms hp) hmempos
  have hadj : Nat.dist (p (n - 1)) (p ((n - 1) + 1)) ≤ 2 :=
    putnam_2015_b5_good_cond hp (n - 1) (by
      rw [Finset.mem_Icc]
      omega)
  have hne : p (n - 1) ≠ n := by
    intro h
    have harg : n - 1 = n := p.injective (h.trans hpn.symm)
    omega
  rw [show (n - 1) + 1 = n by omega, hpn] at hadj
  rw [Finset.mem_Icc] at himage
  have hdist : n - p (n - 1) ≤ 2 := by
    rwa [Nat.dist_eq_sub_of_le himage.2] at hadj
  omega

private lemma putnam_2015_b5_card_U_succ_eq_endingTop (n : ℕ) :
    #(putnam_2015_b5_U (n + 1)) = #(putnam_2015_b5_endingTop n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_endingTop n) (t := putnam_2015_b5_U (n + 1))
    (fun p _ => p) ?_ ?_ ?_
  · intro p hp
    rw [putnam_2015_b5_endingTop] at hp
    simp only [Finset.mem_filter] at hp
    rw [putnam_2015_b5_U]
    simp only [Finset.mem_filter]
    rcases hp with ⟨hpgood, hlast⟩
    have hfix : p (n + 1) = n + 1 :=
      putnam_2015_b5_perm_fix_of_notMem
        (putnam_2015_b5_good_mem_perms hpgood) (by
          rw [Finset.mem_Icc]
          omega)
    exact ⟨putnam_2015_b5_good_succ_of_last_eq_n hpgood hlast,
      by simp [hlast, hfix]⟩
  · intro a _ b _ hEq
    exact hEq
  · intro p hp
    rw [putnam_2015_b5_U] at hp
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpgood, hlast, htop⟩
    refine ⟨p, ?_, rfl⟩
    rw [putnam_2015_b5_endingTop]
    simp only [Finset.mem_filter]
    exact ⟨putnam_2015_b5_good_of_succ_fix_top hpgood htop, hlast⟩

private lemma putnam_2015_b5_endingTop_pred_eq_U (n : ℕ) :
    (putnam_2015_b5_endingTop n).filter (fun p => p (n - 1) = n - 1) =
      putnam_2015_b5_U n := by
  classical
  ext p
  rw [putnam_2015_b5_endingTop, putnam_2015_b5_U]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hgood, hlast⟩, hpred⟩
    exact ⟨hgood, hpred, hlast⟩
  · rintro ⟨hgood, hpred, hlast⟩
    exact ⟨⟨hgood, hlast⟩, hpred⟩

private lemma putnam_2015_b5_endingTop_not_pred_first_eq_W (n : ℕ) (hn : 3 ≤ n) :
    ((putnam_2015_b5_endingTop n).filter
        (fun p => ¬p (n - 1) = n - 1)).filter (fun p => p 1 = n - 1) =
      putnam_2015_b5_W n := by
  classical
  ext p
  rw [putnam_2015_b5_endingTop, putnam_2015_b5_W]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hgood, hlast⟩, hnotpred⟩, hfirst⟩
    have hpredCases := putnam_2015_b5_last_pred_of_good_last hn hgood hlast
    rcases hpredCases with hpred | hpred
    · exact False.elim (hnotpred hpred)
    · exact ⟨hgood, hfirst, hpred, hlast⟩
  · rintro ⟨hgood, hfirst, hpred, hlast⟩
    refine ⟨⟨⟨hgood, hlast⟩, ?_⟩, hfirst⟩
    intro h
    have : n - 1 = n - 2 := h.symm.trans hpred
    omega

private lemma putnam_2015_b5_endingTop_not_pred_not_first_eq_T (n : ℕ) (hn : 3 ≤ n) :
    ((putnam_2015_b5_endingTop n).filter
        (fun p => ¬p (n - 1) = n - 1)).filter (fun p => ¬p 1 = n - 1) =
      putnam_2015_b5_T n := by
  classical
  ext p
  rw [putnam_2015_b5_endingTop, putnam_2015_b5_T]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hgood, hlast⟩, hnotpred⟩, hnotfirst⟩
    have hpredCases := putnam_2015_b5_last_pred_of_good_last hn hgood hlast
    rcases hpredCases with hpred | hpred
    · exact False.elim (hnotpred hpred)
    · exact ⟨hgood, hnotfirst, hpred, hlast⟩
  · rintro ⟨hgood, hnotfirst, hpred, hlast⟩
    refine ⟨⟨⟨hgood, hlast⟩, ?_⟩, hnotfirst⟩
    intro h
    have : n - 1 = n - 2 := h.symm.trans hpred
    omega

private lemma putnam_2015_b5_card_endingTop_eq (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_endingTop n) =
      #(putnam_2015_b5_U n) + #(putnam_2015_b5_W n) + #(putnam_2015_b5_T n) := by
  classical
  let pred : Equiv.Perm ℕ → Prop := fun p => p (n - 1) = n - 1
  let first : Equiv.Perm ℕ → Prop := fun p => p 1 = n - 1
  have hsplit1 :=
    Finset.card_filter_add_card_filter_not
      (s := putnam_2015_b5_endingTop n) (p := pred)
  have hsplit2 :=
    Finset.card_filter_add_card_filter_not
      (s := (putnam_2015_b5_endingTop n).filter (fun p => ¬pred p)) (p := first)
  have hU :
      (putnam_2015_b5_endingTop n).filter pred = putnam_2015_b5_U n := by
    simpa [pred] using putnam_2015_b5_endingTop_pred_eq_U n
  have hW :
      ((putnam_2015_b5_endingTop n).filter (fun p => ¬pred p)).filter first =
        putnam_2015_b5_W n := by
    simpa [pred, first] using putnam_2015_b5_endingTop_not_pred_first_eq_W n hn
  have hT :
      ((putnam_2015_b5_endingTop n).filter (fun p => ¬pred p)).filter
          (fun p => ¬first p) =
        putnam_2015_b5_T n := by
    simpa [pred, first] using putnam_2015_b5_endingTop_not_pred_not_first_eq_T n hn
  rw [hU] at hsplit1
  rw [hW, hT] at hsplit2
  omega

private lemma putnam_2015_b5_card_U_succ (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_U (n + 1)) =
      #(putnam_2015_b5_U n) + #(putnam_2015_b5_W n) + #(putnam_2015_b5_T n) := by
  rw [putnam_2015_b5_card_U_succ_eq_endingTop n, putnam_2015_b5_card_endingTop_eq n hn]

private lemma putnam_2015_b5_pred_of_mem_V_succ (n : ℕ) (hn : 2 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_V (n + 1)) :
    p (n - 1) = n - 1 := by
  classical
  rw [putnam_2015_b5_V] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hpn, htop⟩
  have hpn' : p n = n + 1 := by
    simpa [show n + 1 - 1 = n by omega] using hpn
  have htop' : p (n + 1) = n := by
    simpa [show n + 1 - 1 = n by omega] using htop
  have hmempos : n - 1 ∈ Finset.Icc 1 (n + 1) := by
    rw [Finset.mem_Icc]
    omega
  have himage :=
    putnam_2015_b5_perm_maps_Icc (p := p) (putnam_2015_b5_good_mem_perms hpgood) hmempos
  have hadj : Nat.dist (p (n - 1)) (p ((n - 1) + 1)) ≤ 2 :=
    putnam_2015_b5_good_cond hpgood (n - 1) (by
      rw [Finset.mem_Icc]
      omega)
  have hne_top : p (n - 1) ≠ n + 1 := by
    intro h
    have harg : n - 1 = n := p.injective (h.trans hpn'.symm)
    omega
  have hne_n : p (n - 1) ≠ n := by
    intro h
    have harg : n - 1 = n + 1 := p.injective (h.trans htop'.symm)
    omega
  rw [show (n - 1) + 1 = n by omega, hpn'] at hadj
  rw [Finset.mem_Icc] at himage
  have hdist : n + 1 - p (n - 1) ≤ 2 := by
    rwa [Nat.dist_eq_sub_of_le himage.2] at hadj
  omega

private lemma putnam_2015_b5_swap_top_U_mem_V_succ (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_U n) :
    Equiv.swap n (n + 1) * p ∈ putnam_2015_b5_V (n + 1) := by
  classical
  rw [putnam_2015_b5_U] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hpred, hlast⟩
  have hpmem := putnam_2015_b5_good_mem_perms hpgood
  have hfixTop : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem hpmem (by
      rw [Finset.mem_Icc]
      omega)
  rw [putnam_2015_b5_V]
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [putnam_2015_b5_goodPerms]
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · exact putnam_2015_b5_mul_mem_permsOfFinset
        (putnam_2015_b5_swap_mem_perms_Icc_succ n (by omega))
        (putnam_2015_b5_mem_perms_Icc_succ_of_mem hpmem)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hin : i = n
      · subst i
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hlast, hfixTop]
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        unfold Nat.dist
        omega
      · by_cases hipred : i = n - 1
        · subst i
          have hsucc : (n - 1) + 1 = n := by omega
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hpred, hsucc, hlast]
          have hswapPred : (Equiv.swap n (n + 1) : Equiv.Perm ℕ) (n - 1) = n - 1 := by
            exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
          rw [hswapPred, Equiv.swap_apply_left]
          unfold Nat.dist
          omega
        · have hiold : i ∈ Finset.Icc 1 (n - 1) := by
            rw [Finset.mem_Icc]
            omega
          have hiold_n : i ∈ Finset.Icc 1 n := by
            rw [Finset.mem_Icc]
            omega
          have hi1old : i + 1 ∈ Finset.Icc 1 n := by
            rw [Finset.mem_Icc]
            omega
          have hpi_mem := putnam_2015_b5_perm_maps_Icc hpmem hiold_n
          have hpi1_mem := putnam_2015_b5_perm_maps_Icc hpmem hi1old
          have hpi_ne_n : p i ≠ n := by
            intro h
            have : i = n := p.injective (h.trans hlast.symm)
            omega
          have hpi1_ne_n : p (i + 1) ≠ n := by
            intro h
            have : i + 1 = n := p.injective (h.trans hlast.symm)
            omega
          have hpi_ne_top : p i ≠ n + 1 := by
            rw [Finset.mem_Icc] at hpi_mem
            omega
          have hpi1_ne_top : p (i + 1) ≠ n + 1 := by
            rw [Finset.mem_Icc] at hpi1_mem
            omega
          have hqi :
              (Equiv.swap n (n + 1) * p) i = p i := by
            rw [Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_of_ne_of_ne hpi_ne_n hpi_ne_top
          have hqi1 :
              (Equiv.swap n (n + 1) * p) (i + 1) = p (i + 1) := by
            rw [Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_of_ne_of_ne hpi1_ne_n hpi1_ne_top
          simpa [hqi, hqi1] using putnam_2015_b5_good_cond hpgood i hiold
  · rw [show n + 1 - 1 = n by omega, Equiv.Perm.mul_apply, hlast, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, hfixTop, Equiv.swap_apply_right]
    omega

private lemma putnam_2015_b5_swap_top_V_succ_mem_U (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_V (n + 1)) :
    Equiv.swap n (n + 1) * p ∈ putnam_2015_b5_U n := by
  classical
  rw [putnam_2015_b5_V] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hpn, htop⟩
  have hpn' : p n = n + 1 := by
    simpa [show n + 1 - 1 = n by omega] using hpn
  have htop' : p (n + 1) = n := by
    simpa [show n + 1 - 1 = n by omega] using htop
  have hpred := putnam_2015_b5_pred_of_mem_V_succ n (by omega)
    (p := p) (by
      rw [putnam_2015_b5_V]
      simp only [Finset.mem_filter]
      exact ⟨hpgood, hpn, htop⟩)
  let q : Equiv.Perm ℕ := Equiv.swap n (n + 1) * p
  have hqmemN : q ∈ permsOfFinset (Finset.Icc 1 (n + 1)) :=
    putnam_2015_b5_mul_mem_permsOfFinset
      (putnam_2015_b5_swap_mem_perms_Icc_succ n (by omega))
      (putnam_2015_b5_good_mem_perms hpgood)
  have hqfixTop : q (n + 1) = n + 1 := by
    change (Equiv.swap n (n + 1) * p) (n + 1) = n + 1
    rw [Equiv.Perm.mul_apply, htop', Equiv.swap_apply_left]
  have hqmem : q ∈ permsOfFinset (Finset.Icc 1 n) :=
    putnam_2015_b5_mem_perms_Icc_of_fix_succ hqmemN hqfixTop
  rw [putnam_2015_b5_U]
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [putnam_2015_b5_goodPerms]
    simp only [Finset.mem_filter]
    refine ⟨hqmem, ?_⟩
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hipred : i = n - 1
    · subst i
      have hsucc : (n - 1) + 1 = n := by omega
      have hswapPred : (Equiv.swap n (n + 1) : Equiv.Perm ℕ) (n - 1) = n - 1 := by
        exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      change Nat.dist ((Equiv.swap n (n + 1) * p) (n - 1))
        ((Equiv.swap n (n + 1) * p) ((n - 1) + 1)) ≤ 2
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hpred, hsucc, hpn',
        hswapPred, Equiv.swap_apply_right]
      unfold Nat.dist
      omega
    · have hiN : i ∈ Finset.Icc 1 (n + 1) := by
        rw [Finset.mem_Icc]
        omega
      have hi1N : i + 1 ∈ Finset.Icc 1 (n + 1) := by
        rw [Finset.mem_Icc]
        omega
      have hpi_mem := putnam_2015_b5_perm_maps_Icc
        (putnam_2015_b5_good_mem_perms hpgood) hiN
      have hpi1_mem := putnam_2015_b5_perm_maps_Icc
        (putnam_2015_b5_good_mem_perms hpgood) hi1N
      have hpi_ne_n : p i ≠ n := by
        intro h
        have : i = n + 1 := p.injective (h.trans htop'.symm)
        omega
      have hpi1_ne_n : p (i + 1) ≠ n := by
        intro h
        have : i + 1 = n + 1 := p.injective (h.trans htop'.symm)
        omega
      have hpi_ne_top : p i ≠ n + 1 := by
        intro h
        have : i = n := p.injective (h.trans hpn'.symm)
        omega
      have hpi1_ne_top : p (i + 1) ≠ n + 1 := by
        intro h
        have : i + 1 = n := p.injective (h.trans hpn'.symm)
        omega
      have hqi : q i = p i := by
        change (Equiv.swap n (n + 1) * p) i = p i
        rw [Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne hpi_ne_n hpi_ne_top
      have hqi1 : q (i + 1) = p (i + 1) := by
        change (Equiv.swap n (n + 1) * p) (i + 1) = p (i + 1)
        rw [Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne hpi1_ne_n hpi1_ne_top
      have hi_good : i ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        omega
      change Nat.dist (q i) (q (i + 1)) ≤ 2
      simpa [hqi, hqi1] using putnam_2015_b5_good_cond hpgood i hi_good
  · change (Equiv.swap n (n + 1) * p) (n - 1) = n - 1
    rw [Equiv.Perm.mul_apply, hpred]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · change (Equiv.swap n (n + 1) * p) n = n
    rw [Equiv.Perm.mul_apply, hpn', Equiv.swap_apply_right]

private lemma putnam_2015_b5_swap_top_left_twice (n : ℕ) (p : Equiv.Perm ℕ) :
    Equiv.swap n (n + 1) * (Equiv.swap n (n + 1) * p) = p := by
  rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

private lemma putnam_2015_b5_card_V_succ (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_V (n + 1)) = #(putnam_2015_b5_U n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_U n) (t := putnam_2015_b5_V (n + 1))
    (fun p _ => Equiv.swap n (n + 1) * p) ?_ ?_ ?_
  · intro p hp
    exact putnam_2015_b5_swap_top_U_mem_V_succ n hn hp
  · intro a _ b _ hEq
    exact mul_left_cancel hEq
  · intro p hp
    refine ⟨Equiv.swap n (n + 1) * p,
      putnam_2015_b5_swap_top_V_succ_mem_U n hn hp, ?_⟩
    exact putnam_2015_b5_swap_top_left_twice n p

private lemma putnam_2015_b5_reverse_W_mem_W_succ (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_W n) :
    p * putnam_2015_b5_reversePerm n ∈ putnam_2015_b5_W (n + 1) := by
  classical
  rw [putnam_2015_b5_W] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hfirst, hpred, hlast⟩
  let q : Equiv.Perm ℕ := p * putnam_2015_b5_reversePerm n
  have hqgoodn : q ∈ putnam_2015_b5_goodPerms n :=
    putnam_2015_b5_reverse_good_mem hpgood
  have hq1 : q 1 = n := by
    change (p * putnam_2015_b5_reversePerm n) 1 = n
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem (by
        rw [Finset.mem_Icc]
        omega)]
    simpa [show n + 1 - 1 = n by omega] using hlast
  have hqn : q n = n - 1 := by
    change (p * putnam_2015_b5_reversePerm n) n = n - 1
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem (by
        rw [Finset.mem_Icc]
        omega)]
    simpa [show n + 1 - n = 1 by omega] using hfirst
  have hqtop : q (n + 1) = n + 1 := by
    change (p * putnam_2015_b5_reversePerm n) (n + 1) = n + 1
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_notMem (by
        rw [Finset.mem_Icc]
        omega)]
    exact putnam_2015_b5_perm_fix_of_notMem
      (putnam_2015_b5_good_mem_perms hpgood) (by
        rw [Finset.mem_Icc]
        omega)
  rw [putnam_2015_b5_W]
  simp only [Finset.mem_filter]
  refine ⟨putnam_2015_b5_good_succ_of_last_eq_pred hqgoodn hqn, ?_, ?_, hqtop⟩
  · simpa [show n + 1 - 1 = n by omega] using hq1
  · simpa [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] using hqn

private lemma putnam_2015_b5_second_of_mem_W_succ (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_W (n + 1)) :
    p 2 = n - 2 := by
  classical
  rw [putnam_2015_b5_W] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hfirst, hpn, htop⟩
  have hfirst' : p 1 = n := by
    simpa [show n + 1 - 1 = n by omega] using hfirst
  have hpn' : p n = n - 1 := by
    simpa [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] using hpn
  have htop' : p (n + 1) = n + 1 := by
    simpa using htop
  have hadj : Nat.dist (p 1) (p (1 + 1)) ≤ 2 :=
    putnam_2015_b5_good_cond hpgood 1 (by
      rw [Finset.mem_Icc]
      omega)
  have hmem : p 2 ∈ Finset.Icc 1 (n + 1) :=
    putnam_2015_b5_perm_maps_Icc
      (putnam_2015_b5_good_mem_perms hpgood) (by
        rw [Finset.mem_Icc]
        omega)
  have hne_n : p 2 ≠ n := by
    intro h
    have : 2 = 1 := p.injective (h.trans hfirst'.symm)
    omega
  have hne_pred : p 2 ≠ n - 1 := by
    intro h
    have : 2 = n := p.injective (h.trans hpn'.symm)
    omega
  have hne_top : p 2 ≠ n + 1 := by
    intro h
    have : 2 = n + 1 := p.injective (h.trans htop'.symm)
    omega
  rw [hfirst'] at hadj
  change Nat.dist n (p 2) ≤ 2 at hadj
  rw [Finset.mem_Icc] at hmem
  unfold Nat.dist at hadj
  omega

private lemma putnam_2015_b5_reverse_W_succ_mem_W (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_W (n + 1)) :
    p * putnam_2015_b5_reversePerm n ∈ putnam_2015_b5_W n := by
  classical
  rw [putnam_2015_b5_W] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgoodSucc, hfirst, hpn, htop⟩
  have hfirst' : p 1 = n := by
    simpa [show n + 1 - 1 = n by omega] using hfirst
  have hpn' : p n = n - 1 := by
    simpa [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] using hpn
  have htop' : p (n + 1) = n + 1 := by
    simpa using htop
  have hsecond : p 2 = n - 2 :=
    putnam_2015_b5_second_of_mem_W_succ n hn (p := p) (by
      rw [putnam_2015_b5_W]
      simp only [Finset.mem_filter]
      exact ⟨hpgoodSucc, hfirst, hpn, htop⟩)
  have hpgood : p ∈ putnam_2015_b5_goodPerms n :=
    putnam_2015_b5_good_of_succ_fix_top hpgoodSucc htop'
  let q : Equiv.Perm ℕ := p * putnam_2015_b5_reversePerm n
  have hq1 : q 1 = n - 1 := by
    change (p * putnam_2015_b5_reversePerm n) 1 = n - 1
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem (by
        rw [Finset.mem_Icc]
        omega)]
    simpa [show n + 1 - 1 = n by omega] using hpn'
  have hqpred : q (n - 1) = n - 2 := by
    change (p * putnam_2015_b5_reversePerm n) (n - 1) = n - 2
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem (by
        rw [Finset.mem_Icc]
        omega)]
    simpa [show n + 1 - (n - 1) = 2 by omega] using hsecond
  have hqlast : q n = n := by
    change (p * putnam_2015_b5_reversePerm n) n = n
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem (by
        rw [Finset.mem_Icc]
        omega)]
    simpa [show n + 1 - n = 1 by omega] using hfirst'
  rw [putnam_2015_b5_W]
  simp only [Finset.mem_filter]
  exact ⟨putnam_2015_b5_reverse_good_mem hpgood, hq1, hqpred, hqlast⟩

private lemma putnam_2015_b5_card_W_succ (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_W (n + 1)) = #(putnam_2015_b5_W n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_W n) (t := putnam_2015_b5_W (n + 1))
    (fun p _ => p * putnam_2015_b5_reversePerm n) ?_ ?_ ?_
  · intro p hp
    exact putnam_2015_b5_reverse_W_mem_W_succ n hn hp
  · intro a _ b _ hEq
    exact mul_right_cancel hEq
  · intro p hp
    refine ⟨p * putnam_2015_b5_reversePerm n,
      putnam_2015_b5_reverse_W_succ_mem_W n hn hp, ?_⟩
    change (p * putnam_2015_b5_reversePerm n) * putnam_2015_b5_reversePerm n = p
    rw [mul_assoc, putnam_2015_b5_reversePerm_mul_self, mul_one]

private lemma putnam_2015_b5_pred_of_mem_T_succ (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_T (n + 1)) :
    p (n - 1) = n := by
  classical
  rw [putnam_2015_b5_T] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hfirst, hpn, htop⟩
  have hpn' : p n = n - 1 := by
    simpa [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] using hpn
  have htop' : p (n + 1) = n + 1 := by
    simpa using htop
  let k : ℕ := p.symm n
  have hkval : p k = n := by
    simp [k]
  have hpsymmem : p.symm ∈ permsOfFinset (Finset.Icc 1 (n + 1)) :=
    putnam_2015_b5_perm_symm_mem_permsOfFinset (putnam_2015_b5_good_mem_perms hpgood)
  have hk_mem : k ∈ Finset.Icc 1 (n + 1) := by
    exact putnam_2015_b5_perm_maps_Icc (p := p.symm) hpsymmem (by
      rw [Finset.mem_Icc]
      omega)
  have hk_ne_one : k ≠ 1 := by
    intro hk
    exact hfirst (by simpa [k, hk] using hkval)
  have hk_ne_n : k ≠ n := by
    intro hk
    have : n = n - 1 := by
      calc
        n = p k := hkval.symm
        _ = p n := by rw [hk]
        _ = n - 1 := hpn'
    omega
  have hk_ne_top : k ≠ n + 1 := by
    intro hk
    have : n = n + 1 := by
      calc
        n = p k := hkval.symm
        _ = p (n + 1) := by rw [hk]
        _ = n + 1 := htop'
    omega
  by_cases hkpred : k = n - 1
  · simpa [hkpred] using hkval
  · have hk_bounds : 2 ≤ k ∧ k ≤ n - 2 := by
      rw [Finset.mem_Icc] at hk_mem
      omega
    have hleft_good : Nat.dist (p (k - 1)) (p ((k - 1) + 1)) ≤ 2 :=
      putnam_2015_b5_good_cond hpgood (k - 1) (by
        rw [Finset.mem_Icc]
        omega)
    have hright_good : Nat.dist (p k) (p (k + 1)) ≤ 2 :=
      putnam_2015_b5_good_cond hpgood k (by
        rw [Finset.mem_Icc]
        omega)
    have hleft_mem : p (k - 1) ∈ Finset.Icc 1 (n + 1) :=
      putnam_2015_b5_perm_maps_Icc (putnam_2015_b5_good_mem_perms hpgood) (by
        rw [Finset.mem_Icc]
        omega)
    have hright_mem : p (k + 1) ∈ Finset.Icc 1 (n + 1) :=
      putnam_2015_b5_perm_maps_Icc (putnam_2015_b5_good_mem_perms hpgood) (by
        rw [Finset.mem_Icc]
        omega)
    have hleft_ne_n : p (k - 1) ≠ n := by
      intro h
      have : k - 1 = k := p.injective (h.trans hkval.symm)
      omega
    have hright_ne_n : p (k + 1) ≠ n := by
      intro h
      have : k + 1 = k := p.injective (h.trans hkval.symm)
      omega
    have hleft_ne_pred : p (k - 1) ≠ n - 1 := by
      intro h
      have : k - 1 = n := p.injective (h.trans hpn'.symm)
      omega
    have hright_ne_pred : p (k + 1) ≠ n - 1 := by
      intro h
      have : k + 1 = n := p.injective (h.trans hpn'.symm)
      omega
    have hleft_ne_top : p (k - 1) ≠ n + 1 := by
      intro h
      have : k - 1 = n + 1 := p.injective (h.trans htop'.symm)
      omega
    have hright_ne_top : p (k + 1) ≠ n + 1 := by
      intro h
      have : k + 1 = n + 1 := p.injective (h.trans htop'.symm)
      omega
    rw [show (k - 1) + 1 = k by omega, hkval] at hleft_good
    rw [hkval] at hright_good
    rw [Finset.mem_Icc] at hleft_mem hright_mem
    have hleft_eq : p (k - 1) = n - 2 := by
      unfold Nat.dist at hleft_good
      omega
    have hright_eq : p (k + 1) = n - 2 := by
      rw [Nat.dist_comm] at hright_good
      unfold Nat.dist at hright_good
      omega
    have : k - 1 = k + 1 := p.injective (hleft_eq.trans hright_eq.symm)
    omega

private lemma putnam_2015_b5_V_mem_T_succ (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_V n) :
    p ∈ putnam_2015_b5_T (n + 1) := by
  classical
  rw [putnam_2015_b5_V] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hpred, hlast⟩
  have hpmem := putnam_2015_b5_good_mem_perms hpgood
  have hfixTop : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem hpmem (by
      rw [Finset.mem_Icc]
      omega)
  rw [putnam_2015_b5_T]
  simp only [Finset.mem_filter]
  refine ⟨putnam_2015_b5_good_succ_of_last_eq_pred hpgood hlast, ?_, ?_, hfixTop⟩
  · intro hfirst
    have : 1 = n - 1 := p.injective (hfirst.trans hpred.symm)
    omega
  · simpa [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] using hlast

private lemma putnam_2015_b5_T_succ_mem_V (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_T (n + 1)) :
    p ∈ putnam_2015_b5_V n := by
  classical
  rw [putnam_2015_b5_T] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hfirst, hpn, htop⟩
  have hpn' : p n = n - 1 := by
    simpa [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] using hpn
  have htop' : p (n + 1) = n + 1 := by
    simpa using htop
  have hpred : p (n - 1) = n :=
    putnam_2015_b5_pred_of_mem_T_succ n hn (p := p) (by
      rw [putnam_2015_b5_T]
      simp only [Finset.mem_filter]
      exact ⟨hpgood, hfirst, hpn, htop⟩)
  rw [putnam_2015_b5_V]
  simp only [Finset.mem_filter]
  exact ⟨putnam_2015_b5_good_of_succ_fix_top hpgood htop', hpred, hpn'⟩

private lemma putnam_2015_b5_card_T_succ (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_T (n + 1)) = #(putnam_2015_b5_V n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_V n) (t := putnam_2015_b5_T (n + 1))
    (fun p _ => p) ?_ ?_ ?_
  · intro p hp
    exact putnam_2015_b5_V_mem_T_succ n hn hp
  · intro a _ b _ hEq
    exact hEq
  · intro p hp
    exact ⟨p, putnam_2015_b5_T_succ_mem_V n hn hp, rfl⟩

private noncomputable def putnam_2015_b5_S_terminal (n : ℕ) :
    Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_S (n + 1)).filter
    (fun p => p (n - 1) = n ∧ p n = n + 1)

private noncomputable def putnam_2015_b5_S_interior (n : ℕ) :
    Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_S (n + 1)).filter
    (fun p => ∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n ∧ p (i + 1) = n + 1)

private lemma putnam_2015_b5_S_exists_of_mem {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S n) :
    ∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n - 1 ∧ p (i + 1) = n := by
  classical
  have h :
      p ∈ putnam_2015_b5_goodPerms n ∧
        (∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n - 1 ∧ p (i + 1) = n) := by
    simpa [putnam_2015_b5_S] using hp
  exact h.2

private lemma putnam_2015_b5_S_interior_exists_of_mem {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S_interior n) :
    ∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n ∧ p (i + 1) = n + 1 := by
  classical
  have h :
      p ∈ putnam_2015_b5_S (n + 1) ∧
        (∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ p i = n ∧ p (i + 1) = n + 1) := by
    simpa [putnam_2015_b5_S_interior] using hp
  exact h.2

private noncomputable def putnam_2015_b5_S_wit {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S n) : ℕ :=
  Classical.choose (putnam_2015_b5_S_exists_of_mem hp)

private lemma putnam_2015_b5_S_wit_spec {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S n) :
    putnam_2015_b5_S_wit hp ∈ Finset.Ico 2 (n - 1) ∧
      p (putnam_2015_b5_S_wit hp) = n - 1 ∧
        p (putnam_2015_b5_S_wit hp + 1) = n := by
  classical
  exact Classical.choose_spec (putnam_2015_b5_S_exists_of_mem hp)

private noncomputable def putnam_2015_b5_S_interior_wit {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S_interior n) : ℕ :=
  Classical.choose (putnam_2015_b5_S_interior_exists_of_mem hp)

private lemma putnam_2015_b5_S_interior_wit_spec {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S_interior n) :
    putnam_2015_b5_S_interior_wit hp ∈ Finset.Ico 2 (n - 1) ∧
      p (putnam_2015_b5_S_interior_wit hp) = n ∧
        p (putnam_2015_b5_S_interior_wit hp + 1) = n + 1 := by
  classical
  exact Classical.choose_spec (putnam_2015_b5_S_interior_exists_of_mem hp)

private lemma putnam_2015_b5_witness_unique {p : Equiv.Perm ℕ} {i j a : ℕ}
    (hi : p i = a) (hj : p j = a) : i = j :=
  p.injective (hi.trans hj.symm)

private lemma putnam_2015_b5_S_wit_eq_of {n i : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S n)
    (_hi : i ∈ Finset.Ico 2 (n - 1)) (hpi : p i = n - 1) :
    putnam_2015_b5_S_wit hp = i := by
  have hspec := putnam_2015_b5_S_wit_spec hp
  exact putnam_2015_b5_witness_unique hspec.2.1 hpi

private lemma putnam_2015_b5_S_interior_wit_eq_of {n i : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_2015_b5_S_interior n)
    (_hi : i ∈ Finset.Ico 2 (n - 1)) (hpi : p i = n) :
    putnam_2015_b5_S_interior_wit hp = i := by
  have hspec := putnam_2015_b5_S_interior_wit_spec hp
  exact putnam_2015_b5_witness_unique hspec.2.1 hpi

private lemma putnam_2015_b5_swap_pred_top_mem_perms_Icc_succ (n : ℕ) (hn : 2 ≤ n) :
    (Equiv.swap (n - 1) (n + 1) : Equiv.Perm ℕ) ∈
      permsOfFinset (Finset.Icc 1 (n + 1)) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  rw [Equiv.swap_apply_def] at hx
  by_cases hxpred : x = n - 1
  · rw [hxpred, Finset.mem_Icc]
    omega
  · by_cases hxtop : x = n + 1
    · rw [hxtop, Finset.mem_Icc]
      omega
    · simp [hxpred, hxtop] at hx

private lemma putnam_2015_b5_swap_pred_top_V_mem_S_terminal (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_V n) :
    Equiv.swap (n - 1) (n + 1) * p ∈ putnam_2015_b5_S_terminal n := by
  classical
  rw [putnam_2015_b5_V] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨hpgood, hpred, hlast⟩
  have hpmem := putnam_2015_b5_good_mem_perms hpgood
  have hfixTop : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem hpmem (by
      rw [Finset.mem_Icc]
      omega)
  let q : Equiv.Perm ℕ := Equiv.swap (n - 1) (n + 1) * p
  have hqpred : q (n - 1) = n := by
    change (Equiv.swap (n - 1) (n + 1) * p) (n - 1) = n
    rw [Equiv.Perm.mul_apply, hpred]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hqlast : q n = n + 1 := by
    change (Equiv.swap (n - 1) (n + 1) * p) n = n + 1
    rw [Equiv.Perm.mul_apply, hlast, Equiv.swap_apply_left]
  have hqtop : q (n + 1) = n - 1 := by
    change (Equiv.swap (n - 1) (n + 1) * p) (n + 1) = n - 1
    rw [Equiv.Perm.mul_apply, hfixTop, Equiv.swap_apply_right]
  have hqgood : q ∈ putnam_2015_b5_goodPerms (n + 1) := by
    rw [putnam_2015_b5_goodPerms]
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · exact putnam_2015_b5_mul_mem_permsOfFinset
        (putnam_2015_b5_swap_pred_top_mem_perms_Icc_succ n (by omega))
        (putnam_2015_b5_mem_perms_Icc_succ_of_mem hpmem)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      by_cases hin : i = n
      · subst i
        rw [hqlast, hqtop]
        unfold Nat.dist
        omega
      · by_cases hipred : i = n - 1
        · subst i
          have hsucc : (n - 1) + 1 = n := by omega
          change Nat.dist (q (n - 1)) (q ((n - 1) + 1)) ≤ 2
          rw [hsucc, hqpred, hqlast]
          unfold Nat.dist
          omega
        · have hiold : i ∈ Finset.Icc 1 (n - 1) := by
            rw [Finset.mem_Icc]
            omega
          have hi_n : i ∈ Finset.Icc 1 n := by
            rw [Finset.mem_Icc]
            omega
          have hi1_n : i + 1 ∈ Finset.Icc 1 n := by
            rw [Finset.mem_Icc]
            omega
          have hpi_mem := putnam_2015_b5_perm_maps_Icc hpmem hi_n
          have hpi1_mem := putnam_2015_b5_perm_maps_Icc hpmem hi1_n
          have hpi_ne_pred : p i ≠ n - 1 := by
            intro h
            have : i = n := p.injective (h.trans hlast.symm)
            omega
          have hpi1_ne_pred : p (i + 1) ≠ n - 1 := by
            intro h
            have : i + 1 = n := p.injective (h.trans hlast.symm)
            omega
          have hpi_ne_top : p i ≠ n + 1 := by
            rw [Finset.mem_Icc] at hpi_mem
            omega
          have hpi1_ne_top : p (i + 1) ≠ n + 1 := by
            rw [Finset.mem_Icc] at hpi1_mem
            omega
          have hqi : q i = p i := by
            change (Equiv.swap (n - 1) (n + 1) * p) i = p i
            rw [Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_of_ne_of_ne hpi_ne_pred hpi_ne_top
          have hqi1 : q (i + 1) = p (i + 1) := by
            change (Equiv.swap (n - 1) (n + 1) * p) (i + 1) = p (i + 1)
            rw [Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_of_ne_of_ne hpi1_ne_pred hpi1_ne_top
          change Nat.dist (q i) (q (i + 1)) ≤ 2
          simpa [hqi, hqi1] using putnam_2015_b5_good_cond hpgood i hiold
  rw [putnam_2015_b5_S_terminal, putnam_2015_b5_S]
  simp only [Finset.mem_filter]
  refine ⟨⟨hqgood, ?_⟩, hqpred, hqlast⟩
  refine ⟨n - 1, ?_, hqpred, ?_⟩
  · rw [Finset.mem_Ico]
    omega
  · simpa [show (n - 1) + 1 = n by omega] using hqlast

private lemma putnam_2015_b5_top_value_of_S_terminal (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_S_terminal n) :
    p (n + 1) = n - 1 := by
  classical
  rw [putnam_2015_b5_S_terminal, putnam_2015_b5_S] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨⟨hpgood, _⟩, hpred, hlast⟩
  have hmem : p (n + 1) ∈ Finset.Icc 1 (n + 1) :=
    putnam_2015_b5_perm_maps_Icc
      (putnam_2015_b5_good_mem_perms hpgood) (by
        rw [Finset.mem_Icc]
        omega)
  have hadj : Nat.dist (p n) (p (n + 1)) ≤ 2 :=
    putnam_2015_b5_good_cond hpgood n (by
      rw [Finset.mem_Icc]
      omega)
  have hne_top : p (n + 1) ≠ n + 1 := by
    intro h
    have : n + 1 = n := p.injective (h.trans hlast.symm)
    omega
  have hne_n : p (n + 1) ≠ n := by
    intro h
    have : n + 1 = n - 1 := p.injective (h.trans hpred.symm)
    omega
  rw [hlast] at hadj
  rw [Finset.mem_Icc] at hmem
  unfold Nat.dist at hadj
  omega

private lemma putnam_2015_b5_swap_pred_top_S_terminal_mem_V (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_S_terminal n) :
    Equiv.swap (n - 1) (n + 1) * p ∈ putnam_2015_b5_V n := by
  classical
  rw [putnam_2015_b5_S_terminal, putnam_2015_b5_S] at hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨⟨hpgoodSucc, _⟩, hpred, hlast⟩
  have htop : p (n + 1) = n - 1 :=
    putnam_2015_b5_top_value_of_S_terminal n hn (p := p) (by
      rw [putnam_2015_b5_S_terminal, putnam_2015_b5_S]
      simp only [Finset.mem_filter]
      exact ⟨⟨hpgoodSucc, by assumption⟩, hpred, hlast⟩)
  let q : Equiv.Perm ℕ := Equiv.swap (n - 1) (n + 1) * p
  have hqfixTop : q (n + 1) = n + 1 := by
    change (Equiv.swap (n - 1) (n + 1) * p) (n + 1) = n + 1
    rw [Equiv.Perm.mul_apply, htop, Equiv.swap_apply_left]
  have hqpred : q (n - 1) = n := by
    change (Equiv.swap (n - 1) (n + 1) * p) (n - 1) = n
    rw [Equiv.Perm.mul_apply, hpred]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hqlast : q n = n - 1 := by
    change (Equiv.swap (n - 1) (n + 1) * p) n = n - 1
    rw [Equiv.Perm.mul_apply, hlast, Equiv.swap_apply_right]
  have hqmemN : q ∈ permsOfFinset (Finset.Icc 1 (n + 1)) :=
    putnam_2015_b5_mul_mem_permsOfFinset
      (putnam_2015_b5_swap_pred_top_mem_perms_Icc_succ n (by omega))
      (putnam_2015_b5_good_mem_perms hpgoodSucc)
  have hqmem : q ∈ permsOfFinset (Finset.Icc 1 n) :=
    putnam_2015_b5_mem_perms_Icc_of_fix_succ hqmemN hqfixTop
  rw [putnam_2015_b5_V]
  simp only [Finset.mem_filter]
  refine ⟨?_, hqpred, hqlast⟩
  rw [putnam_2015_b5_goodPerms]
  simp only [Finset.mem_filter]
  refine ⟨hqmem, ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  by_cases hipred : i = n - 1
  · subst i
    have hsucc : (n - 1) + 1 = n := by omega
    change Nat.dist (q (n - 1)) (q ((n - 1) + 1)) ≤ 2
    rw [hsucc, hqpred, hqlast]
    unfold Nat.dist
    omega
  · have hiN : i ∈ Finset.Icc 1 (n + 1) := by
      rw [Finset.mem_Icc]
      omega
    have hi1N : i + 1 ∈ Finset.Icc 1 (n + 1) := by
      rw [Finset.mem_Icc]
      omega
    have hpi_mem := putnam_2015_b5_perm_maps_Icc
      (putnam_2015_b5_good_mem_perms hpgoodSucc) hiN
    have hpi1_mem := putnam_2015_b5_perm_maps_Icc
      (putnam_2015_b5_good_mem_perms hpgoodSucc) hi1N
    have hpi_ne_pred : p i ≠ n - 1 := by
      intro h
      have : i = n + 1 := p.injective (h.trans htop.symm)
      omega
    have hpi1_ne_pred : p (i + 1) ≠ n - 1 := by
      intro h
      have : i + 1 = n + 1 := p.injective (h.trans htop.symm)
      omega
    have hpi_ne_top : p i ≠ n + 1 := by
      intro h
      have : i = n := p.injective (h.trans hlast.symm)
      omega
    have hpi1_ne_top : p (i + 1) ≠ n + 1 := by
      intro h
      have : i + 1 = n := p.injective (h.trans hlast.symm)
      omega
    have hqi : q i = p i := by
      change (Equiv.swap (n - 1) (n + 1) * p) i = p i
      rw [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne hpi_ne_pred hpi_ne_top
    have hqi1 : q (i + 1) = p (i + 1) := by
      change (Equiv.swap (n - 1) (n + 1) * p) (i + 1) = p (i + 1)
      rw [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne hpi1_ne_pred hpi1_ne_top
    have hi_good : i ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      omega
    change Nat.dist (q i) (q (i + 1)) ≤ 2
    simpa [hqi, hqi1] using putnam_2015_b5_good_cond hpgoodSucc i hi_good

private lemma putnam_2015_b5_card_S_terminal (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_S_terminal n) = #(putnam_2015_b5_V n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_V n) (t := putnam_2015_b5_S_terminal n)
    (fun p _ => Equiv.swap (n - 1) (n + 1) * p) ?_ ?_ ?_
  · intro p hp
    exact putnam_2015_b5_swap_pred_top_V_mem_S_terminal n hn hp
  · intro a _ b _ hEq
    exact mul_left_cancel hEq
  · intro p hp
    refine ⟨Equiv.swap (n - 1) (n + 1) * p,
      putnam_2015_b5_swap_pred_top_S_terminal_mem_V n hn hp, ?_⟩
    change Equiv.swap (n - 1) (n + 1) *
        (Equiv.swap (n - 1) (n + 1) * p) = p
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

private lemma putnam_2015_b5_S_not_terminal_eq_interior (n : ℕ) (hn : 3 ≤ n) :
    (putnam_2015_b5_S (n + 1)).filter
        (fun p => ¬(p (n - 1) = n ∧ p n = n + 1)) =
      putnam_2015_b5_S_interior n := by
  classical
  ext p
  rw [putnam_2015_b5_S_interior]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpS, hnot⟩
    rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, hpi, hpi1⟩
    have hiInterior : i ∈ Finset.Ico 2 (n - 1) := by
      rw [Finset.mem_Ico] at hi ⊢
      by_contra hbad
      have hi_eq : i = n - 1 := by omega
      apply hnot
      refine ⟨?_, ?_⟩
      · simpa [hi_eq] using hpi
      · simpa [hi_eq, show (n - 1) + 1 = n by omega] using hpi1
    exact ⟨hpS, i, hiInterior, hpi, hpi1⟩
  · rintro ⟨hpS, i, hi, hpi, hpi1⟩
    refine ⟨hpS, ?_⟩
    rintro ⟨hpred, _⟩
    have : i = n - 1 := p.injective (hpi.trans hpred.symm)
    rw [Finset.mem_Ico] at hi
    omega

private lemma putnam_2015_b5_card_S_succ_split (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_S (n + 1)) =
      #(putnam_2015_b5_S_terminal n) + #(putnam_2015_b5_S_interior n) := by
  classical
  let pred : Equiv.Perm ℕ → Prop := fun p => p (n - 1) = n ∧ p n = n + 1
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := putnam_2015_b5_S (n + 1)) (p := pred)
  have hnot :
      (putnam_2015_b5_S (n + 1)).filter (fun p => ¬pred p) =
        putnam_2015_b5_S_interior n := by
    simpa [pred] using putnam_2015_b5_S_not_terminal_eq_interior n hn
  have hterm :
      (putnam_2015_b5_S (n + 1)).filter pred =
        putnam_2015_b5_S_terminal n := by
    rfl
  rw [hterm, hnot] at hsplit
  exact hsplit.symm

private lemma putnam_2015_b5_cut_S_mem_S_succ (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1))
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n)
    (hpi : p i = n - 1) (hpi1 : p (i + 1) = n) :
    p * putnam_2015_b5_cutPerm n i hi ∈ putnam_2015_b5_S (n + 1) := by
  classical
  let q : Equiv.Perm ℕ := p * putnam_2015_b5_cutPerm n i hi
  have hpmem := putnam_2015_b5_good_mem_perms hp
  have hfixTop : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem hpmem (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)
  have hqgood : q ∈ putnam_2015_b5_goodPerms (n + 1) := by
    rw [putnam_2015_b5_goodPerms]
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · exact putnam_2015_b5_mul_mem_permsOfFinset
        (putnam_2015_b5_mem_perms_Icc_succ_of_mem hpmem)
        (putnam_2015_b5_cutPerm_mem_perms hi)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_mem : j ∈ Finset.Icc 1 (n + 1) := by
        rw [Finset.mem_Icc]
        omega
      have hj1_mem : j + 1 ∈ Finset.Icc 1 (n + 1) := by
        rw [Finset.mem_Icc]
        omega
      by_cases hbefore : j + 1 < n - i + 1
      · have hRj :
            putnam_2015_b5_cutPerm n i hi j = n + 1 - j := by
          rw [putnam_2015_b5_cutPerm_apply_mem hi hj_mem]
          unfold putnam_2015_b5_cutMap
          split_ifs <;> omega
        have hRj1 :
            putnam_2015_b5_cutPerm n i hi (j + 1) = n - j := by
          rw [putnam_2015_b5_cutPerm_apply_mem hi hj1_mem]
          unfold putnam_2015_b5_cutMap
          split_ifs; omega
        have hidx : n - j ∈ Finset.Icc 1 (n - 1) := by
          rw [Finset.mem_Icc]
          rw [Finset.mem_Ico] at hi
          omega
        have hgood := putnam_2015_b5_good_cond hp (n - j) hidx
        have hsucc : n - j + 1 = n + 1 - j := by omega
        change Nat.dist (q j) (q (j + 1)) ≤ 2
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRj, hRj1]
        rw [hsucc] at hgood
        simpa [Nat.dist_comm] using hgood
      · by_cases hprev : j + 1 = n - i + 1
        · have hRj :
              putnam_2015_b5_cutPerm n i hi j = i + 1 := by
            rw [putnam_2015_b5_cutPerm_apply_mem hi hj_mem]
            unfold putnam_2015_b5_cutMap
            split_ifs <;> omega
          have hRj1 :
              putnam_2015_b5_cutPerm n i hi (j + 1) = n + 1 := by
            rw [putnam_2015_b5_cutPerm_apply_mem hi hj1_mem]
            unfold putnam_2015_b5_cutMap
            split_ifs; omega
          change Nat.dist (q j) (q (j + 1)) ≤ 2
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRj, hRj1, hpi1, hfixTop]
          unfold Nat.dist
          omega
        · by_cases hcenter : j = n - i + 1
          · have hRj :
                putnam_2015_b5_cutPerm n i hi j = n + 1 := by
              rw [putnam_2015_b5_cutPerm_apply_mem hi hj_mem]
              unfold putnam_2015_b5_cutMap
              split_ifs <;> omega
            have hRj1 :
                putnam_2015_b5_cutPerm n i hi (j + 1) = i := by
              rw [putnam_2015_b5_cutPerm_apply_mem hi hj1_mem]
              unfold putnam_2015_b5_cutMap
              rw [if_neg (by omega), if_neg (by omega)]
              have hibounds := Finset.mem_Ico.mp hi
              omega
            change Nat.dist (q j) (q (j + 1)) ≤ 2
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRj, hRj1, hfixTop, hpi]
            unfold Nat.dist
            omega
          · have hafter : n - i + 1 < j := by omega
            have hRj :
                putnam_2015_b5_cutPerm n i hi j = n + 2 - j := by
              rw [putnam_2015_b5_cutPerm_apply_mem hi hj_mem]
              unfold putnam_2015_b5_cutMap
              split_ifs <;> omega
            have hRj1 :
                putnam_2015_b5_cutPerm n i hi (j + 1) = n + 1 - j := by
              rw [putnam_2015_b5_cutPerm_apply_mem hi hj1_mem]
              unfold putnam_2015_b5_cutMap
              split_ifs; omega
            have hidx : n + 1 - j ∈ Finset.Icc 1 (n - 1) := by
              rw [Finset.mem_Icc]
              rw [Finset.mem_Ico] at hi
              omega
            have hgood := putnam_2015_b5_good_cond hp (n + 1 - j) hidx
            have hsucc : n + 1 - j + 1 = n + 2 - j := by omega
            change Nat.dist (q j) (q (j + 1)) ≤ 2
            rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRj, hRj1]
            rw [hsucc] at hgood
            simpa [Nat.dist_comm] using hgood
  have hwit_mem : n - i ∈ Finset.Ico 2 n := by
    rw [Finset.mem_Ico]
    rw [Finset.mem_Ico] at hi
    omega
  have hRwit :
      putnam_2015_b5_cutPerm n i hi (n - i) = i + 1 := by
    rw [putnam_2015_b5_cutPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)]
    unfold putnam_2015_b5_cutMap
    rw [if_pos (by omega)]
    have hibounds := Finset.mem_Ico.mp hi
    omega
  have hRwit1 :
      putnam_2015_b5_cutPerm n i hi ((n - i) + 1) = n + 1 := by
    rw [putnam_2015_b5_cutPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)]
    unfold putnam_2015_b5_cutMap
    split_ifs <;> omega
  have hqwit : q (n - i) = n := by
    change (p * putnam_2015_b5_cutPerm n i hi) (n - i) = n
    rw [Equiv.Perm.mul_apply, hRwit, hpi1]
  have hqwit1 : q ((n - i) + 1) = n + 1 := by
    change (p * putnam_2015_b5_cutPerm n i hi) ((n - i) + 1) = n + 1
    rw [Equiv.Perm.mul_apply, hRwit1, hfixTop]
  rw [putnam_2015_b5_S]
  simp only [Finset.mem_filter]
  exact ⟨hqgood, n - i, hwit_mem, hqwit, hqwit1⟩

private lemma putnam_2015_b5_cut_S_mem_S_interior (n i : ℕ)
    (hi : i ∈ Finset.Ico 2 (n - 1))
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n)
    (hpi : p i = n - 1) (hpi1 : p (i + 1) = n) :
    p * putnam_2015_b5_cutPerm n i hi ∈ putnam_2015_b5_S_interior n := by
  classical
  let q : Equiv.Perm ℕ := p * putnam_2015_b5_cutPerm n i hi
  have hqS : q ∈ putnam_2015_b5_S (n + 1) :=
    putnam_2015_b5_cut_S_mem_S_succ n i hi hp hpi hpi1
  have hwit_mem : n - i ∈ Finset.Ico 2 (n - 1) := by
    rw [Finset.mem_Ico]
    rw [Finset.mem_Ico] at hi
    omega
  have hfixTop : p (n + 1) = n + 1 :=
    putnam_2015_b5_perm_fix_of_notMem (putnam_2015_b5_good_mem_perms hp) (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)
  have hRwit :
      putnam_2015_b5_cutPerm n i hi (n - i) = i + 1 := by
    rw [putnam_2015_b5_cutPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)]
    unfold putnam_2015_b5_cutMap
    rw [if_pos (by omega)]
    have hibounds := Finset.mem_Ico.mp hi
    omega
  have hRwit1 :
      putnam_2015_b5_cutPerm n i hi ((n - i) + 1) = n + 1 := by
    rw [putnam_2015_b5_cutPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)]
    unfold putnam_2015_b5_cutMap
    split_ifs <;> omega
  have hqwit : q (n - i) = n := by
    change (p * putnam_2015_b5_cutPerm n i hi) (n - i) = n
    rw [Equiv.Perm.mul_apply, hRwit, hpi1]
  have hqwit1 : q ((n - i) + 1) = n + 1 := by
    change (p * putnam_2015_b5_cutPerm n i hi) ((n - i) + 1) = n + 1
    rw [Equiv.Perm.mul_apply, hRwit1, hfixTop]
  rw [putnam_2015_b5_S_interior]
  simp only [Finset.mem_filter]
  exact ⟨hqS, n - i, hwit_mem, hqwit, hqwit1⟩

private lemma putnam_2015_b5_next_of_S_succ_interior (n j : ℕ)
    (hj : j ∈ Finset.Ico 2 (n - 1))
    {q : Equiv.Perm ℕ} (hq : q ∈ putnam_2015_b5_goodPerms (n + 1))
    (hqj : q j = n) (hqj1 : q (j + 1) = n + 1) :
    q (j + 2) = n - 1 := by
  classical
  have hj2_mem : j + 2 ∈ Finset.Icc 1 (n + 1) := by
    rw [Finset.mem_Icc]
    rw [Finset.mem_Ico] at hj
    omega
  have himage := putnam_2015_b5_perm_maps_Icc
    (putnam_2015_b5_good_mem_perms hq) hj2_mem
  have hadj : Nat.dist (q (j + 1)) (q ((j + 1) + 1)) ≤ 2 :=
    putnam_2015_b5_good_cond hq (j + 1) (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hj
      omega)
  have hne_top : q (j + 2) ≠ n + 1 := by
    intro h
    have : j + 2 = j + 1 := q.injective (h.trans hqj1.symm)
    omega
  have hne_n : q (j + 2) ≠ n := by
    intro h
    have : j + 2 = j := q.injective (h.trans hqj.symm)
    omega
  rw [show (j + 1) + 1 = j + 2 by omega, hqj1] at hadj
  rw [Finset.mem_Icc] at himage
  unfold Nat.dist at hadj
  omega

private lemma putnam_2015_b5_cutInv_S_succ_mem_S (n i j : ℕ)
    (hj : j ∈ Finset.Ico 2 (n - 1)) (hi : i ∈ Finset.Ico 2 (n - 1))
    (hij : i = n - j)
    {q : Equiv.Perm ℕ} (hq : q ∈ putnam_2015_b5_goodPerms (n + 1))
    (hqj : q j = n) (hqj1 : q (j + 1) = n + 1) :
    q * putnam_2015_b5_cutInvPerm n i hi ∈ putnam_2015_b5_S n := by
  classical
  let p : Equiv.Perm ℕ := q * putnam_2015_b5_cutInvPerm n i hi
  have hqj2 : q (j + 2) = n - 1 :=
    putnam_2015_b5_next_of_S_succ_interior n j hj hq hqj hqj1
  have hInvTop : putnam_2015_b5_cutInvPerm n i hi (n + 1) = j + 1 := by
    rw [putnam_2015_b5_cutInvPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      omega)]
    unfold putnam_2015_b5_cutInvMap
    rw [if_neg (by
      rw [Finset.mem_Ico] at hi
      omega), if_pos rfl]
    rw [hij]
    have hjbounds := Finset.mem_Ico.mp hj
    omega
  have hpfixTop : p (n + 1) = n + 1 := by
    change (q * putnam_2015_b5_cutInvPerm n i hi) (n + 1) = n + 1
    rw [Equiv.Perm.mul_apply, hInvTop, hqj1]
  have hInvI : putnam_2015_b5_cutInvPerm n i hi i = j + 2 := by
    rw [putnam_2015_b5_cutInvPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)]
    unfold putnam_2015_b5_cutInvMap
    rw [if_pos (by omega)]
    rw [hij]
    rw [Finset.mem_Ico] at hj
    omega
  have hInvI1 : putnam_2015_b5_cutInvPerm n i hi (i + 1) = j := by
    rw [putnam_2015_b5_cutInvPerm_apply_mem hi (by
      rw [Finset.mem_Icc]
      rw [Finset.mem_Ico] at hi
      omega)]
    unfold putnam_2015_b5_cutInvMap
    rw [if_neg (by omega), if_neg (by
      rw [Finset.mem_Ico] at hi
      omega)]
    rw [hij]
    rw [Finset.mem_Ico] at hj
    omega
  have hpi : p i = n - 1 := by
    change (q * putnam_2015_b5_cutInvPerm n i hi) i = n - 1
    rw [Equiv.Perm.mul_apply, hInvI, hqj2]
  have hpi1 : p (i + 1) = n := by
    change (q * putnam_2015_b5_cutInvPerm n i hi) (i + 1) = n
    rw [Equiv.Perm.mul_apply, hInvI1, hqj]
  have hpmemN : p ∈ permsOfFinset (Finset.Icc 1 (n + 1)) :=
    putnam_2015_b5_mul_mem_permsOfFinset
      (putnam_2015_b5_good_mem_perms hq)
      (putnam_2015_b5_cutInvPerm_mem_perms hi)
  have hpmem : p ∈ permsOfFinset (Finset.Icc 1 n) :=
    putnam_2015_b5_mem_perms_Icc_of_fix_succ hpmemN hpfixTop
  have hpgood : p ∈ putnam_2015_b5_goodPerms n := by
    rw [putnam_2015_b5_goodPerms]
    simp only [Finset.mem_filter]
    refine ⟨hpmem, ?_⟩
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_mem : k ∈ Finset.Icc 1 (n + 1) := by
      rw [Finset.mem_Icc]
      omega
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (n + 1) := by
      rw [Finset.mem_Icc]
      omega
    by_cases hlt : k < i
    · have hRk :
          putnam_2015_b5_cutInvPerm n i hi k = n + 2 - k := by
        rw [putnam_2015_b5_cutInvPerm_apply_mem hi hk_mem]
        unfold putnam_2015_b5_cutInvMap
        rw [if_pos (by omega)]
      have hRk1 :
          putnam_2015_b5_cutInvPerm n i hi (k + 1) = n + 1 - k := by
        rw [putnam_2015_b5_cutInvPerm_apply_mem hi hk1_mem]
        unfold putnam_2015_b5_cutInvMap
        rw [if_pos (by omega)]
        omega
      have hidx : n + 1 - k ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc]
        rw [Finset.mem_Ico] at hi
        omega
      have hgood := putnam_2015_b5_good_cond hq (n + 1 - k) hidx
      have hsucc : n + 1 - k + 1 = n + 2 - k := by omega
      change Nat.dist (p k) (p (k + 1)) ≤ 2
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRk, hRk1]
      rw [hsucc] at hgood
      simpa [Nat.dist_comm] using hgood
    · by_cases heq : k = i
      · subst k
        change Nat.dist (p i) (p (i + 1)) ≤ 2
        rw [hpi, hpi1]
        unfold Nat.dist
        omega
      · have hgt : i < k := by omega
        have hRk :
            putnam_2015_b5_cutInvPerm n i hi k = n + 1 - k := by
          rw [putnam_2015_b5_cutInvPerm_apply_mem hi hk_mem]
          unfold putnam_2015_b5_cutInvMap
          rw [if_neg (by omega), if_neg (by
            rw [Finset.mem_Ico] at hi
            omega)]
        have hRk1 :
            putnam_2015_b5_cutInvPerm n i hi (k + 1) = n - k := by
          rw [putnam_2015_b5_cutInvPerm_apply_mem hi hk1_mem]
          unfold putnam_2015_b5_cutInvMap
          rw [if_neg (by omega), if_neg (by
            rw [Finset.mem_Ico] at hi
            omega)]
          omega
        have hidx : n - k ∈ Finset.Icc 1 n := by
          rw [Finset.mem_Icc]
          rw [Finset.mem_Ico] at hi
          omega
        have hgood := putnam_2015_b5_good_cond hq (n - k) hidx
        have hsucc : n - k + 1 = n + 1 - k := by omega
        change Nat.dist (p k) (p (k + 1)) ≤ 2
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hRk, hRk1]
        rw [hsucc] at hgood
        simpa [Nat.dist_comm] using hgood
  rw [putnam_2015_b5_S]
  simp only [Finset.mem_filter]
  exact ⟨hpgood, i, hi, hpi, hpi1⟩

private lemma putnam_2015_b5_card_S_interior (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_S_interior n) = #(putnam_2015_b5_S n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_S n) (t := putnam_2015_b5_S_interior n)
    (fun p hp =>
      p * putnam_2015_b5_cutPerm n (putnam_2015_b5_S_wit hp)
        (putnam_2015_b5_S_wit_spec hp).1) ?_ ?_ ?_
  · intro p hp
    have hspec := putnam_2015_b5_S_wit_spec hp
    exact putnam_2015_b5_cut_S_mem_S_interior n (putnam_2015_b5_S_wit hp)
      hspec.1 (putnam_2015_b5_mem_S_good hp) hspec.2.1 hspec.2.2
  · intro a ha b hb hEq
    let ia := putnam_2015_b5_S_wit ha
    let ib := putnam_2015_b5_S_wit hb
    have hsa := putnam_2015_b5_S_wit_spec ha
    have hsb := putnam_2015_b5_S_wit_spec hb
    have hfixA : a (n + 1) = n + 1 :=
      putnam_2015_b5_perm_fix_of_notMem
        (putnam_2015_b5_good_mem_perms (putnam_2015_b5_mem_S_good ha)) (by
          rw [Finset.mem_Icc]
          omega)
    have hfixB : b (n + 1) = n + 1 :=
      putnam_2015_b5_perm_fix_of_notMem
        (putnam_2015_b5_good_mem_perms (putnam_2015_b5_mem_S_good hb)) (by
          rw [Finset.mem_Icc]
          omega)
    have hTopA :
        (a * putnam_2015_b5_cutPerm n ia hsa.1) ((n - ia) + 1) = n + 1 := by
      rw [Equiv.Perm.mul_apply, putnam_2015_b5_cutPerm_apply_wit_succ hsa.1, hfixA]
    have hTopB :
        (b * putnam_2015_b5_cutPerm n ib hsb.1) ((n - ib) + 1) = n + 1 := by
      rw [Equiv.Perm.mul_apply, putnam_2015_b5_cutPerm_apply_wit_succ hsb.1, hfixB]
    have hEq' :
        a * putnam_2015_b5_cutPerm n ia hsa.1 =
          b * putnam_2015_b5_cutPerm n ib hsb.1 := by
      simpa [ia, ib] using hEq
    have hpos :
        (n - ia) + 1 = (n - ib) + 1 := by
      apply (a * putnam_2015_b5_cutPerm n ia hsa.1).injective
      calc
        (a * putnam_2015_b5_cutPerm n ia hsa.1) ((n - ia) + 1) = n + 1 := hTopA
        _ = (b * putnam_2015_b5_cutPerm n ib hsb.1) ((n - ib) + 1) := hTopB.symm
        _ = (a * putnam_2015_b5_cutPerm n ia hsa.1) ((n - ib) + 1) := by
          rw [hEq']
    have hib : ia = ib := by
      have hsa_mem := hsa.1
      have hsb_mem := hsb.1
      rw [Finset.mem_Ico] at hsa_mem hsb_mem
      omega
    have hwit_ab : putnam_2015_b5_S_wit ha = putnam_2015_b5_S_wit hb := by
      simpa [ia, ib] using hib
    have hcut :
        putnam_2015_b5_cutPerm n (putnam_2015_b5_S_wit hb) hsb.1 =
          putnam_2015_b5_cutPerm n (putnam_2015_b5_S_wit ha) hsa.1 :=
      putnam_2015_b5_cutPerm_eq_of_eq hwit_ab.symm hsb.1 hsa.1
    rw [hcut] at hEq'
    exact mul_right_cancel hEq'
  · intro q hq
    let j := putnam_2015_b5_S_interior_wit hq
    have hjs := putnam_2015_b5_S_interior_wit_spec hq
    have hi : n - j ∈ Finset.Ico 2 (n - 1) := by
      rw [Finset.mem_Ico]
      rw [Finset.mem_Ico] at hjs
      omega
    have hqS : q ∈ putnam_2015_b5_S (n + 1) := by
      have h :
          q ∈ putnam_2015_b5_S (n + 1) ∧
            (∃ i, i ∈ Finset.Ico 2 (n - 1) ∧ q i = n ∧ q (i + 1) = n + 1) := by
        simpa [putnam_2015_b5_S_interior] using hq
      exact h.1
    let p : Equiv.Perm ℕ := q * putnam_2015_b5_cutInvPerm n (n - j) hi
    have hpS : p ∈ putnam_2015_b5_S n :=
      putnam_2015_b5_cutInv_S_succ_mem_S n (n - j) j hjs.1 hi rfl
        (putnam_2015_b5_mem_S_good hqS) hjs.2.1 hjs.2.2
    refine ⟨p, hpS, ?_⟩
    have hqj2 : q (j + 2) = n - 1 :=
      putnam_2015_b5_next_of_S_succ_interior n j hjs.1
        (putnam_2015_b5_mem_S_good hqS) hjs.2.1 hjs.2.2
    have hInvI :
        putnam_2015_b5_cutInvPerm n (n - j) hi (n - j) = j + 2 := by
      rw [putnam_2015_b5_cutInvPerm_apply_wit hi]
      rw [Finset.mem_Ico] at hjs
      omega
    have hp_i : p (n - j) = n - 1 := by
      change (q * putnam_2015_b5_cutInvPerm n (n - j) hi) (n - j) = n - 1
      rw [Equiv.Perm.mul_apply, hInvI, hqj2]
    have hwit_eq :
        putnam_2015_b5_S_wit hpS = n - j :=
      putnam_2015_b5_S_wit_eq_of hpS hi hp_i
    change
      p * putnam_2015_b5_cutPerm n (putnam_2015_b5_S_wit hpS)
          (putnam_2015_b5_S_wit_spec hpS).1 = q
    have hcut :
        putnam_2015_b5_cutPerm n (putnam_2015_b5_S_wit hpS)
            (putnam_2015_b5_S_wit_spec hpS).1 =
          putnam_2015_b5_cutPerm n (n - j) hi := by
      exact putnam_2015_b5_cutPerm_eq_of_eq hwit_eq
        (putnam_2015_b5_S_wit_spec hpS).1 hi
    rw [hcut]
    change (q * putnam_2015_b5_cutInvPerm n (n - j) hi) *
        putnam_2015_b5_cutPerm n (n - j) hi = q
    rw [mul_assoc, putnam_2015_b5_cutInv_mul_cut n (n - j) hi, mul_one]

private lemma putnam_2015_b5_card_S_succ (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_S (n + 1)) =
      #(putnam_2015_b5_V n) + #(putnam_2015_b5_S n) := by
  rw [putnam_2015_b5_card_S_succ_split n hn,
    putnam_2015_b5_card_S_terminal n hn, putnam_2015_b5_card_S_interior n hn]

private def putnam_2015_b5_orientedPred (n : ℕ) (p : Equiv.Perm ℕ) : Prop :=
  p ∈ putnam_2015_b5_U n ∨ p ∈ putnam_2015_b5_V n ∨
    p ∈ putnam_2015_b5_W n ∨ p ∈ putnam_2015_b5_T n ∨ p ∈ putnam_2015_b5_S n

private noncomputable def putnam_2015_b5_orientedSet (n : ℕ) :
    Finset (Equiv.Perm ℕ) := by
  classical
  exact (((putnam_2015_b5_U n ∪ putnam_2015_b5_V n) ∪ putnam_2015_b5_W n) ∪
      putnam_2015_b5_T n) ∪ putnam_2015_b5_S n

private lemma putnam_2015_b5_mem_orientedSet_iff {n : ℕ} {p : Equiv.Perm ℕ} :
    p ∈ putnam_2015_b5_orientedSet n ↔ putnam_2015_b5_orientedPred n p := by
  classical
  simp [putnam_2015_b5_orientedSet, putnam_2015_b5_orientedPred]

private lemma putnam_2015_b5_oriented_good {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : putnam_2015_b5_orientedPred n p) :
    p ∈ putnam_2015_b5_goodPerms n := by
  rcases hp with hpU | hpV | hpW | hpT | hpS
  · exact putnam_2015_b5_mem_U_good hpU
  · exact putnam_2015_b5_mem_V_good hpV
  · exact putnam_2015_b5_mem_W_good hpW
  · exact putnam_2015_b5_mem_T_good hpT
  · exact putnam_2015_b5_mem_S_good hpS

private lemma putnam_2015_b5_oriented_of_last_top (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n) (hpn : p n = n) :
    putnam_2015_b5_orientedPred n p := by
  classical
  rcases putnam_2015_b5_last_pred_of_good_last hn hp hpn with hpred | hpred
  · left
    rw [putnam_2015_b5_U]
    simp only [Finset.mem_filter]
    exact ⟨hp, hpred, hpn⟩
  · right
    right
    by_cases hfirst : p 1 = n - 1
    · left
      rw [putnam_2015_b5_W]
      simp only [Finset.mem_filter]
      exact ⟨hp, hfirst, hpred, hpn⟩
    · right
      left
      rw [putnam_2015_b5_T]
      simp only [Finset.mem_filter]
      exact ⟨hp, hfirst, hpred, hpn⟩

private lemma putnam_2015_b5_top_right_neighbor_cases {n k : ℕ}
    (hn : 3 ≤ n) {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n)
    (hk : k ∈ Finset.Icc 1 (n - 1)) (hpk : p k = n) :
    p (k + 1) = n - 1 ∨ p (k + 1) = n - 2 := by
  have hk1_mem : k + 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have himage :=
    putnam_2015_b5_perm_maps_Icc (p := p) (putnam_2015_b5_good_mem_perms hp) hk1_mem
  have hadj := putnam_2015_b5_good_cond hp k hk
  have hne : p (k + 1) ≠ n := by
    intro h
    have : k + 1 = k := p.injective (h.trans hpk.symm)
    omega
  rw [hpk] at hadj
  rw [Finset.mem_Icc] at himage
  rw [Nat.dist_comm] at hadj
  rw [Nat.dist_eq_sub_of_le himage.2] at hadj
  omega

private lemma putnam_2015_b5_top_left_neighbor_cases {n k : ℕ}
    (hn : 3 ≤ n) {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n)
    (hk : k ∈ Finset.Icc 2 n) (hpk : p k = n) :
    p (k - 1) = n - 1 ∨ p (k - 1) = n - 2 := by
  have hkpred : k - 1 ∈ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have hkpred_mem : k - 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at hk ⊢
    omega
  have himage :=
    putnam_2015_b5_perm_maps_Icc (p := p) (putnam_2015_b5_good_mem_perms hp) hkpred_mem
  have hadj := putnam_2015_b5_good_cond hp (k - 1) hkpred
  have hne : p (k - 1) ≠ n := by
    intro h
    have : k - 1 = k := p.injective (h.trans hpk.symm)
    have hk_bounds := Finset.mem_Icc.mp hk
    omega
  have hsucc : (k - 1) + 1 = k := by
    rw [Finset.mem_Icc] at hk
    omega
  rw [hsucc] at hadj
  rw [hpk] at hadj
  rw [Finset.mem_Icc] at himage
  rw [Nat.dist_eq_sub_of_le himage.2] at hadj
  omega

private lemma putnam_2015_b5_top_internal_neighbor_cases {n k : ℕ}
    (hn : 3 ≤ n) {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n)
    (hk : k ∈ Finset.Icc 2 (n - 1)) (hpk : p k = n) :
    (p (k - 1) = n - 1 ∧ p (k + 1) = n - 2) ∨
      (p (k - 1) = n - 2 ∧ p (k + 1) = n - 1) := by
  have hleft := putnam_2015_b5_top_left_neighbor_cases hn hp
    (k := k) (by
      rw [Finset.mem_Icc] at hk ⊢
      omega) hpk
  have hright := putnam_2015_b5_top_right_neighbor_cases hn hp
    (k := k) (by
      rw [Finset.mem_Icc] at hk ⊢
      omega) hpk
  rcases hleft with hleft | hleft <;> rcases hright with hright | hright
  · have : k - 1 = k + 1 := p.injective (hleft.trans hright.symm)
    omega
  · exact Or.inl ⟨hleft, hright⟩
  · exact Or.inr ⟨hleft, hright⟩
  · have : k - 1 = k + 1 := p.injective (hleft.trans hright.symm)
    omega

private lemma putnam_2015_b5_oriented_or_reverse (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hp : p ∈ putnam_2015_b5_goodPerms n) :
    putnam_2015_b5_orientedPred n p ∨
      putnam_2015_b5_orientedPred n (p * putnam_2015_b5_reversePerm n) := by
  classical
  let k : ℕ := p.symm n
  have hpk : p k = n := by
    simp [k]
  have hpsymmem : p.symm ∈ permsOfFinset (Finset.Icc 1 n) :=
    putnam_2015_b5_perm_symm_mem_permsOfFinset (putnam_2015_b5_good_mem_perms hp)
  have hk_mem : k ∈ Finset.Icc 1 n := by
    exact putnam_2015_b5_perm_maps_Icc (p := p.symm) hpsymmem (by
      rw [Finset.mem_Icc]
      omega)
  by_cases hklast : k = n
  · left
    exact putnam_2015_b5_oriented_of_last_top n hn hp (by simpa [k, hklast] using hpk)
  by_cases hkfirst : k = 1
  · right
    have hqgood := putnam_2015_b5_reverse_good_mem hp
    have hqn : (p * putnam_2015_b5_reversePerm n) n = n := by
      rw [Equiv.Perm.mul_apply,
        putnam_2015_b5_reversePerm_apply_mem (by
          rw [Finset.mem_Icc]
          omega)]
      simpa [k, hkfirst, show n + 1 - n = 1 by omega] using hpk
    exact putnam_2015_b5_oriented_of_last_top n hn hqgood hqn
  have hk_internal : k ∈ Finset.Icc 2 (n - 1) := by
    rw [Finset.mem_Icc] at hk_mem ⊢
    omega
  rcases putnam_2015_b5_top_internal_neighbor_cases hn hp hk_internal hpk with hprev | hnext
  · rcases hprev with ⟨hleft, hright⟩
    by_cases hk_two : k = 2
    · right
      have hqgood := putnam_2015_b5_reverse_good_mem hp
      right
      left
      rw [putnam_2015_b5_V]
      simp only [Finset.mem_filter]
      have hqn1 : (p * putnam_2015_b5_reversePerm n) (n - 1) = n := by
        rw [Equiv.Perm.mul_apply,
          putnam_2015_b5_reversePerm_apply_mem (by
            rw [Finset.mem_Icc]
            omega)]
        simpa [k, hk_two, show n + 1 - (n - 1) = 2 by omega] using hpk
      have hqn : (p * putnam_2015_b5_reversePerm n) n = n - 1 := by
        rw [Equiv.Perm.mul_apply,
          putnam_2015_b5_reversePerm_apply_mem (by
            rw [Finset.mem_Icc]
            omega)]
        simpa [k, hk_two, show n + 1 - n = 1 by omega,
          show k - 1 = 1 by omega] using hleft
      exact ⟨hqgood, hqn1, hqn⟩
    · left
      right
      right
      right
      right
      rw [putnam_2015_b5_S]
      simp only [Finset.mem_filter]
      refine ⟨hp, k - 1, ?_, hleft, ?_⟩
      · rw [Finset.mem_Icc] at hk_internal
        rw [Finset.mem_Ico]
        omega
      · simpa [show k - 1 + 1 = k by
          rw [Finset.mem_Icc] at hk_internal
          omega] using hpk
  · rcases hnext with ⟨hleft, hright⟩
    by_cases hk_pred : k = n - 1
    · left
      right
      left
      rw [putnam_2015_b5_V]
      simp only [Finset.mem_filter]
      refine ⟨hp, ?_, ?_⟩
      · simpa [k, hk_pred] using hpk
      · have hk1 : k + 1 = n := by omega
        simpa [hk1] using hright
    · right
      have hqgood := putnam_2015_b5_reverse_good_mem hp
      right
      right
      right
      right
      rw [putnam_2015_b5_S]
      simp only [Finset.mem_filter]
      refine ⟨hqgood, n - k, ?_, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hk_internal
        rw [Finset.mem_Ico]
        omega
      · rw [Equiv.Perm.mul_apply,
          putnam_2015_b5_reversePerm_apply_mem (by
            rw [Finset.mem_Icc]
            rw [Finset.mem_Icc] at hk_internal
            omega)]
        have hrev : n + 1 - (n - k) = k + 1 := by
          rw [Finset.mem_Icc] at hk_internal
          omega
        simpa [hrev] using hright
      · rw [Equiv.Perm.mul_apply,
          putnam_2015_b5_reversePerm_apply_mem (by
            rw [Finset.mem_Icc]
            rw [Finset.mem_Icc] at hk_internal
            omega)]
        have hrev : n + 1 - (n - k + 1) = k := by
          rw [Finset.mem_Icc] at hk_internal
          omega
        simpa [hrev] using hpk

private lemma putnam_2015_b5_reverse_last_apply (n : ℕ) (hn : 1 ≤ n)
    (p : Equiv.Perm ℕ) :
    (p * putnam_2015_b5_reversePerm n) n = p 1 := by
  rw [Equiv.Perm.mul_apply,
    putnam_2015_b5_reversePerm_apply_mem (by
      rw [Finset.mem_Icc]
      omega)]
  congr 1
  omega

private lemma putnam_2015_b5_reverse_pred_apply (n : ℕ) (hn : 2 ≤ n)
    (p : Equiv.Perm ℕ) :
    (p * putnam_2015_b5_reversePerm n) (n - 1) = p 2 := by
  rw [Equiv.Perm.mul_apply,
    putnam_2015_b5_reversePerm_apply_mem (by
      rw [Finset.mem_Icc]
      omega)]
  congr 1
  omega

private lemma putnam_2015_b5_reverse_not_S_of_last_top (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hpn : p n = n) :
    (p * putnam_2015_b5_reversePerm n) ∉ putnam_2015_b5_S n := by
  intro hqS
  rcases putnam_2015_b5_S_exists_of_mem hqS with ⟨i, hi, _, hqi1⟩
  have hi1_mem : i + 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc]
    omega
  have hqi1' : p (n - i) = n := by
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem hi1_mem] at hqi1
    have hrev : n + 1 - (i + 1) = n - i := by
      rw [Finset.mem_Ico] at hi
      omega
    simpa [hrev] using hqi1
  have : n - i = n := p.injective (hqi1'.trans hpn.symm)
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_reverse_not_S_of_pred_top (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hpn : p (n - 1) = n) :
    (p * putnam_2015_b5_reversePerm n) ∉ putnam_2015_b5_S n := by
  intro hqS
  rcases putnam_2015_b5_S_exists_of_mem hqS with ⟨i, hi, _, hqi1⟩
  have hi1_mem : i + 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc]
    omega
  have hqi1' : p (n - i) = n := by
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem hi1_mem] at hqi1
    have hrev : n + 1 - (i + 1) = n - i := by
      rw [Finset.mem_Ico] at hi
      omega
    simpa [hrev] using hqi1
  have : n - i = n - 1 := p.injective (hqi1'.trans hpn.symm)
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_reverse_not_S_of_S (n : ℕ) (hn : 3 ≤ n)
    {p : Equiv.Perm ℕ} (hpS : p ∈ putnam_2015_b5_S n) :
    (p * putnam_2015_b5_reversePerm n) ∉ putnam_2015_b5_S n := by
  intro hqS
  rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, hpi, hpi1⟩
  rcases putnam_2015_b5_S_exists_of_mem hqS with ⟨j, hj, hqj, hqj1⟩
  have hj_mem : j ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    omega
  have hj1_mem : j + 1 ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    omega
  have hqj' : p (n + 1 - j) = n - 1 := by
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem hj_mem] at hqj
    exact hqj
  have hqj1' : p (n - j) = n := by
    rw [Equiv.Perm.mul_apply,
      putnam_2015_b5_reversePerm_apply_mem hj1_mem] at hqj1
    have hrev : n + 1 - (j + 1) = n - j := by
      rw [Finset.mem_Ico] at hj
      omega
    simpa [hrev] using hqj1
  have hj_eq : n + 1 - j = i := p.injective (hqj'.trans hpi.symm)
  have hj1_eq : n - j = i + 1 := p.injective (hqj1'.trans hpi1.symm)
  rw [Finset.mem_Ico] at hi hj
  omega

private lemma putnam_2015_b5_reverse_not_oriented_of_oriented
    (n : ℕ) (hn : 3 ≤ n) {p : Equiv.Perm ℕ}
    (hp : putnam_2015_b5_orientedPred n p) :
    ¬ putnam_2015_b5_orientedPred n (p * putnam_2015_b5_reversePerm n) := by
  classical
  intro hq
  have hq_last := putnam_2015_b5_reverse_last_apply n (by omega) p
  have hq_pred := putnam_2015_b5_reverse_pred_apply n (by omega) p
  rcases hp with hpU | hpV | hpW | hpT | hpS
  · rw [putnam_2015_b5_U] at hpU
    simp only [Finset.mem_filter] at hpU
    rcases hpU with ⟨_, hp_pred, hp_top⟩
    have hp1_ne_top : p 1 ≠ n := by
      intro h
      have : 1 = n := p.injective (h.trans hp_top.symm)
      omega
    have hp1_ne_pred : p 1 ≠ n - 1 := by
      intro h
      have : 1 = n - 1 := p.injective (h.trans hp_pred.symm)
      omega
    rcases hq with hqU | hqV | hqW | hqT | hqS
    · rw [putnam_2015_b5_U] at hqU
      simp only [Finset.mem_filter] at hqU
      exact hp1_ne_top (hq_last.symm.trans hqU.2.2)
    · rw [putnam_2015_b5_V] at hqV
      simp only [Finset.mem_filter] at hqV
      exact hp1_ne_pred (hq_last.symm.trans hqV.2.2)
    · rw [putnam_2015_b5_W] at hqW
      simp only [Finset.mem_filter] at hqW
      exact hp1_ne_top (hq_last.symm.trans hqW.2.2.2)
    · rw [putnam_2015_b5_T] at hqT
      simp only [Finset.mem_filter] at hqT
      exact hp1_ne_top (hq_last.symm.trans hqT.2.2.2)
    · exact putnam_2015_b5_reverse_not_S_of_last_top n hn hp_top hqS
  · rw [putnam_2015_b5_V] at hpV
    simp only [Finset.mem_filter] at hpV
    rcases hpV with ⟨_, hp_pred, hp_last⟩
    have hp1_ne_top : p 1 ≠ n := by
      intro h
      have : 1 = n - 1 := p.injective (h.trans hp_pred.symm)
      omega
    have hp1_ne_pred : p 1 ≠ n - 1 := by
      intro h
      have : 1 = n := p.injective (h.trans hp_last.symm)
      omega
    rcases hq with hqU | hqV | hqW | hqT | hqS
    · rw [putnam_2015_b5_U] at hqU
      simp only [Finset.mem_filter] at hqU
      exact hp1_ne_top (hq_last.symm.trans hqU.2.2)
    · rw [putnam_2015_b5_V] at hqV
      simp only [Finset.mem_filter] at hqV
      exact hp1_ne_pred (hq_last.symm.trans hqV.2.2)
    · rw [putnam_2015_b5_W] at hqW
      simp only [Finset.mem_filter] at hqW
      exact hp1_ne_top (hq_last.symm.trans hqW.2.2.2)
    · rw [putnam_2015_b5_T] at hqT
      simp only [Finset.mem_filter] at hqT
      exact hp1_ne_top (hq_last.symm.trans hqT.2.2.2)
    · exact putnam_2015_b5_reverse_not_S_of_pred_top n hn hp_pred hqS
  · rw [putnam_2015_b5_W] at hpW
    simp only [Finset.mem_filter] at hpW
    rcases hpW with ⟨_, hp_first, _, hp_top⟩
    have hp2_ne_top : p 2 ≠ n := by
      intro h
      have : 2 = n := p.injective (h.trans hp_top.symm)
      omega
    rcases hq with hqU | hqV | hqW | hqT | hqS
    · rw [putnam_2015_b5_U] at hqU
      simp only [Finset.mem_filter] at hqU
      have : n - 1 = n := hp_first.symm.trans (hq_last.symm.trans hqU.2.2)
      omega
    · rw [putnam_2015_b5_V] at hqV
      simp only [Finset.mem_filter] at hqV
      exact hp2_ne_top (hq_pred.symm.trans hqV.2.1)
    · rw [putnam_2015_b5_W] at hqW
      simp only [Finset.mem_filter] at hqW
      have : n - 1 = n := hp_first.symm.trans (hq_last.symm.trans hqW.2.2.2)
      omega
    · rw [putnam_2015_b5_T] at hqT
      simp only [Finset.mem_filter] at hqT
      have : n - 1 = n := hp_first.symm.trans (hq_last.symm.trans hqT.2.2.2)
      omega
    · exact putnam_2015_b5_reverse_not_S_of_last_top n hn hp_top hqS
  · rw [putnam_2015_b5_T] at hpT
    simp only [Finset.mem_filter] at hpT
    rcases hpT with ⟨_, hp_first_ne, _, hp_top⟩
    have hp1_ne_top : p 1 ≠ n := by
      intro h
      have : 1 = n := p.injective (h.trans hp_top.symm)
      omega
    rcases hq with hqU | hqV | hqW | hqT | hqS
    · rw [putnam_2015_b5_U] at hqU
      simp only [Finset.mem_filter] at hqU
      exact hp1_ne_top (hq_last.symm.trans hqU.2.2)
    · rw [putnam_2015_b5_V] at hqV
      simp only [Finset.mem_filter] at hqV
      exact hp_first_ne (hq_last.symm.trans hqV.2.2)
    · rw [putnam_2015_b5_W] at hqW
      simp only [Finset.mem_filter] at hqW
      exact hp1_ne_top (hq_last.symm.trans hqW.2.2.2)
    · rw [putnam_2015_b5_T] at hqT
      simp only [Finset.mem_filter] at hqT
      exact hp1_ne_top (hq_last.symm.trans hqT.2.2.2)
    · exact putnam_2015_b5_reverse_not_S_of_last_top n hn hp_top hqS
  · rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, hpi, hpi1⟩
    have hp1_ne_pred : p 1 ≠ n - 1 := by
      intro h
      have : 1 = i := p.injective (h.trans hpi.symm)
      rw [Finset.mem_Ico] at hi
      omega
    have hp1_ne_top : p 1 ≠ n := by
      intro h
      have : 1 = i + 1 := p.injective (h.trans hpi1.symm)
      rw [Finset.mem_Ico] at hi
      omega
    rcases hq with hqU | hqV | hqW | hqT | hqS
    · rw [putnam_2015_b5_U] at hqU
      simp only [Finset.mem_filter] at hqU
      exact hp1_ne_top (hq_last.symm.trans hqU.2.2)
    · rw [putnam_2015_b5_V] at hqV
      simp only [Finset.mem_filter] at hqV
      exact hp1_ne_pred (hq_last.symm.trans hqV.2.2)
    · rw [putnam_2015_b5_W] at hqW
      simp only [Finset.mem_filter] at hqW
      exact hp1_ne_top (hq_last.symm.trans hqW.2.2.2)
    · rw [putnam_2015_b5_T] at hqT
      simp only [Finset.mem_filter] at hqT
      exact hp1_ne_top (hq_last.symm.trans hqT.2.2.2)
    · exact putnam_2015_b5_reverse_not_S_of_S n hn hpS hqS

private lemma putnam_2015_b5_disjoint_U_V (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_U n) (putnam_2015_b5_V n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpU hpV
  rw [putnam_2015_b5_U] at hpU
  rw [putnam_2015_b5_V] at hpV
  simp only [Finset.mem_filter] at hpU hpV
  have : n = n - 1 := hpU.2.2.symm.trans hpV.2.2
  omega

private lemma putnam_2015_b5_disjoint_U_W (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_U n) (putnam_2015_b5_W n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpU hpW
  rw [putnam_2015_b5_U] at hpU
  rw [putnam_2015_b5_W] at hpW
  simp only [Finset.mem_filter] at hpU hpW
  have : n - 1 = n - 2 := hpU.2.1.symm.trans hpW.2.2.1
  omega

private lemma putnam_2015_b5_disjoint_U_T (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_U n) (putnam_2015_b5_T n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpU hpT
  rw [putnam_2015_b5_U] at hpU
  rw [putnam_2015_b5_T] at hpT
  simp only [Finset.mem_filter] at hpU hpT
  have : n - 1 = n - 2 := hpU.2.1.symm.trans hpT.2.2.1
  omega

private lemma putnam_2015_b5_disjoint_U_S (n : ℕ) (_hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_U n) (putnam_2015_b5_S n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpU hpS
  rw [putnam_2015_b5_U] at hpU
  simp only [Finset.mem_filter] at hpU
  rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, _, hpi1⟩
  have : i + 1 = n := p.injective (hpi1.trans hpU.2.2.symm)
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_disjoint_V_W (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_V n) (putnam_2015_b5_W n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpV hpW
  rw [putnam_2015_b5_V] at hpV
  rw [putnam_2015_b5_W] at hpW
  simp only [Finset.mem_filter] at hpV hpW
  have : n - 1 = n := hpV.2.2.symm.trans hpW.2.2.2
  omega

private lemma putnam_2015_b5_disjoint_V_T (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_V n) (putnam_2015_b5_T n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpV hpT
  rw [putnam_2015_b5_V] at hpV
  rw [putnam_2015_b5_T] at hpT
  simp only [Finset.mem_filter] at hpV hpT
  have : n - 1 = n := hpV.2.2.symm.trans hpT.2.2.2
  omega

private lemma putnam_2015_b5_disjoint_V_S (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_V n) (putnam_2015_b5_S n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpV hpS
  rw [putnam_2015_b5_V] at hpV
  simp only [Finset.mem_filter] at hpV
  rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, hpi, _⟩
  have : i = n := p.injective (hpi.trans hpV.2.2.symm)
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_disjoint_W_T (n : ℕ) (_hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_W n) (putnam_2015_b5_T n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpW hpT
  rw [putnam_2015_b5_W] at hpW
  rw [putnam_2015_b5_T] at hpT
  simp only [Finset.mem_filter] at hpW hpT
  exact hpT.2.1 hpW.2.1

private lemma putnam_2015_b5_disjoint_W_S (n : ℕ) (_hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_W n) (putnam_2015_b5_S n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpW hpS
  rw [putnam_2015_b5_W] at hpW
  simp only [Finset.mem_filter] at hpW
  rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, _, hpi1⟩
  have : i + 1 = n := p.injective (hpi1.trans hpW.2.2.2.symm)
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_disjoint_T_S (n : ℕ) (hn : 3 ≤ n) :
    Disjoint (putnam_2015_b5_T n) (putnam_2015_b5_S n) := by
  classical
  rw [Finset.disjoint_left]
  intro p hpT hpS
  rw [putnam_2015_b5_T] at hpT
  simp only [Finset.mem_filter] at hpT
  rcases putnam_2015_b5_S_exists_of_mem hpS with ⟨i, hi, _, hpi1⟩
  have : i + 1 = n := p.injective (hpi1.trans hpT.2.2.2.symm)
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_orientedSet_card (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_orientedSet n) =
      #(putnam_2015_b5_U n) + #(putnam_2015_b5_V n) +
        #(putnam_2015_b5_W n) + #(putnam_2015_b5_T n) + #(putnam_2015_b5_S n) := by
  classical
  let U := putnam_2015_b5_U n
  let V := putnam_2015_b5_V n
  let W := putnam_2015_b5_W n
  let T := putnam_2015_b5_T n
  let S := putnam_2015_b5_S n
  have hUV : #(U ∪ V) = #U + #V := by
    exact Finset.card_union_of_disjoint (by
      simpa [U, V] using putnam_2015_b5_disjoint_U_V n hn)
  have hUVW_disj : Disjoint (U ∪ V) W := by
    rw [Finset.disjoint_left]
    intro p hp hpW
    rw [Finset.mem_union] at hp
    rcases hp with hpU | hpV
    · exact (Finset.disjoint_left.mp (by
        simpa [U, W] using putnam_2015_b5_disjoint_U_W n hn)) hpU hpW
    · exact (Finset.disjoint_left.mp (by
        simpa [V, W] using putnam_2015_b5_disjoint_V_W n hn)) hpV hpW
  have hUVW : #((U ∪ V) ∪ W) = #(U ∪ V) + #W :=
    Finset.card_union_of_disjoint hUVW_disj
  have hUVWT_disj : Disjoint ((U ∪ V) ∪ W) T := by
    rw [Finset.disjoint_left]
    intro p hp hpT
    rw [Finset.mem_union] at hp
    rcases hp with hpUV | hpW
    · rw [Finset.mem_union] at hpUV
      rcases hpUV with hpU | hpV
      · exact (Finset.disjoint_left.mp (by
          simpa [U, T] using putnam_2015_b5_disjoint_U_T n hn)) hpU hpT
      · exact (Finset.disjoint_left.mp (by
          simpa [V, T] using putnam_2015_b5_disjoint_V_T n hn)) hpV hpT
    · exact (Finset.disjoint_left.mp (by
        simpa [W, T] using putnam_2015_b5_disjoint_W_T n hn)) hpW hpT
  have hUVWT : #(((U ∪ V) ∪ W) ∪ T) = #((U ∪ V) ∪ W) + #T :=
    Finset.card_union_of_disjoint hUVWT_disj
  have hUVWTS_disj : Disjoint (((U ∪ V) ∪ W) ∪ T) S := by
    rw [Finset.disjoint_left]
    intro p hp hpS
    rw [Finset.mem_union] at hp
    rcases hp with hpUVW | hpT
    · rw [Finset.mem_union] at hpUVW
      rcases hpUVW with hpUV | hpW
      · rw [Finset.mem_union] at hpUV
        rcases hpUV with hpU | hpV
        · exact (Finset.disjoint_left.mp (by
            simpa [U, S] using putnam_2015_b5_disjoint_U_S n hn)) hpU hpS
        · exact (Finset.disjoint_left.mp (by
            simpa [V, S] using putnam_2015_b5_disjoint_V_S n hn)) hpV hpS
      · exact (Finset.disjoint_left.mp (by
          simpa [W, S] using putnam_2015_b5_disjoint_W_S n hn)) hpW hpS
    · exact (Finset.disjoint_left.mp (by
        simpa [T, S] using putnam_2015_b5_disjoint_T_S n hn)) hpT hpS
  have hUVWTS : #((((U ∪ V) ∪ W) ∪ T) ∪ S) =
      #(((U ∪ V) ∪ W) ∪ T) + #S :=
    Finset.card_union_of_disjoint hUVWTS_disj
  change #((((U ∪ V) ∪ W) ∪ T) ∪ S) = #U + #V + #W + #T + #S
  rw [hUVWTS, hUVWT, hUVW, hUV]

private noncomputable def putnam_2015_b5_orientedFilter (n : ℕ) :
    Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter (putnam_2015_b5_orientedPred n)

private noncomputable def putnam_2015_b5_notOrientedFilter (n : ℕ) :
    Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_2015_b5_goodPerms n).filter
    (fun p => ¬putnam_2015_b5_orientedPred n p)

private lemma putnam_2015_b5_orientedSet_eq_filter (n : ℕ) :
    putnam_2015_b5_orientedSet n =
      putnam_2015_b5_orientedFilter n := by
  classical
  ext p
  rw [putnam_2015_b5_mem_orientedSet_iff]
  rw [putnam_2015_b5_orientedFilter]
  simp only [Finset.mem_filter]
  constructor
  · intro hp
    exact ⟨putnam_2015_b5_oriented_good hp, hp⟩
  · intro hp
    exact hp.2

private lemma putnam_2015_b5_not_oriented_card_eq_oriented (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_notOrientedFilter n) =
      #(putnam_2015_b5_orientedSet n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_2015_b5_orientedSet n)
    (t := putnam_2015_b5_notOrientedFilter n)
    (fun p _ => p * putnam_2015_b5_reversePerm n) ?_ ?_ ?_
  · intro p hp
    have hpOrient : putnam_2015_b5_orientedPred n p :=
      putnam_2015_b5_mem_orientedSet_iff.mp hp
    rw [putnam_2015_b5_notOrientedFilter]
    simp only [Finset.mem_filter]
    exact ⟨putnam_2015_b5_reverse_good_mem (putnam_2015_b5_oriented_good hpOrient),
      putnam_2015_b5_reverse_not_oriented_of_oriented n hn hpOrient⟩
  · intro a _ b _ hEq
    exact mul_right_cancel hEq
  · intro q hq
    rw [putnam_2015_b5_notOrientedFilter] at hq
    simp only [Finset.mem_filter] at hq
    rcases hq with ⟨hqgood, hqNotOrient⟩
    rcases putnam_2015_b5_oriented_or_reverse n hn hqgood with hqOrient | hqRevOrient
    · exact False.elim (hqNotOrient hqOrient)
    · refine ⟨q * putnam_2015_b5_reversePerm n, ?_, ?_⟩
      · exact putnam_2015_b5_mem_orientedSet_iff.mpr hqRevOrient
      · change (q * putnam_2015_b5_reversePerm n) *
            putnam_2015_b5_reversePerm n = q
        rw [mul_assoc, putnam_2015_b5_reversePerm_mul_self, mul_one]

private lemma putnam_2015_b5_goodPerms_card_eq_two_oriented (n : ℕ) (hn : 3 ≤ n) :
    #(putnam_2015_b5_goodPerms n) = 2 * #(putnam_2015_b5_orientedSet n) := by
  classical
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := putnam_2015_b5_goodPerms n) (p := putnam_2015_b5_orientedPred n)
  have hfilter :
      #((putnam_2015_b5_goodPerms n).filter (putnam_2015_b5_orientedPred n)) =
        #(putnam_2015_b5_orientedSet n) := by
    change #(putnam_2015_b5_orientedFilter n) = #(putnam_2015_b5_orientedSet n)
    rw [← putnam_2015_b5_orientedSet_eq_filter n]
  have hnotRaw :
      #((putnam_2015_b5_goodPerms n).filter
          (fun p => ¬putnam_2015_b5_orientedPred n p)) =
        #(putnam_2015_b5_notOrientedFilter n) := by
    rfl
  have hnot := putnam_2015_b5_not_oriented_card_eq_oriented n hn
  omega

private noncomputable def putnam_2015_b5_benchToGood (n : ℕ) :
    putnam_2015_b5_benchSet n → (putnam_2015_b5_goodPerms n : Set (Equiv.Perm ℕ)) :=
  fun x => ⟨putnam_2015_b5_extendBench x.1 x.2.1,
    putnam_2015_b5_extendBench_mem_good x.2⟩

private lemma putnam_2015_b5_benchToGood_injective (n : ℕ) :
    Function.Injective (putnam_2015_b5_benchToGood n) := by
  intro x y hxy
  apply Subtype.ext
  funext a
  apply Subtype.ext
  have hperm :
      putnam_2015_b5_extendBench x.1 x.2.1 =
        putnam_2015_b5_extendBench y.1 y.2.1 := congrArg Subtype.val hxy
  calc
    (x.1 a : ℕ) = putnam_2015_b5_extendBench x.1 x.2.1 (a : ℕ) :=
      (putnam_2015_b5_extendBench_apply x.1 x.2.1 a.property).symm
    _ = putnam_2015_b5_extendBench y.1 y.2.1 (a : ℕ) := by rw [hperm]
    _ = (y.1 a : ℕ) := putnam_2015_b5_extendBench_apply y.1 y.2.1 a.property

private lemma putnam_2015_b5_benchToGood_surjective (n : ℕ) :
    Function.Surjective (putnam_2015_b5_benchToGood n) := by
  classical
  intro y
  have hyfin : y.1 ∈ putnam_2015_b5_goodPerms n := by simp
  change y.1 ∈ (permsOfFinset (Finset.Icc 1 n)).filter (putnam_2015_b5_goodCond n) at hyfin
  rcases Finset.mem_filter.mp hyfin with ⟨hp, hgood⟩
  let x : putnam_2015_b5_benchSet n :=
    ⟨putnam_2015_b5_restrictPerm y.1 hp,
      putnam_2015_b5_restrictPerm_bijective y.1 hp,
      putnam_2015_b5_goodCond_to_bench_adj hp hgood⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  ext z
  change putnam_2015_b5_extendBench
      (putnam_2015_b5_restrictPerm y.1 hp)
      (putnam_2015_b5_restrictPerm_bijective y.1 hp) z = y.1 z
  by_cases hz : z ∈ Finset.Icc 1 n
  · rw [putnam_2015_b5_extendBench_apply (hx := hz)]
    simp [putnam_2015_b5_restrictPerm]
  · rw [putnam_2015_b5_extendBench_fix (hx := hz)]
    exact (putnam_2015_b5_perm_fix_of_notMem hp hz).symm

private noncomputable def putnam_2015_b5_benchGoodEquiv (n : ℕ) :
    putnam_2015_b5_benchSet n ≃ (putnam_2015_b5_goodPerms n : Set (Equiv.Perm ℕ)) :=
  Equiv.ofBijective (putnam_2015_b5_benchToGood n)
    ⟨putnam_2015_b5_benchToGood_injective n, putnam_2015_b5_benchToGood_surjective n⟩

private lemma putnam_2015_b5_bench_ncard_eq_goodPerms_card (n : ℕ) :
    (putnam_2015_b5_benchSet n).ncard = #(putnam_2015_b5_goodPerms n) := by
  classical
  calc
    (putnam_2015_b5_benchSet n).ncard =
        ((putnam_2015_b5_goodPerms n : Finset (Equiv.Perm ℕ)) : Set (Equiv.Perm ℕ)).ncard :=
      Set.ncard_congr' (putnam_2015_b5_benchGoodEquiv n)
    _ = #(putnam_2015_b5_goodPerms n) := by simp

private def putnam_2015_b5_step :
    ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | (u, v, w, t, s) => (u + w + t, u, w, v, v + s)

private def putnam_2015_b5_stateFrom : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 1, 0, 0)
  | k + 1 => putnam_2015_b5_step (putnam_2015_b5_stateFrom k)

private def putnam_2015_b5_reprCountFrom (k : ℕ) : ℕ :=
  let st := putnam_2015_b5_stateFrom k
  st.1 + st.2.1 + st.2.2.1 + st.2.2.2.1 + st.2.2.2.2

private def putnam_2015_b5_modelCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 => 2 * putnam_2015_b5_reprCountFrom n

private lemma putnam_2015_b5_card_U_three :
    #(putnam_2015_b5_U 3) = 1 := by
  rw [putnam_2015_b5_U, putnam_2015_b5_goodPerms_eq_fin]
  native_decide

private lemma putnam_2015_b5_card_V_three :
    #(putnam_2015_b5_V 3) = 1 := by
  rw [putnam_2015_b5_V, putnam_2015_b5_goodPerms_eq_fin]
  native_decide

private lemma putnam_2015_b5_card_W_three :
    #(putnam_2015_b5_W 3) = 1 := by
  rw [putnam_2015_b5_W, putnam_2015_b5_goodPerms_eq_fin]
  native_decide

private lemma putnam_2015_b5_card_T_three :
    #(putnam_2015_b5_T 3) = 0 := by
  rw [putnam_2015_b5_T, putnam_2015_b5_goodPerms_eq_fin]
  native_decide

private lemma putnam_2015_b5_card_S_three :
    #(putnam_2015_b5_S 3) = 0 := by
  classical
  rw [putnam_2015_b5_S]
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  simp only [Finset.mem_filter] at hp
  rcases hp with ⟨_, i, hi, _⟩
  rw [Finset.mem_Ico] at hi
  omega

private lemma putnam_2015_b5_base_state_cards :
    (#(putnam_2015_b5_U 3), #(putnam_2015_b5_V 3), #(putnam_2015_b5_W 3),
        #(putnam_2015_b5_T 3), #(putnam_2015_b5_S 3)) =
      putnam_2015_b5_stateFrom 0 := by
  simp [putnam_2015_b5_stateFrom, putnam_2015_b5_card_U_three,
    putnam_2015_b5_card_V_three, putnam_2015_b5_card_W_three,
    putnam_2015_b5_card_T_three, putnam_2015_b5_card_S_three]

private lemma putnam_2015_b5_state_cards (k : ℕ) :
    (#(putnam_2015_b5_U (k + 3)), #(putnam_2015_b5_V (k + 3)),
      #(putnam_2015_b5_W (k + 3)), #(putnam_2015_b5_T (k + 3)),
      #(putnam_2015_b5_S (k + 3))) =
      putnam_2015_b5_stateFrom k := by
  induction k with
  | zero =>
      simpa using putnam_2015_b5_base_state_cards
  | succ k ih =>
      have hn : 3 ≤ k + 3 := by omega
      have hU := putnam_2015_b5_card_U_succ (k + 3) hn
      have hV := putnam_2015_b5_card_V_succ (k + 3) hn
      have hW := putnam_2015_b5_card_W_succ (k + 3) hn
      have hT := putnam_2015_b5_card_T_succ (k + 3) hn
      have hS := putnam_2015_b5_card_S_succ (k + 3) hn
      have hU0 : #(putnam_2015_b5_U (k + 3)) = (putnam_2015_b5_stateFrom k).1 := by
        simpa using congrArg Prod.fst ih
      have hV0 : #(putnam_2015_b5_V (k + 3)) = (putnam_2015_b5_stateFrom k).2.1 := by
        simpa using congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) ih
      have hW0 : #(putnam_2015_b5_W (k + 3)) = (putnam_2015_b5_stateFrom k).2.2.1 := by
        simpa using congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) ih
      have hT0 : #(putnam_2015_b5_T (k + 3)) = (putnam_2015_b5_stateFrom k).2.2.2.1 := by
        simpa using congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) ih
      have hS0 : #(putnam_2015_b5_S (k + 3)) = (putnam_2015_b5_stateFrom k).2.2.2.2 := by
        simpa using congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) ih
      rcases hst : putnam_2015_b5_stateFrom k with ⟨u, v, w, t, s⟩
      simp [putnam_2015_b5_stateFrom, putnam_2015_b5_step, hst] at hU0 hV0 hW0 hT0 hS0 ⊢
      rw [show k + 1 + 3 = k + 3 + 1 by omega]
      simp [hU, hV, hW, hT, hS, hU0, hV0, hW0, hT0, hS0]

private lemma putnam_2015_b5_state_w (k : ℕ) :
    (putnam_2015_b5_stateFrom k).2.2.1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases putnam_2015_b5_stateFrom k with ⟨u, v, w, t, s⟩
      simpa [putnam_2015_b5_stateFrom, putnam_2015_b5_step] using ih

private lemma putnam_2015_b5_reprCount_expr (k : ℕ) :
    (putnam_2015_b5_reprCountFrom (k + 5) : ℤ)
      - putnam_2015_b5_reprCountFrom (k + 4)
      - putnam_2015_b5_reprCountFrom (k + 3)
      + putnam_2015_b5_reprCountFrom k = 2 := by
  rcases hst : putnam_2015_b5_stateFrom k with ⟨u, v, w, t, s⟩
  have hw : w = 1 := by
    simpa [hst] using putnam_2015_b5_state_w k
  simp [putnam_2015_b5_reprCountFrom, putnam_2015_b5_stateFrom,
    putnam_2015_b5_step, hst, hw]
  ring

private lemma putnam_2015_b5_modelCount_expr (n : ℕ) (hn : 2 ≤ n) :
    (putnam_2015_b5_modelCount (n + 5) : ℤ)
      - putnam_2015_b5_modelCount (n + 4)
      - putnam_2015_b5_modelCount (n + 3)
      + putnam_2015_b5_modelCount n = 4 := by
  rcases n with _ | _ | _ | k
  · omega
  · omega
  · native_decide
  · change
      ((2 * putnam_2015_b5_reprCountFrom (k + 5) : ℕ) : ℤ)
        - (2 * putnam_2015_b5_reprCountFrom (k + 4) : ℕ)
        - (2 * putnam_2015_b5_reprCountFrom (k + 3) : ℕ)
        + (2 * putnam_2015_b5_reprCountFrom k : ℕ) = 4
    have hrepr := putnam_2015_b5_reprCount_expr k
    omega

private lemma putnam_2015_b5_orientedSet_card_eq_reprCount (k : ℕ) :
    #(putnam_2015_b5_orientedSet (k + 3)) = putnam_2015_b5_reprCountFrom k := by
  have hn : 3 ≤ k + 3 := by omega
  have hcard := putnam_2015_b5_orientedSet_card (k + 3) hn
  have hstate := putnam_2015_b5_state_cards k
  rw [putnam_2015_b5_reprCountFrom]
  rw [← hstate]
  simpa using hcard

private lemma putnam_2015_b5_goodPerms_card_eq_modelCount (n : ℕ) :
    #(putnam_2015_b5_goodPerms n) = putnam_2015_b5_modelCount n := by
  rcases n with _ | _ | _ | k
  · rw [putnam_2015_b5_goodPerms_eq_fin]
    native_decide
  · rw [putnam_2015_b5_goodPerms_eq_fin]
    native_decide
  · rw [putnam_2015_b5_goodPerms_eq_fin]
    native_decide
  · have hn : 3 ≤ k + 3 := by omega
    have hgood := putnam_2015_b5_goodPerms_card_eq_two_oriented (k + 3) hn
    have horient := putnam_2015_b5_orientedSet_card_eq_reprCount k
    change #(putnam_2015_b5_goodPerms (k + 3)) = 2 * putnam_2015_b5_reprCountFrom k
    rw [hgood, horient]

abbrev putnam_2015_b5_solution : ℕ := 4
-- 4
/--
Let $P_n$ be the number of permutations $\pi$ of $\{1,2,\dots,n\}$ such that
\[
|i-j| = 1 \mbox{ implies } |\pi(i) -\pi(j)| \leq 2
\]
for all $i,j$ in $\{1,2,\dots,n\}$. Show that for $n \geq 2$, the quantity
\[
P_{n+5} - P_{n+4} - P_{n+3} + P_n
\]
does not depend on $n$, and find its value.
-/
theorem putnam_2015_b5
(P : ℕ → ℕ)
(hP : P = fun n ↦ {pi : Finset.Icc 1 n → Finset.Icc 1 n | Bijective pi ∧ ∀ i j : Finset.Icc 1 n, Nat.dist i j = 1 → Nat.dist (pi i) (pi j) ≤ 2}.ncard)
: (∀ n : ℕ, n ≥ 2 →
    (P (n + 5) : ℤ) - (P (n + 4) : ℤ) - (P (n + 3) : ℤ) + (P n : ℤ) = putnam_2015_b5_solution) :=
by
  intro n hn
  rw [hP]
  change
    ((putnam_2015_b5_benchSet (n + 5)).ncard : ℤ) -
        (putnam_2015_b5_benchSet (n + 4)).ncard -
        (putnam_2015_b5_benchSet (n + 3)).ncard +
        (putnam_2015_b5_benchSet n).ncard =
      putnam_2015_b5_solution
  rw [putnam_2015_b5_bench_ncard_eq_goodPerms_card (n + 5),
    putnam_2015_b5_bench_ncard_eq_goodPerms_card (n + 4),
    putnam_2015_b5_bench_ncard_eq_goodPerms_card (n + 3),
    putnam_2015_b5_bench_ncard_eq_goodPerms_card n,
    putnam_2015_b5_goodPerms_card_eq_modelCount (n + 5),
    putnam_2015_b5_goodPerms_card_eq_modelCount (n + 4),
    putnam_2015_b5_goodPerms_card_eq_modelCount (n + 3),
    putnam_2015_b5_goodPerms_card_eq_modelCount n]
  simpa [putnam_2015_b5_solution] using putnam_2015_b5_modelCount_expr n hn
