import Mathlib

open EuclideanGeometry Topology Filter Complex
open Finset Equiv Equiv.Perm

noncomputable section

private def putnam_1965_a5_cond (n : ℕ) (p : Equiv.Perm ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 2 n,
    ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1

private def putnam_1965_a5_goodPerms (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (permsOfFinset (Finset.Icc 1 n)).filter (putnam_1965_a5_cond n)

private def putnam_1965_a5_highPerms (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_1965_a5_goodPerms n).filter (fun p => p n = n)

private def putnam_1965_a5_lowPerms (n : ℕ) : Finset (Equiv.Perm ℕ) := by
  classical
  exact (putnam_1965_a5_goodPerms n).filter (fun p => p n = 1)

private lemma putnam_1965_a5_perm_fix_of_notMem {s : Finset ℕ} {p : Equiv.Perm ℕ}
    {x : ℕ} (hp : p ∈ permsOfFinset s) (hx : x ∉ s) : p x = x := by
  by_contra hmove
  exact hx ((mem_perms_of_finset_iff.mp hp) hmove)

private lemma putnam_1965_a5_perm_symm_mem_permsOfFinset {s : Finset ℕ}
    {p : Equiv.Perm ℕ} (hp : p ∈ permsOfFinset s) : p.symm ∈ permsOfFinset s := by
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

private lemma putnam_1965_a5_perm_maps_Icc {n x : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n))
    (hx : x ∈ Finset.Icc 1 n) : p x ∈ Finset.Icc 1 n := by
  by_cases hpx : p x = x
  · simpa [hpx] using hx
  · by_contra hnot
    have hfix : p (p x) = p x := by
      by_contra hmove
      exact hnot ((mem_perms_of_finset_iff.mp hp) hmove)
    exact hpx (p.injective hfix)

private lemma putnam_1965_a5_exists_preimage_Icc {n y : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n))
    (hy : y ∈ Finset.Icc 1 n) : ∃ k ∈ Finset.Icc 1 n, p k = y := by
  refine ⟨p.symm y, ?_, by simp⟩
  exact putnam_1965_a5_perm_maps_Icc (p := p.symm)
    (putnam_1965_a5_perm_symm_mem_permsOfFinset hp) hy

private lemma putnam_1965_a5_mem_perms_Icc_succ_of_mem {n : ℕ}
    {p : Equiv.Perm ℕ} (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) :
    p ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  have hxold : x ∈ Finset.Icc 1 n := (mem_perms_of_finset_iff.mp hp) hx
  rw [Finset.mem_Icc] at hxold ⊢
  omega

private lemma putnam_1965_a5_mem_perms_Icc_of_high {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 (n + 1)))
    (hhigh : p (n + 1) = n + 1) :
    p ∈ permsOfFinset (Finset.Icc 1 n) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  have hxlarge : x ∈ Finset.Icc 1 (n + 1) := (mem_perms_of_finset_iff.mp hp) hx
  have hxne : x ≠ n + 1 := by
    intro h
    subst x
    exact hx hhigh
  rw [Finset.mem_Icc] at hxlarge ⊢
  omega

private lemma putnam_1965_a5_cond_succ_of_mem {n : ℕ} {q : Equiv.Perm ℕ}
    (hn : 1 ≤ n)
    (hqmem : q ∈ permsOfFinset (Finset.Icc 1 n))
    (hqcond : putnam_1965_a5_cond n q) :
    putnam_1965_a5_cond (n + 1) q := by
  intro m hm
  by_cases hmn : m ≤ n
  · exact hqcond m (by
      rw [Finset.mem_Icc] at hm ⊢
      omega)
  · have hm_eq : m = n + 1 := by
      rw [Finset.mem_Icc] at hm
      omega
    subst m
    have hfix : q (n + 1) = n + 1 :=
      putnam_1965_a5_perm_fix_of_notMem hqmem (by
        rw [Finset.mem_Icc]
        omega)
    rcases putnam_1965_a5_exists_preimage_Icc hqmem (y := n) (by simp [hn])
      with ⟨k, hk, hqk⟩
    refine ⟨k, ?_, Or.inl ?_⟩
    · rw [Finset.mem_Ico]
      rw [Finset.mem_Icc] at hk
      omega
    · omega

private lemma putnam_1965_a5_cond_of_succ_high {n : ℕ} {p : Equiv.Perm ℕ}
    (hpcond : putnam_1965_a5_cond (n + 1) p) :
    putnam_1965_a5_cond n p := by
  intro m hm
  exact hpcond m (by
    rw [Finset.mem_Icc] at hm ⊢
    omega)

private def putnam_1965_a5_reflectFun (n x : ℕ) : ℕ :=
  if x ∈ Finset.Icc 1 n then n + 1 - x else x

private lemma putnam_1965_a5_reflectFun_mem {n x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) :
    putnam_1965_a5_reflectFun n x ∈ Finset.Icc 1 n := by
  rw [putnam_1965_a5_reflectFun, if_pos hx]
  rw [Finset.mem_Icc] at hx ⊢
  omega

private lemma putnam_1965_a5_reflectFun_apply_of_mem {n x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) :
    putnam_1965_a5_reflectFun n x = n + 1 - x := by
  simp [putnam_1965_a5_reflectFun, hx]

private lemma putnam_1965_a5_reflectFun_apply_of_notMem {n x : ℕ}
    (hx : x ∉ Finset.Icc 1 n) :
    putnam_1965_a5_reflectFun n x = x := by
  simp [putnam_1965_a5_reflectFun, hx]

private lemma putnam_1965_a5_reflectFun_involutive (n : ℕ) :
    Function.Involutive (putnam_1965_a5_reflectFun n) := by
  intro x
  by_cases hx : x ∈ Finset.Icc 1 n
  · have hfx : putnam_1965_a5_reflectFun n x = n + 1 - x :=
      putnam_1965_a5_reflectFun_apply_of_mem hx
    have hy : n + 1 - x ∈ Finset.Icc 1 n := by
      simpa [hfx] using (putnam_1965_a5_reflectFun_mem hx)
    rw [hfx, putnam_1965_a5_reflectFun_apply_of_mem hy]
    rw [Finset.mem_Icc] at hx
    omega
  · rw [putnam_1965_a5_reflectFun_apply_of_notMem hx,
      putnam_1965_a5_reflectFun_apply_of_notMem hx]

private def putnam_1965_a5_reflect (n : ℕ) : Equiv.Perm ℕ :=
  (putnam_1965_a5_reflectFun_involutive n).toPerm (putnam_1965_a5_reflectFun n)

private lemma putnam_1965_a5_reflect_apply {n x : ℕ} :
    putnam_1965_a5_reflect n x = putnam_1965_a5_reflectFun n x := rfl

private lemma putnam_1965_a5_reflect_apply_of_mem {n x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) :
    putnam_1965_a5_reflect n x = n + 1 - x := by
  simp [putnam_1965_a5_reflect_apply, putnam_1965_a5_reflectFun_apply_of_mem hx]

private lemma putnam_1965_a5_reflect_apply_one {n : ℕ} (hn : 1 ≤ n) :
    putnam_1965_a5_reflect n 1 = n := by
  have hmem : 1 ∈ Finset.Icc 1 n := by simp [hn]
  rw [putnam_1965_a5_reflect_apply_of_mem hmem]
  omega

private lemma putnam_1965_a5_reflect_apply_right {n : ℕ} (hn : 1 ≤ n) :
    putnam_1965_a5_reflect n n = 1 := by
  have hmem : n ∈ Finset.Icc 1 n := by simp [hn]
  rw [putnam_1965_a5_reflect_apply_of_mem hmem]
  omega

private lemma putnam_1965_a5_reflect_mem_permsOfFinset (n : ℕ) :
    putnam_1965_a5_reflect n ∈ permsOfFinset (Finset.Icc 1 n) := by
  rw [mem_perms_of_finset_iff]
  intro x hx
  by_contra hnot
  have hfix : putnam_1965_a5_reflect n x = x := by
    rw [putnam_1965_a5_reflect_apply]
    exact putnam_1965_a5_reflectFun_apply_of_notMem hnot
  exact hx hfix

private lemma putnam_1965_a5_reflect_adj {n x y : ℕ}
    (hx : x ∈ Finset.Icc 1 n) (hy : y ∈ Finset.Icc 1 n)
    (hadj : x = y + 1 ∨ x = y - 1) :
    putnam_1965_a5_reflect n x = putnam_1965_a5_reflect n y + 1 ∨
      putnam_1965_a5_reflect n x = putnam_1965_a5_reflect n y - 1 := by
  rw [putnam_1965_a5_reflect_apply_of_mem hx, putnam_1965_a5_reflect_apply_of_mem hy]
  rw [Finset.mem_Icc] at hx hy
  rcases hadj with h | h
  · right
    omega
  · left
    omega

private lemma putnam_1965_a5_mul_mem_permsOfFinset {s : Finset ℕ}
    {p q : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset s) (hq : q ∈ permsOfFinset s) :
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

private lemma putnam_1965_a5_cond_reflect {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n))
    (hcond : putnam_1965_a5_cond n p) :
    putnam_1965_a5_cond n (putnam_1965_a5_reflect n * p) := by
  intro m hm
  rcases hcond m hm with ⟨k, hk, hAdj⟩
  refine ⟨k, hk, ?_⟩
  have hm1 : m ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have hk1 : k ∈ Finset.Icc 1 n := by
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Icc] at hm ⊢
    omega
  have hpm : p m ∈ Finset.Icc 1 n := putnam_1965_a5_perm_maps_Icc hp hm1
  have hpk : p k ∈ Finset.Icc 1 n := putnam_1965_a5_perm_maps_Icc hp hk1
  simpa [Equiv.Perm.mul_apply] using putnam_1965_a5_reflect_adj hpm hpk hAdj

private lemma putnam_1965_a5_reflect_mul_self (n : ℕ) :
    putnam_1965_a5_reflect n * putnam_1965_a5_reflect n = 1 := by
  ext x
  rw [Equiv.Perm.mul_apply, putnam_1965_a5_reflect_apply,
    putnam_1965_a5_reflect_apply]
  exact putnam_1965_a5_reflectFun_involutive n x

private lemma putnam_1965_a5_good_reflect {n : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ putnam_1965_a5_goodPerms n) :
    putnam_1965_a5_reflect n * p ∈ putnam_1965_a5_goodPerms n := by
  classical
  rw [putnam_1965_a5_goodPerms] at hp ⊢
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨putnam_1965_a5_mul_mem_permsOfFinset
      (putnam_1965_a5_reflect_mem_permsOfFinset n) hp.1,
    putnam_1965_a5_cond_reflect hp.1 hp.2⟩

private lemma putnam_1965_a5_reflect_left_twice (n : ℕ) (p : Equiv.Perm ℕ) :
    putnam_1965_a5_reflect n * (putnam_1965_a5_reflect n * p) = p := by
  rw [← mul_assoc, putnam_1965_a5_reflect_mul_self n, one_mul]

private lemma putnam_1965_a5_image_Icc_succ_eq_insert (p : ℕ → ℕ) (m : ℕ) :
    (Finset.Icc 1 (m + 1)).image p =
      insert (p (m + 1)) ((Finset.Icc 1 m).image p) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlast : i = m + 1
    · left
      simp [hlast]
    · right
      refine ⟨i, ?_, rfl⟩
      omega
  · rintro (hy | ⟨i, hi, rfl⟩)
    · refine ⟨m + 1, ?_, hy.symm⟩
      omega
    · refine ⟨i, ?_, rfl⟩
      omega

private lemma putnam_1965_a5_prefix_interval_of_cond {n m : ℕ} {p : Equiv.Perm ℕ}
    (hcond : putnam_1965_a5_cond n p) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ a b : ℕ, a ≤ b ∧ (Finset.Icc 1 m).image p = Finset.Icc a b := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        refine ⟨p 1, p 1, le_rfl, ?_⟩
        ext y
        simp
      · have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hmn' : m ≤ n := by omega
        rcases ih hmpos hmn' with ⟨a, b, hab, hEq⟩
        have hstep : m + 1 ∈ Finset.Icc 2 n := by
          rw [Finset.mem_Icc]
          omega
        rcases hcond (m + 1) hstep with ⟨k, hk, hkadj⟩
        have hkprefix : k ∈ Finset.Icc 1 m := by
          rw [Finset.mem_Ico] at hk
          rw [Finset.mem_Icc]
          omega
        have hpk_mem : p k ∈ Finset.Icc a b := by
          rw [← hEq]
          exact Finset.mem_image.mpr ⟨k, hkprefix, rfl⟩
        have hpk_ge : a ≤ p k := (Finset.mem_Icc.mp hpk_mem).1
        have hpk_le : p k ≤ b := (Finset.mem_Icc.mp hpk_mem).2
        have hy_not_prefix : p (m + 1) ∉ (Finset.Icc 1 m).image p := by
          intro hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, hpi⟩
          have hik : i = m + 1 := p.injective hpi
          rw [Finset.mem_Icc] at hi
          omega
        have hy_not_interval : ¬(a ≤ p (m + 1) ∧ p (m + 1) ≤ b) := by
          have : p (m + 1) ∉ Finset.Icc a b := by
            simp [← hEq, hy_not_prefix]
          simpa [Finset.mem_Icc] using this
        rcases hkadj with hplus | hminus
        · have hy_gt_b : b < p (m + 1) := by
            by_contra hle
            exact hy_not_interval ⟨by omega, by omega⟩
          have hy_le : p (m + 1) ≤ b + 1 := by omega
          have hy_eq : p (m + 1) = b + 1 := by omega
          refine ⟨a, b + 1, by omega, ?_⟩
          rw [putnam_1965_a5_image_Icc_succ_eq_insert p m, hEq, hy_eq]
          have hsucc : a ≤ Order.succ b := by
            change a ≤ b + 1
            omega
          simpa [Nat.succ_eq_add_one] using
            (Finset.insert_Icc_right_eq_Icc_succ (a := a) (b := b) hsucc)
        · have hy_lt_a : p (m + 1) < a := by
            by_contra hge
            exact hy_not_interval ⟨by omega, by omega⟩
          have hy_eq : p (m + 1) + 1 = a := by omega
          refine ⟨p (m + 1), b, by omega, ?_⟩
          rw [putnam_1965_a5_image_Icc_succ_eq_insert p m, hEq]
          have haeq : a = Nat.succ (p (m + 1)) := by omega
          rw [haeq]
          have hy_le_b : p (m + 1) ≤ b := by omega
          simpa [Nat.succ_eq_add_one] using
            (Finset.insert_Icc_succ_left_eq_Icc
              (a := p (m + 1)) (b := b) hy_le_b)

private lemma putnam_1965_a5_endpoint_of_cond {n : ℕ} {p : Equiv.Perm ℕ}
    (hn : 1 ≤ n)
    (hp : p ∈ permsOfFinset (Finset.Icc 1 (n + 1)))
    (hcond : putnam_1965_a5_cond (n + 1) p) :
    p (n + 1) = 1 ∨ p (n + 1) = n + 1 := by
  rcases putnam_1965_a5_prefix_interval_of_cond (p := p) hcond hn (by omega)
    with ⟨a, b, hab, hEq⟩
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 (n + 1) := by
    intro y hy
    have hy' : y ∈ (Finset.Icc 1 n).image p := by
      simpa [hEq] using hy
    rcases Finset.mem_image.mp hy' with ⟨i, hi, rfl⟩
    exact putnam_1965_a5_perm_maps_Icc hp (by
      rw [Finset.mem_Icc] at hi ⊢
      omega)
  have ha_mem : a ∈ Finset.Icc a b := by simp [hab]
  have hb_mem : b ∈ Finset.Icc a b := by simp [hab]
  have ha_bounds_mem : a ∈ Finset.Icc 1 (n + 1) := hsub ha_mem
  have hb_bounds_mem : b ∈ Finset.Icc 1 (n + 1) := hsub hb_mem
  have ha_bounds : 1 ≤ a ∧ a ≤ n + 1 := by
    simpa [Finset.mem_Icc] using ha_bounds_mem
  have hb_bounds : 1 ≤ b ∧ b ≤ n + 1 := by
    simpa [Finset.mem_Icc] using hb_bounds_mem
  have ha1 : 1 ≤ a := ha_bounds.1
  have hb_le : b ≤ n + 1 := hb_bounds.2
  have hcard_image : #((Finset.Icc 1 n).image p) = n := by
    rw [Finset.card_image_of_injective _ p.injective]
    simp
  have hcard_eq : b + 1 - a = n := by
    have hcard_interval : #(Finset.Icc a b) = n := by
      rw [← hEq]
      exact hcard_image
    simpa using hcard_interval
  have hcases : (a = 1 ∧ b = n) ∨ (a = 2 ∧ b = n + 1) := by
    omega
  have hlast_mem : p (n + 1) ∈ Finset.Icc 1 (n + 1) := by
    exact putnam_1965_a5_perm_maps_Icc hp (by simp)
  have hlast_not_prefix : p (n + 1) ∉ (Finset.Icc 1 n).image p := by
    intro hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, hpi⟩
    have hi_eq : i = n + 1 := p.injective hpi
    rw [Finset.mem_Icc] at hi
    omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · right
    have hnot : ¬(1 ≤ p (n + 1) ∧ p (n + 1) ≤ n) := by
      have : p (n + 1) ∉ Finset.Icc 1 n := by
        simpa [hEq, ha, hb] using hlast_not_prefix
      simpa [Finset.mem_Icc] using this
    have hbounds : 1 ≤ p (n + 1) ∧ p (n + 1) ≤ n + 1 := by
      simpa [Finset.mem_Icc] using hlast_mem
    omega
  · left
    have hnot : ¬(2 ≤ p (n + 1) ∧ p (n + 1) ≤ n + 1) := by
      have : p (n + 1) ∉ Finset.Icc 2 (n + 1) := by
        simpa [hEq, ha, hb] using hlast_not_prefix
      simpa [Finset.mem_Icc] using this
    have hbounds : 1 ≤ p (n + 1) ∧ p (n + 1) ≤ n + 1 := by
      simpa [Finset.mem_Icc] using hlast_mem
    omega

private lemma putnam_1965_a5_card_high_succ_eq_good (n : ℕ) (hn : 1 ≤ n) :
    #(putnam_1965_a5_highPerms (n + 1)) = #(putnam_1965_a5_goodPerms n) := by
  classical
  symm
  refine Finset.card_bij
    (s := putnam_1965_a5_goodPerms n) (t := putnam_1965_a5_highPerms (n + 1))
    (fun q _ => q) ?_ ?_ ?_
  · intro q hq
    rw [putnam_1965_a5_goodPerms] at hq
    rw [putnam_1965_a5_highPerms, putnam_1965_a5_goodPerms]
    simp only [Finset.mem_filter] at hq ⊢
    rcases hq with ⟨hqmem, hqcond⟩
    refine ⟨⟨putnam_1965_a5_mem_perms_Icc_succ_of_mem hqmem,
      putnam_1965_a5_cond_succ_of_mem hn hqmem hqcond⟩, ?_⟩
    exact putnam_1965_a5_perm_fix_of_notMem hqmem (by
      rw [Finset.mem_Icc]
      omega)
  · intro a ha b hb hEq
    exact hEq
  · intro p hp
    rw [putnam_1965_a5_highPerms, putnam_1965_a5_goodPerms] at hp
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨⟨hpmem, hpcond⟩, hhigh⟩
    refine ⟨p, ?_, rfl⟩
    rw [putnam_1965_a5_goodPerms]
    simp only [Finset.mem_filter]
    exact ⟨putnam_1965_a5_mem_perms_Icc_of_high hpmem hhigh,
      putnam_1965_a5_cond_of_succ_high hpcond⟩

private lemma putnam_1965_a5_card_high_eq_low (n : ℕ) (hn : 1 ≤ n) :
    #(putnam_1965_a5_highPerms n) = #(putnam_1965_a5_lowPerms n) := by
  classical
  refine Finset.card_bij
    (s := putnam_1965_a5_highPerms n) (t := putnam_1965_a5_lowPerms n)
    (fun p _ => putnam_1965_a5_reflect n * p) ?_ ?_ ?_
  · intro p hp
    rw [putnam_1965_a5_highPerms] at hp
    simp only [Finset.mem_filter] at hp
    rw [putnam_1965_a5_lowPerms]
    simp only [Finset.mem_filter]
    rcases hp with ⟨hpgood, hlast⟩
    refine ⟨putnam_1965_a5_good_reflect hpgood, ?_⟩
    simp [Equiv.Perm.mul_apply, hlast, putnam_1965_a5_reflect_apply_right hn]
  · intro a ha b hb hEq
    change putnam_1965_a5_reflect n * a = putnam_1965_a5_reflect n * b at hEq
    exact mul_left_cancel hEq
  · intro b hb
    refine ⟨putnam_1965_a5_reflect n * b, ?_, ?_⟩
    · rw [putnam_1965_a5_lowPerms] at hb
      simp only [Finset.mem_filter] at hb
      rw [putnam_1965_a5_highPerms]
      simp only [Finset.mem_filter]
      rcases hb with ⟨hbgood, hlast⟩
      refine ⟨putnam_1965_a5_good_reflect hbgood, ?_⟩
      simp [Equiv.Perm.mul_apply, hlast, putnam_1965_a5_reflect_apply_one hn]
    · exact putnam_1965_a5_reflect_left_twice n b

private lemma putnam_1965_a5_not_high_eq_low (n : ℕ) (hn : 1 ≤ n) :
    (putnam_1965_a5_goodPerms (n + 1)).filter
        (fun p => ¬p (n + 1) = n + 1) =
      putnam_1965_a5_lowPerms (n + 1) := by
  classical
  ext p
  constructor
  · intro hp
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpgood, hnot_high⟩
    have hpgood' := hpgood
    rw [putnam_1965_a5_goodPerms] at hpgood'
    simp only [Finset.mem_filter] at hpgood'
    rcases hpgood' with ⟨hpmem, hpcond⟩
    have hend := putnam_1965_a5_endpoint_of_cond hn hpmem hpcond
    rw [putnam_1965_a5_lowPerms]
    simp only [Finset.mem_filter]
    rcases hend with hlow | hhigh
    · exact ⟨hpgood, hlow⟩
    · exact False.elim (hnot_high hhigh)
  · intro hp
    rw [putnam_1965_a5_lowPerms] at hp
    simp only [Finset.mem_filter] at hp
    rcases hp with ⟨hpgood, hlow⟩
    simp only [Finset.mem_filter]
    refine ⟨hpgood, ?_⟩
    intro hhigh
    have : n + 1 = 1 := hhigh.symm.trans hlow
    omega

private lemma putnam_1965_a5_card_good_succ (n : ℕ) (hn : 1 ≤ n) :
    #(putnam_1965_a5_goodPerms (n + 1)) = 2 * #(putnam_1965_a5_goodPerms n) := by
  classical
  let highPred : Equiv.Perm ℕ → Prop := fun p => p (n + 1) = n + 1
  have hsplit :=
    Finset.card_filter_add_card_filter_not
      (s := putnam_1965_a5_goodPerms (n + 1)) (p := highPred)
  have hhigh_def :
      (putnam_1965_a5_goodPerms (n + 1)).filter highPred =
        putnam_1965_a5_highPerms (n + 1) := by
    rw [putnam_1965_a5_highPerms]
  have hnot_def :
      (putnam_1965_a5_goodPerms (n + 1)).filter (fun p => ¬highPred p) =
        putnam_1965_a5_lowPerms (n + 1) :=
    putnam_1965_a5_not_high_eq_low n hn
  rw [hhigh_def, hnot_def] at hsplit
  have hhigh := putnam_1965_a5_card_high_succ_eq_good n hn
  have hlowhigh := putnam_1965_a5_card_high_eq_low (n + 1) (by omega)
  calc
    #(putnam_1965_a5_goodPerms (n + 1))
        = #(putnam_1965_a5_highPerms (n + 1)) +
            #(putnam_1965_a5_lowPerms (n + 1)) := hsplit.symm
    _ = #(putnam_1965_a5_goodPerms n) + #(putnam_1965_a5_goodPerms n) := by
          rw [← hlowhigh, hhigh]
    _ = 2 * #(putnam_1965_a5_goodPerms n) := by ring

private lemma putnam_1965_a5_goodPerms_card (n : ℕ) (hn : 0 < n) :
    #(putnam_1965_a5_goodPerms n) = 2 ^ (n - 1) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        rw [putnam_1965_a5_goodPerms]
        have hcond_all :
            ∀ p ∈ permsOfFinset (Finset.Icc 1 1), putnam_1965_a5_cond 1 p := by
          intro p hp m hm
          rw [Finset.mem_Icc] at hm
          omega
        rw [Finset.filter_true_of_mem hcond_all, card_perms_of_finset]
        simp
      · have hnpos : 1 ≤ n := Nat.pos_of_ne_zero hn0
        calc
          #(putnam_1965_a5_goodPerms (n + 1))
              = 2 * #(putnam_1965_a5_goodPerms n) :=
                putnam_1965_a5_card_good_succ n hnpos
          _ = 2 * 2 ^ (n - 1) := by rw [ih (by omega)]
          _ = 2 ^ n := by
            have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega]
              rw [pow_succ]
            rw [hpow]
            ring
          _ = 2 ^ ((n + 1) - 1) := by
            rw [show (n + 1) - 1 = n by omega]

abbrev putnam_1965_a5_solution : ℕ → ℕ := fun n => 2 ^ (n - 1)
-- fun n => 2^(n - 1)
/--
How many orderings of the integers from $1$ to $n$ satisfy the condition that, for every integer $i$ except the first, there exists some earlier integer in the ordering which differs from $i$ by $1$?
-/
theorem putnam_1965_a5
: ∀ n > 0, {p ∈ permsOfFinset (Finset.Icc 1 n) | ∀ m ∈ Finset.Icc 2 n, ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1}.card = putnam_1965_a5_solution n := by
  intro n hn
  rw [show {p ∈ permsOfFinset (Finset.Icc 1 n) |
        ∀ m ∈ Finset.Icc 2 n,
          ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1} =
        putnam_1965_a5_goodPerms n by
      ext p
      simp [putnam_1965_a5_goodPerms, putnam_1965_a5_cond],
    putnam_1965_a5_solution]
  exact putnam_1965_a5_goodPerms_card n hn
