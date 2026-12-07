import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p3.edge_dihedral`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p3__edge_dihedral`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p3__edge_dihedral/`
belong to this obligation.
-/

namespace Submission.Obl.p3__edge_dihedral

open Fin

lemma add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : Fin n) : k + 1 ≠ k := by
  intro hEq
  have h1 : (1 : Fin n) = 0 := by
    have hc := congrArg (fun x : Fin n => x - k) hEq
    simpa using hc
  have hv1 : ((1 : Fin n) : ℕ) = 0 := by rw [h1]; rfl
  rw [Fin.val_one'] at hv1
  have hd : n ∣ 1 := Nat.dvd_of_mod_eq_zero hv1
  have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hd
  omega

lemma pair_eq_imp {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u v k : Fin n}
    (h : ({u, v} : Finset (Fin n)) = {k, k + 1}) : v = u + 1 ∨ v = u - 1 := by
  have hu : u = k ∨ u = k + 1 := by
    have hmem : u ∈ ({k, k + 1} : Finset (Fin n)) := by
      rw [← h]
      exact Finset.mem_insert_self u {v}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hv : v = k ∨ v = k + 1 := by
    have hmem : v ∈ ({k, k + 1} : Finset (Fin n)) := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hu with hu | hu
  · rcases hv with hv | hv
    · exfalso
      rw [hu, hv] at h
      have hmem : k + 1 ∈ ({k, k} : Finset (Fin n)) := by
        rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (k + 1))
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hh | hh
      · exact add_one_ne_self hn k hh
      · exact add_one_ne_self hn k hh
    · left
      rw [hu, hv]
  · rcases hv with hv | hv
    · right
      rw [hu, hv]
      abel
    · exfalso
      rw [hu, hv] at h
      have hmem : k ∈ ({k + 1, k + 1} : Finset (Fin n)) := by
        rw [h]
        exact Finset.mem_insert_self k {k + 1}
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hh | hh
      · exact add_one_ne_self hn k hh.symm
      · exact add_one_ne_self hn k hh.symm

lemma one_ne_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  intro h
  have hv := congrArg (fun x : Fin (m + 1) => (x : ℕ)) h
  have hv1 : ((1 : Fin (m + 1)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [hv1, Fin.coe_neg_one] at hv
  omega

lemma rev_eq_neg_sub_one {n : ℕ} [NeZero n] (j : Fin n) : Fin.rev j = -j - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [← Fin.last_sub j]
  have hlast : (Fin.last m : Fin (m + 1)) = -1 := by
    ext
    simp [Fin.coe_neg_one]
  rw [hlast]
  abel

lemma mk_add_one {n : ℕ} [NeZero n] {k : ℕ} (hk : k + 1 < n) (hk' : k < n) :
    (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one']
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.mod_eq_of_lt hk

lemma mk_sub_one {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) (hk0 : k ≠ 0) (hk' : k - 1 < n) :
    (⟨k, hk⟩ : Fin n) - 1 = ⟨k - 1, hk'⟩ := by
  have hne : (⟨k, hk⟩ : Fin n) ≠ 0 := by
    intro h
    apply hk0
    have := congrArg (fun x : Fin n => (x : ℕ)) h
    simpa using this
  ext
  rw [Fin.val_sub_one_of_ne_zero hne]

end Submission.Obl.p3__edge_dihedral

namespace Submission.Obl.p3__edge_dihedral

open Fin

lemma mk_zero_eq_zero {n : ℕ} [NeZero n] (hk : 0 < n) : (⟨0, hk⟩ : Fin n) = 0 := rfl

lemma mk_one_eq_one {n : ℕ} [NeZero n] (hk : 1 < n) : (⟨1, hk⟩ : Fin n) = 1 := by
  ext
  rw [Fin.val_one']
  exact (Nat.mod_eq_of_lt hk).symm

lemma mk_succ_sub_one {n : ℕ} [NeZero n] {k : ℕ} (hk : k + 1 < n) (hk' : k < n) :
    (⟨k + 1, hk⟩ : Fin n) - 1 = ⟨k, hk'⟩ := by
  have hne : (⟨k + 1, hk⟩ : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg (fun x : Fin n => (x : ℕ)) h
    simp at hv
  ext
  rw [Fin.val_sub_one_of_ne_zero hne]
  simp

lemma fixed_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, ∃ k : Fin n, ({σ j, σ (j + 1)} : Finset (Fin n)) = {k, k + 1})
    (h0 : σ 0 = 0) :
    (∀ j : Fin n, σ j = j) ∨ (∀ j : Fin n, σ j = -j) := by
  have h2 : 2 ≤ n := by omega
  have hstep : ∀ j : Fin n, σ (j + 1) = σ j + 1 ∨ σ (j + 1) = σ j - 1 := fun j =>
    pair_eq_imp h2 (h j).choose_spec
  have h1 : σ 1 = 1 ∨ σ 1 = -1 := by
    have hh := hstep 0
    simpa [h0] using hh
  rcases h1 with h1 | h1
  · left
    have key : ∀ k : ℕ, ∀ hk : k < n, σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases k with _ | k
        · rw [mk_zero_eq_zero hk, h0]
        · rcases k with _ | k
          · rw [mk_one_eq_one hk]
            exact h1
          · have hk1 : k + 1 < n := by omega
            have hσj : σ ⟨k + 1, hk1⟩ = ⟨k + 1, hk1⟩ := ih (k + 1) (by omega) hk1
            have hadj := hstep ⟨k + 1, hk1⟩
            rw [hσj, mk_add_one hk hk1] at hadj
            rcases hadj with hadj | hadj
            · exact hadj
            · exfalso
              have hk' : k < n := by omega
              rw [mk_succ_sub_one hk1 hk'] at hadj
              have hσk : σ ⟨k, hk'⟩ = ⟨k, hk'⟩ := ih k (by omega) hk'
              rw [← hσk] at hadj
              have hinj := σ.injective hadj
              simp at hinj
              omega
    intro j
    exact key j.val j.isLt
  · right
    have key : ∀ k : ℕ, ∀ hk : k < n, σ ⟨k, hk⟩ = -⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases k with _ | k
        · rw [mk_zero_eq_zero hk, h0]
          simp
        · rcases k with _ | k
          · rw [mk_one_eq_one hk]
            exact h1
          · have hk1 : k + 1 < n := by omega
            have hσj : σ ⟨k + 1, hk1⟩ = -⟨k + 1, hk1⟩ := ih (k + 1) (by omega) hk1
            have hadj := hstep ⟨k + 1, hk1⟩
            rw [hσj, mk_add_one hk hk1] at hadj
            rcases hadj with hadj | hadj
            · exfalso
              have hk' : k < n := by omega
              have hneg : (-⟨k + 1, hk1⟩ : Fin n) + 1 = -⟨k, hk'⟩ := by
                rw [← mk_succ_sub_one hk1 hk']
                abel
              rw [hneg] at hadj
              have hσk : σ ⟨k, hk'⟩ = -⟨k, hk'⟩ := ih k (by omega) hk'
              rw [← hσk] at hadj
              have hinj := σ.injective hadj
              simp at hinj
              omega
            · have hneg : (-⟨k + 1, hk1⟩ : Fin n) - 1 = -⟨k + 2, hk⟩ := by
                have hh : (⟨k + 1, hk1⟩ : Fin n) + 1 = ⟨k + 2, hk⟩ := mk_add_one hk hk1
                rw [← hh]
                abel
              rw [hneg] at hadj
              exact hadj
    intro j
    exact key j.val j.isLt


lemma perm_rot_or_rev {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, ∃ k : Fin n, ({σ j, σ (j + 1)} : Finset (Fin n)) = {k, k + 1}) :
    (∃ i : Fin n, ∀ j : Fin n, σ j = j + i) ∨
      (∃ i : Fin n, ∀ j : Fin n, σ j = Fin.rev j + i) := by
  let a : Fin n := σ 0
  let ρ : Equiv.Perm (Fin n) := σ.trans (finCycle (-a))
  have hρ0 : ρ 0 = 0 := by simp [ρ, a]
  have hρ : ∀ j : Fin n, ∃ k : Fin n, ({ρ j, ρ (j + 1)} : Finset (Fin n)) = {k, k + 1} := by
    intro j
    obtain ⟨k, hk⟩ := h j
    refine ⟨k + (-a), ?_⟩
    have himg := congrArg (Finset.image (finCycle (-a))) hk
    simp only [Finset.image_insert, Finset.image_singleton] at himg
    simpa [ρ, Equiv.trans_apply, finCycle_apply, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      using himg
  rcases fixed_zero hn ρ hρ hρ0 with hid | hneg
  · left
    refine ⟨a, fun j => ?_⟩
    have hρj : ρ j = σ j - a := by
      simp [ρ, Equiv.trans_apply, finCycle_apply, sub_eq_add_neg]
    calc σ j = (σ j - a) + a := by abel
      _ = ρ j + a := by rw [← hρj]
      _ = j + a := by rw [hid j]
  · right
    refine ⟨a + 1, fun j => ?_⟩
    have hρj : ρ j = σ j - a := by
      simp [ρ, Equiv.trans_apply, finCycle_apply, sub_eq_add_neg]
    have hσ : σ j = a - j := by
      calc σ j = (σ j - a) + a := by abel
        _ = ρ j + a := by rw [← hρj]
        _ = -j + a := by rw [hneg j]
        _ = a - j := by abel
    have hrev : Fin.rev j + (a + 1) = a - j := by
      rw [rev_eq_neg_sub_one j]
      abel
    rw [hσ, ← hrev]


lemma perm_rot_of_le_two {n : ℕ} (hn0 : n ≠ 0) (hn : n ≤ 2) (σ : Equiv.Perm (Fin n)) :
    ∃ i : Fin n, ∀ j : Fin n, σ j = j + i := by
  interval_cases n
  · exact absurd rfl hn0
  · exact (show ∀ σ : Equiv.Perm (Fin 1), ∃ i : Fin 1, ∀ j : Fin 1, σ j = j + i
      from by decide) σ
  · exact (show ∀ σ : Equiv.Perm (Fin 2), ∃ i : Fin 2, ∀ j : Fin 2, σ j = j + i
      from by decide) σ

end Submission.Obl.p3__edge_dihedral

theorem Submission.p3.edge_dihedral : ∀ (S : Finset ℕ) (p₁ p₂ : Fin S.card ≃ ↥S), (Finset.univ.image (fun j : Fin S.card => ({((p₁ j : ℕ)), ((p₁ (finRotate S.card j) : ℕ))} : Finset ℕ))) = (Finset.univ.image (fun j : Fin S.card => ({((p₂ j : ℕ)), ((p₂ (finRotate S.card j) : ℕ))} : Finset ℕ))) → S.Nonempty → (∃ i : Fin S.card, ∀ j : Fin S.card, p₂ j = p₁ (j + i)) ∨ (∃ i : Fin S.card, ∀ j : Fin S.card, p₂ j = p₁ (Fin.rev j + i)) := by
  intro S p₁ p₂ hE hne
  let σ : Equiv.Perm (Fin S.card) := p₂.trans p₁.symm
  have hp : ∀ j : Fin S.card, p₂ j = p₁ (σ j) := fun j =>
    (Equiv.apply_symm_apply p₁ (p₂ j)).symm
  have hne0 : S.card ≠ 0 := Finset.card_ne_zero.mpr hne
  by_cases hsmall : S.card ≤ 2
  · obtain ⟨i, hi⟩ := Submission.Obl.p3__edge_dihedral.perm_rot_of_le_two hne0 hsmall σ
    exact Or.inl ⟨i, fun j => by rw [hp j, hi j]⟩
  · have hn3 : 3 ≤ S.card := by omega
    haveI : NeZero S.card := ⟨by omega⟩
    have hAdj : ∀ j : Fin S.card, ∃ k : Fin S.card,
        ({σ j, σ (j + 1)} : Finset (Fin S.card)) = {k, k + 1} := by
      intro j
      have hmem : ({((p₂ j : ℕ)), ((p₂ (finRotate S.card j) : ℕ))} : Finset ℕ) ∈
          Finset.univ.image (fun k : Fin S.card =>
            ({((p₁ k : ℕ)), ((p₁ (finRotate S.card k) : ℕ))} : Finset ℕ)) := by
        rw [hE]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      rw [Finset.mem_image] at hmem
      obtain ⟨k, -, hk⟩ := hmem
      refine ⟨k, ?_⟩
      have hAB : ({p₂ j, p₂ (finRotate S.card j)} : Finset ↥S) =
          ({p₁ k, p₁ (finRotate S.card k)} : Finset ↥S) := by
        apply Finset.image_injective Subtype.val_injective
        simpa only [Finset.image_insert, Finset.image_singleton] using hk.symm
      have hσeq : ({σ j, σ (finRotate S.card j)} : Finset (Fin S.card)) =
          {k, finRotate S.card k} := by
        have himg := congrArg (Finset.image p₁.symm) hAB
        simp only [Finset.image_insert, Finset.image_singleton] at himg
        simpa [σ, Equiv.trans_apply] using himg
      simpa [finRotate_apply] using hσeq
    rcases Submission.Obl.p3__edge_dihedral.perm_rot_or_rev hn3 σ hAdj with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i, fun j => by rw [hp j, hi j]⟩
    · exact Or.inr ⟨i, fun j => by rw [hp j, hi j]⟩
