import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.good_of_cert`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.good_of_cert`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/good_of_cert/`
belong to this obligation.
-/

namespace Submission.Obl.good_of_cert

open Imo2022P6

/-- `Fin m` is the same as the interval `{1, …, m}`. -/
def finIccEquiv (m : ℕ) : Fin m ≃ Finset.Icc 1 m where
  toFun i := ⟨i.val + 1, by
    rw [Finset.mem_Icc]
    exact ⟨by omega, Nat.succ_le_of_lt i.isLt⟩⟩
  invFun x := ⟨x.val - 1, by
    have hx : 1 ≤ x.val ∧ x.val ≤ m := Finset.mem_Icc.1 x.2
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv x := by
    apply Subtype.ext
    have hx : 1 ≤ x.val ∧ x.val ≤ m := Finset.mem_Icc.1 x.2
    show x.val - 1 + 1 = x.val
    omega

/-- Every cell of a board of order at least two has a neighbour. -/
lemma exists_adjacent_of_two_le {N : ℕ} (hN : 2 ≤ N) (c : Cell N) :
    ∃ d : Cell N, Adjacent c d := by
  obtain ⟨i, j⟩ := c
  by_cases h : i.val + 1 < N
  · refine ⟨(⟨i.val + 1, h⟩, j), ?_⟩
    show Nat.dist i.val (i.val + 1) + Nat.dist j.val j.val = 1
    have h1 : Nat.dist i.val (i.val + 1) = 1 := by unfold Nat.dist; omega
    have h2 : Nat.dist j.val j.val = 0 := Nat.dist_self _
    omega
  · have hi : 0 < i.val := by omega
    refine ⟨(⟨i.val - 1, by omega⟩, j), ?_⟩
    show Nat.dist i.val (i.val - 1) + Nat.dist j.val j.val = 1
    have h1 : Nat.dist i.val (i.val - 1) = 1 := by unfold Nat.dist; omega
    have h2 : Nat.dist j.val j.val = 0 := Nat.dist_self _
    omega

theorem exists_nordic_of_cert (N : ℕ) (hN : 1 ≤ N) (S : Finset (Cell N)) (ord : List (Cell N))
    (hS : ∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Adjacent c c')
    (hnodup : ord.Nodup) (hmem : ∀ c, c ∈ ord ↔ c ∉ S) (hne : ord ≠ [])
    (hpar : ∀ (pre post : List (Cell N)) (c : Cell N),
      ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Adjacent c p) :
    ∃ ns : NordicSquare N,
      (∀ c : Cell N, NordicSquare.Valley ns c → (ns c : ℕ) = 1) ∧
      (∀ c : Cell N,
        (∃ c' : Cell N, Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) →
        (∃ c' : Cell N, Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) →
        ∃! c' : Cell N, Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) := by
  classical
  let l : List (Cell N) := ord ++ S.toList
  have hl_nodup : l.Nodup := by
    rw [show l = ord ++ S.toList from rfl, List.nodup_append']
    refine ⟨hnodup, S.nodup_toList, ?_⟩
    intro a ha hb
    exact (hmem a).1 ha (by simpa using hb)
  have hl_mem : ∀ c : Cell N, c ∈ l := by
    intro c
    by_cases hc : c ∈ S
    · exact List.mem_append_right ord (by simpa using hc)
    · exact List.mem_append_left S.toList ((hmem c).2 hc)
  have hl_len : l.length = N ^ 2 := by
    have h1 : l.length = ord.length + S.card := by
      simp [l, Finset.length_toList]
    have h3 : ord.toFinset = Sᶜ := by
      ext c
      rw [List.mem_toFinset, hmem c, Finset.mem_compl]
    have h2 : ord.length = (Sᶜ).card := by
      rw [← List.toFinset_card_of_nodup hnodup, h3]
    have h4 : S.card + (Sᶜ).card = Fintype.card (Cell N) := Finset.card_add_card_compl S
    have h5 : Fintype.card (Cell N) = N ^ 2 := by
      simp [Imo2022P6.Cell, pow_two]
    omega
  let g : Fin l.length ≃ Cell N := List.Nodup.getEquivOfForallMemList l hl_nodup hl_mem
  let pos : Cell N → ℕ := fun c => (g.symm c).val
  have hpos_get : ∀ i : Fin l.length, pos (l.get i) = i.val := by
    intro i
    have h : g.symm (l.get i) = i := Equiv.symm_apply_apply g i
    simpa [pos] using congrArg Fin.val h
  have hpos_surj : ∀ c : Cell N, ∃ i : Fin l.length, l.get i = c := by
    intro c
    exact ⟨g.symm c, g.apply_symm_apply c⟩
  let e : Cell N ≃ Fin (N ^ 2) := g.symm.trans (finCongr hl_len)
  let ns : NordicSquare N := e.trans (finIccEquiv (N ^ 2))
  have hns_val : ∀ c : Cell N, (ns c : ℕ) = pos c + 1 := by
    intro c
    simp [ns, e, pos, finIccEquiv]
  have hord_le : ord.length ≤ l.length := by
    simp [l]
  have hget_ord : ∀ (i : Fin l.length) (h : i.val < ord.length),
      l.get i = ord.get ⟨i.val, h⟩ := by
    intro i h
    rw [List.get_eq_getElem]
    show (ord ++ S.toList)[i.val] = ord[i.val]'h
    rw [List.getElem_append_left h]
  have hpos_ord : ∀ j : Fin ord.length, pos (ord.get j) = j.val := by
    intro j
    have hj : j.val < l.length := lt_of_lt_of_le j.isLt hord_le
    have hget : l.get ⟨j.val, hj⟩ = ord.get ⟨j.val, j.isLt⟩ := hget_ord ⟨j.val, hj⟩ j.isLt
    have h := hpos_get ⟨j.val, hj⟩
    rw [hget] at h
    exact h
  have hpos_eq_idx : ∀ {d : Cell N}, d ∈ ord → pos d = ord.idxOf d := by
    intro d hd
    have hlt : ord.idxOf d < ord.length := List.idxOf_lt_length_iff.2 hd
    conv_lhs => rw [← List.idxOf_get (l := ord) hlt]
    exact hpos_ord ⟨ord.idxOf d, hlt⟩
  have hpos_mem_ord : ∀ {c : Cell N}, pos c < ord.length → c ∈ ord := by
    intro c hlt
    have hltl : pos c < l.length := lt_of_lt_of_le hlt hord_le
    have h1 : l.get ⟨pos c, hltl⟩ = ord.get ⟨pos c, hlt⟩ := hget_ord ⟨pos c, hltl⟩ hlt
    have h2 : l.get ⟨pos c, hltl⟩ = c := by
      show l.get (g.symm c) = c
      exact g.apply_symm_apply c
    rw [h2] at h1
    rw [h1]
    exact List.get_mem ord ⟨pos c, hlt⟩
  have hget_mem_ord_pos : ∀ (i : Fin l.length), l.get i ∈ ord → i.val < ord.length := by
    intro i hi
    have h1 : l.idxOf (l.get i) = i.val := List.get_idxOf hl_nodup i
    have h2 : l.idxOf (l.get i) = ord.idxOf (l.get i) := by
      simpa using List.idxOf_append_of_mem (l₁ := ord) (l₂ := S.toList) hi
    have h3 : ord.idxOf (l.get i) < ord.length := List.idxOf_lt_length_iff.2 hi
    omega
  have hdecomp : ∀ (i : Fin l.length) (h : i.val < ord.length),
      ord = ord.take i.val ++ l.get i :: ord.drop (i.val + 1) := by
    intro i h
    conv_lhs => rw [← List.take_append_drop i.val ord]
    rw [List.drop_eq_getElem_cons h, List.get_eq_getElem]
    show ord.take i.val ++ (ord[i.val] :: ord.drop (i.val + 1)) =
      ord.take i.val ++ ((ord ++ S.toList)[i.val] :: ord.drop (i.val + 1))
    rw [List.getElem_append_left h]
  have hpar_at : ∀ (i : Fin l.length) (h : i.val < ord.length),
      ord.take i.val = [] ∨ ∃! p, p ∈ ord.take i.val ∧ Adjacent (l.get i) p :=
    fun i h => hpar _ _ _ (hdecomp i h)
  have hsmaller : ∀ (i : Fin l.length) (h : i.val < ord.length) (d : Cell N),
      (Adjacent (l.get i) d ∧ (ns d : ℕ) < (ns (l.get i) : ℕ)) ↔
        (d ∈ ord.take i.val ∧ Adjacent (l.get i) d) := by
    intro i h d
    constructor
    · rintro ⟨hadj, hlt⟩
      obtain ⟨j, rfl⟩ := hpos_surj d
      rw [hns_val, hns_val, hpos_get, hpos_get] at hlt
      have hj : j.val < i.val := by omega
      have hjlen : j.val < ord.length := lt_trans hj h
      have hd_eq : l.get j = ord.get ⟨j.val, hjlen⟩ := hget_ord j hjlen
      constructor
      · rw [hd_eq]
        rw [List.mem_take_iff_idxOf_lt (List.get_mem ord ⟨j.val, hjlen⟩)]
        rw [List.get_idxOf hnodup]
        exact hj
      · exact hadj
    · rintro ⟨hmt, hadj⟩
      have hd_ord : d ∈ ord := List.mem_of_mem_take hmt
      have hpos_d : pos d = ord.idxOf d := hpos_eq_idx hd_ord
      have hpd : pos d < i.val := by
        rw [hpos_d]
        exact (List.mem_take_iff_idxOf_lt hd_ord).1 hmt
      refine ⟨hadj, ?_⟩
      rw [hns_val, hns_val, hpos_get]
      omega
  have hns_lt_of_ord_of_S : ∀ {c d : Cell N}, c ∈ S → d ∈ ord → (ns d : ℕ) < (ns c : ℕ) := by
    intro c d hc hd
    rw [hns_val, hns_val]
    have hpd : pos d < ord.length := by
      rw [hpos_eq_idx hd]
      exact List.idxOf_lt_length_iff.2 hd
    have hpc : ord.length ≤ pos c := by
      apply Nat.le_of_not_lt
      intro h
      exact (hmem c).1 (hpos_mem_ord h) hc
    omega
  have hG2_S : ∀ {c : Cell N}, c ∈ S →
      ¬ (∃ c' : Cell N, Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) := by
    rintro c hc ⟨d, hadj, hlt⟩
    have hdS : d ∉ S := fun hd => hS c hc d hd hadj
    have hd_ord : d ∈ ord := (hmem d).2 hdS
    exact absurd (hns_lt_of_ord_of_S hc hd_ord) (not_lt.mpr (le_of_lt hlt))
  have hS_empty_one : N = 1 → S = ∅ := by
    intro hN1
    rw [← Finset.card_eq_zero]
    have h2 : l.length = ord.length + S.card := by
      simp [l, Finset.length_toList]
    have h3 : 0 < ord.length := by
      rw [List.length_pos_iff]
      exact hne
    have h1 : l.length = 1 := by rw [hl_len, hN1]; norm_num
    omega
  have hneigh_or : ∀ c : Cell N, (∃ d : Cell N, Adjacent c d) ∨ S = ∅ := by
    intro c
    by_cases h2 : 2 ≤ N
    · exact Or.inl (exists_adjacent_of_two_le h2 c)
    · exact Or.inr (hS_empty_one (by omega))
  have hG1 : ∀ c : Cell N, NordicSquare.Valley ns c → (ns c : ℕ) = 1 := by
    intro c hv
    by_cases hcS : c ∈ S
    · exfalso
      rcases hneigh_or c with ⟨d, hadj⟩ | hSe
      · have hdS : d ∉ S := fun hd => hS c hcS d hd hadj
        have hd_ord : d ∈ ord := (hmem d).2 hdS
        exact absurd (hv d hadj) (not_lt.mpr (le_of_lt (hns_lt_of_ord_of_S hcS hd_ord)))
      · rw [hSe] at hcS
        simp at hcS
    · have hc_ord : c ∈ ord := (hmem c).2 hcS
      obtain ⟨i, rfl⟩ := hpos_surj c
      have hilen : i.val < ord.length := hget_mem_ord_pos i hc_ord
      by_cases hi : i.val = 0
      · rw [hns_val, hpos_get, hi, zero_add]
      · exfalso
        have hi1 : 1 ≤ i.val := by omega
        rcases hpar_at i hilen with hnil | ⟨p, ⟨hmt, hadj⟩, _⟩
        · have hlen : (ord.take i.val).length = i.val := by
            rw [List.length_take]
            omega
          rw [hnil] at hlen
          simp at hlen
          omega
        · have hp_ord : p ∈ ord := List.mem_of_mem_take hmt
          have hpos_p : pos p = ord.idxOf p := hpos_eq_idx hp_ord
          have hplt : pos p < pos (l.get i) := by
            rw [hpos_get, hpos_p]
            exact (List.mem_take_iff_idxOf_lt hp_ord).1 hmt
          have hlt : (ns p : ℕ) < (ns (l.get i) : ℕ) := by
            rw [hns_val, hns_val]
            omega
          exact absurd (hv p hadj) (not_lt.mpr (le_of_lt hlt))
  refine ⟨ns, hG1, ?_⟩
  intro c hbig hsmall
  by_cases hcS : c ∈ S
  · exact absurd hbig (hG2_S hcS)
  · have hc_ord : c ∈ ord := (hmem c).2 hcS
    obtain ⟨i, rfl⟩ := hpos_surj c
    have hilen : i.val < ord.length := hget_mem_ord_pos i hc_ord
    by_cases hi : i.val = 0
    · exfalso
      obtain ⟨d, hd, hlt⟩ := hsmall
      rw [hns_val, hns_val, hpos_get, hi] at hlt
      omega
    · have hi1 : 1 ≤ i.val := by omega
      rcases hpar_at i hilen with hnil | ⟨p, hp, huniq⟩
      · exfalso
        have hlen : (ord.take i.val).length = i.val := by
          rw [List.length_take]
          omega
        rw [hnil] at hlen
        simp at hlen
        omega
      · refine ⟨p, (hsmaller i hilen p).2 hp, ?_⟩
        intro y hy
        exact huniq y ((hsmaller i hilen y).1 hy)

end Submission.Obl.good_of_cert

theorem Submission.good_of_cert : ∀ (n : ℕ+) (S : Finset (Imo2022P6.Cell ↑n)) (ord : List (Imo2022P6.Cell ↑n)), ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (↑n))) (c : Imo2022P6.Cell (↑n)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) → ∃ ns : Imo2022P6.NordicSquare ↑n, (∀ c : Imo2022P6.Cell (↑n), Imo2022P6.NordicSquare.Valley ns c → (ns c : ℕ) = 1) ∧ (∀ c : Imo2022P6.Cell (↑n), (∃ c' : Imo2022P6.Cell (↑n), Imo2022P6.Adjacent c c' ∧ (ns c : ℕ) < (ns c' : ℕ)) → (∃ c' : Imo2022P6.Cell (↑n), Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) → ∃! c' : Imo2022P6.Cell (↑n), Imo2022P6.Adjacent c c' ∧ (ns c' : ℕ) < (ns c : ℕ)) := by
  intro n S ord h
  rcases h with ⟨hS, hnodup, hmem, hne, hpar⟩
  exact Submission.Obl.good_of_cert.exists_nordic_of_cert (↑n) n.2 S ord
    hS hnodup hmem hne hpar
