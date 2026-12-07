import Mathlib

open Set Function Filter Topology

/--
Let $S$ be a finite set. A set $P$ of subsets of $S$ has the property that any two members of $P$ have at least one element in common and that $P$ cannot be extended (whilst keeping this property). Prove that $P$ contains exactly half of the subsets of $S$.
-/
theorem putnam_1964_b2
(S : Type*) [Fintype S] [Nonempty S]
(P : Finset (Set S))
(hPP : ∀ T ∈ P, ∀ U ∈ P, T ∩ U ≠ ∅)
(hPS : ¬∃ T : Set S, T ∉ P ∧ (∀ U ∈ P, T ∩ U ≠ ∅))
: (P.card = 2 ^ (Fintype.card S - 1)) :=
by
  classical
  let Pc : Finset (Set S) := Finset.image (fun T : Set S => Tᶜ) P
  have h_disjoint_of_not_mem :
      ∀ A : Set S, A ∉ P → ∃ U ∈ P, A ∩ U = ∅ := by
    intro A hA
    by_contra hnone
    exact hPS ⟨A, hA, by
      intro U hU hAU
      exact hnone ⟨U, hU, hAU⟩⟩
  have hcomp_mem_of_not_mem : ∀ A : Set S, A ∉ P → Aᶜ ∈ P := by
    intro A hA
    by_contra hAc
    rcases h_disjoint_of_not_mem A hA with ⟨U, hU, hAU⟩
    rcases h_disjoint_of_not_mem Aᶜ hAc with ⟨V, hV, hAcV⟩
    have hUVempty : U ∩ V = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hxU, hxV⟩
      by_cases hxA : x ∈ A
      · exact by simpa [hAU] using (show x ∈ A ∩ U from ⟨hxA, hxU⟩)
      · exact by simpa [hAcV] using (show x ∈ Aᶜ ∩ V from ⟨hxA, hxV⟩)
    exact (hPP U hU V hV) hUVempty
  have hnot_both : ∀ A : Set S, A ∈ P → Aᶜ ∉ P := by
    intro A hA hAc
    exact (hPP A hA Aᶜ hAc) (by simp)
  have hmemPc : ∀ A : Set S, A ∈ Pc ↔ Aᶜ ∈ P := by
    intro A
    constructor
    · intro hA
      rcases (Finset.mem_image.mp hA) with ⟨U, hUP, rfl⟩
      simpa using hUP
    · intro hA
      exact Finset.mem_image.mpr ⟨Aᶜ, hA, by simp⟩
  have hPc_card : Pc.card = P.card := by
    dsimp [Pc]
    exact Finset.card_image_of_injOn (by
      intro A _ B _ hAB
      exact compl_injective hAB)
  have hdisj : Disjoint P Pc := by
    rw [Finset.disjoint_left]
    intro A hA hAPc
    exact hnot_both A hA ((hmemPc A).mp hAPc)
  have hunion : P ∪ Pc = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro A
    by_cases hA : A ∈ P
    · exact Finset.mem_union.mpr (Or.inl hA)
    · exact Finset.mem_union.mpr
        (Or.inr ((hmemPc A).mpr (hcomp_mem_of_not_mem A hA)))
  have hdouble : 2 * P.card = Fintype.card (Set S) := by
    have hsum : (P ∪ Pc).card = P.card + Pc.card :=
      Finset.card_union_of_disjoint hdisj
    have hcard : Fintype.card (Set S) = P.card + Pc.card := by
      rw [← Finset.card_univ, ← hunion]
      exact hsum
    rw [hPc_card] at hcard
    omega
  have hpow : 2 ^ Fintype.card S = 2 * 2 ^ (Fintype.card S - 1) := by
    have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr inferInstance
    have hn : (Fintype.card S - 1) + 1 = Fintype.card S := by omega
    calc
      2 ^ Fintype.card S = 2 ^ ((Fintype.card S - 1) + 1) := by rw [hn]
      _ = 2 ^ (Fintype.card S - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (Fintype.card S - 1) := by rw [Nat.mul_comm]
  have hdouble_pow : 2 * P.card = 2 * 2 ^ (Fintype.card S - 1) := by
    calc
      2 * P.card = Fintype.card (Set S) := hdouble
      _ = 2 ^ Fintype.card S := Fintype.card_set
      _ = 2 * 2 ^ (Fintype.card S - 1) := hpow
  exact Nat.mul_left_cancel (by norm_num) hdouble_pow
