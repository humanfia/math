import Mathlib

open Nat Metric
open scoped InnerProductSpace

private abbrev Putnam2002A2Space := EuclideanSpace ℝ (Fin 3)

private lemma putnam_2002_a2_exists_nonzero_orthogonal_two
    (P Q : Putnam2002A2Space) :
    ∃ V : Putnam2002A2Space, V ≠ 0 ∧ ⟪P, V⟫_ℝ = 0 ∧ ⟪Q, V⟫_ℝ = 0 := by
  let K : Submodule ℝ Putnam2002A2Space :=
    (ℝ ∙ P : Submodule ℝ Putnam2002A2Space) ⊔
      (ℝ ∙ Q : Submodule ℝ Putnam2002A2Space)
  have hKle : Module.finrank ℝ K ≤ 2 := by
    have hP :
        Module.finrank ℝ (↥(ℝ ∙ P : Submodule ℝ Putnam2002A2Space)) ≤ 1 := by
      by_cases h : P = 0
      · rw [(Submodule.span_singleton_eq_bot (R := ℝ)).mpr h]
        simp
      · rw [finrank_span_singleton h]
    have hQ :
        Module.finrank ℝ (↥(ℝ ∙ Q : Submodule ℝ Putnam2002A2Space)) ≤ 1 := by
      by_cases h : Q = 0
      · rw [(Submodule.span_singleton_eq_bot (R := ℝ)).mpr h]
        simp
      · rw [finrank_span_singleton h]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (ℝ ∙ P : Submodule ℝ Putnam2002A2Space)
      (ℝ ∙ Q : Submodule ℝ Putnam2002A2Space)
    change Module.finrank ℝ
      (↥((ℝ ∙ P : Submodule ℝ Putnam2002A2Space) ⊔
        (ℝ ∙ Q : Submodule ℝ Putnam2002A2Space))) ≤ 2
    omega
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have hE : Module.finrank ℝ Putnam2002A2Space = 3 := by
    simp [Putnam2002A2Space]
  have horthpos : 0 < Module.finrank ℝ Kᗮ := by
    rw [hE] at hsum
    omega
  have hnontriv : Nontrivial Kᗮ := Module.finrank_pos_iff.mp horthpos
  obtain ⟨v, hvne⟩ := exists_ne (0 : Kᗮ)
  have hvK : (v : Putnam2002A2Space) ∈ Kᗮ := v.property
  have hvorth := (Submodule.mem_orthogonal K (v : Putnam2002A2Space)).mp hvK
  refine ⟨(v : Putnam2002A2Space), ?_, ?_, ?_⟩
  · intro hv0
    exact hvne (Subtype.ext hv0)
  · have hPmem : P ∈ K := by
      exact (show (ℝ ∙ P : Submodule ℝ Putnam2002A2Space) ≤ K from le_sup_left)
        (Submodule.mem_span_singleton_self P)
    exact hvorth P hPmem
  · have hQmem : Q ∈ K := by
      exact (show (ℝ ∙ Q : Submodule ℝ Putnam2002A2Space) ≤ K from le_sup_right)
        (Submodule.mem_span_singleton_self Q)
    exact hvorth Q hQmem

private lemma putnam_2002_a2_exists_oriented_four
    {S : Set Putnam2002A2Space} {s : Finset Putnam2002A2Space}
    (hsS : (s : Set Putnam2002A2Space) = S) (hscard : s.card = 5)
    {P Q V : Putnam2002A2Space} (hPs : P ∈ s) (hQs : Q ∈ s) (hPQ : P ≠ Q)
    (hVne : V ≠ 0) (hPV : ⟪P, V⟫_ℝ = 0) (hQV : ⟪Q, V⟫_ℝ = 0) :
    ∃ W : Putnam2002A2Space,
      W ≠ 0 ∧ (S ∩ {R : Putnam2002A2Space | ⟪R, W⟫_ℝ ≥ 0}).encard ≥ 4 := by
  classical
  let rest : Finset Putnam2002A2Space := (s.erase P).erase Q
  have hrestcard : rest.card = 3 := by
    have hQmem : Q ∈ s.erase P := by
      simp [Finset.mem_erase, hQs, hPQ.symm]
    rw [show rest = (s.erase P).erase Q by rfl]
    rw [Finset.card_erase_of_mem hQmem, Finset.card_erase_of_mem hPs, hscard]
  have finish (W : Putnam2002A2Space) (hWne : W ≠ 0)
      (hPW : 0 ≤ ⟪P, W⟫_ℝ) (hQW : 0 ≤ ⟪Q, W⟫_ℝ)
      (good : Finset Putnam2002A2Space) (hgood_sub : good ⊆ rest)
      (hgood_card : 2 ≤ good.card)
      (hgood_hemi : ∀ R ∈ good, 0 ≤ ⟪R, W⟫_ℝ) :
      ∃ W : Putnam2002A2Space,
        W ≠ 0 ∧ (S ∩ {R : Putnam2002A2Space | ⟪R, W⟫_ℝ ≥ 0}).encard ≥ 4 := by
    let u : Finset Putnam2002A2Space := insert P (insert Q good)
    have hPnot_rest : P ∉ rest := by
      simp [rest]
    have hQnot_rest : Q ∉ rest := by
      simp [rest]
    have hPnot_good : P ∉ good := by
      intro hp
      exact hPnot_rest (hgood_sub hp)
    have hQnot_good : Q ∉ good := by
      intro hq
      exact hQnot_rest (hgood_sub hq)
    have hPnot_insert : P ∉ insert Q good := by
      simp [hPQ, hPnot_good]
    have hucard : 4 ≤ u.card := by
      rw [show u = insert P (insert Q good) by rfl]
      rw [Finset.card_insert_of_notMem hPnot_insert,
        Finset.card_insert_of_notMem hQnot_good]
      omega
    have hu_subset :
        (u : Set Putnam2002A2Space) ⊆
          S ∩ {R : Putnam2002A2Space | ⟪R, W⟫_ℝ ≥ 0} := by
      intro R hR
      rw [show u = insert P (insert Q good) by rfl] at hR
      simp only [Finset.mem_coe, Finset.mem_insert] at hR
      constructor
      · rw [← hsS]
        rcases hR with rfl | hR
        · exact hPs
        · rcases hR with rfl | hRgood
          · exact hQs
          · have hRrest : R ∈ rest := hgood_sub hRgood
            have hReraseP : R ∈ s.erase P := (Finset.mem_erase.mp hRrest).2
            exact (Finset.mem_erase.mp hReraseP).2
      · rcases hR with rfl | hR
        · simpa [ge_iff_le] using hPW
        · rcases hR with rfl | hRgood
          · simpa [ge_iff_le] using hQW
          · simpa [ge_iff_le] using hgood_hemi R hRgood
    refine ⟨W, hWne, ?_⟩
    have hmono :
        (u : Set Putnam2002A2Space).encard ≤
          (S ∩ {R : Putnam2002A2Space | ⟪R, W⟫_ℝ ≥ 0}).encard :=
      Set.encard_le_encard hu_subset
    have huenc : (u : Set Putnam2002A2Space).encard = u.card := by
      simp
    have hfour : (4 : ℕ∞) ≤ (u : Set Putnam2002A2Space).encard := by
      rw [huenc]
      exact_mod_cast hucard
    exact le_trans hfour hmono
  let good : Finset Putnam2002A2Space := rest.filter fun R => 0 ≤ ⟪R, V⟫_ℝ
  by_cases hgood : 2 ≤ good.card
  · exact finish V hVne (by simp [hPV]) (by simp [hQV]) good
      (by simp [good]) hgood
      (by
        intro R hR
        exact (Finset.mem_filter.mp hR).2)
  · let bad : Finset Putnam2002A2Space := rest.filter fun R => ¬ 0 ≤ ⟪R, V⟫_ℝ
    have hsum := Finset.card_filter_add_card_filter_not
      (s := rest) (p := fun R => 0 ≤ ⟪R, V⟫_ℝ)
    have hbadcard : 2 ≤ bad.card := by
      have hsum' : good.card + bad.card = rest.card := by
        simpa [good, bad] using hsum
      rw [hrestcard] at hsum'
      omega
    have hnegne : -V ≠ 0 := neg_ne_zero.mpr hVne
    exact finish (-V) hnegne (by simp [hPV]) (by simp [hQV]) bad
      (by simp [bad]) hbadcard
      (by
        intro R hR
        have hxnot : ¬ 0 ≤ ⟪R, V⟫_ℝ := (Finset.mem_filter.mp hR).2
        have hxlt : ⟪R, V⟫_ℝ < 0 := not_le.mp hxnot
        simp
        linarith)

/--
Given any five points on a sphere, show that some four of them must lie on a closed hemisphere.
-/
theorem putnam_2002_a2
(unit_sphere : Set (EuclideanSpace ℝ (Fin 3)))
(hsphere : unit_sphere = sphere 0 1)
(hemi : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
(hhemi : hemi = fun V ↦ {P : EuclideanSpace ℝ (Fin 3) | ⟪P, V⟫_ℝ ≥ 0})
: (∀ (S : Set (EuclideanSpace ℝ (Fin 3))), S ⊆ unit_sphere ∧ S.encard = 5 → ∃ V : EuclideanSpace ℝ (Fin 3), V ≠ 0 ∧ (S ∩ hemi V).encard ≥ 4) :=
by
  classical
  have _hsphere := hsphere
  intro S hS
  have hSfin : S.Finite := Set.finite_of_encard_eq_coe hS.2
  let s : Finset Putnam2002A2Space := hSfin.toFinset
  have hsS : (s : Set Putnam2002A2Space) = S := by
    ext P
    simp [s]
  have hscard : s.card = 5 := by
    have henc := hSfin.encard_eq_coe_toFinset_card
    rw [hS.2] at henc
    exact_mod_cast (WithTop.coe_eq_coe.mp henc.symm)
  have htwo : 1 < s.card := by
    rw [hscard]
    norm_num
  obtain ⟨P, hPs, Q, hQs, hPQ⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨V, hVne, hPV, hQV⟩ := putnam_2002_a2_exists_nonzero_orthogonal_two P Q
  obtain ⟨W, hWne, hWcard⟩ :=
    putnam_2002_a2_exists_oriented_four hsS hscard hPs hQs hPQ hVne hPV hQV
  refine ⟨W, hWne, ?_⟩
  simpa [hhemi, Putnam2002A2Space] using hWcard
