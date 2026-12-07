import Submission.Lib.FixedPriceRankInfrastructure.RowSystem

/-!
# Arc supports and exterior occurrences

The saturation construction counts distinct columns.  This file transfers its
conclusion to word-labelled arcs, whose exterior occurrences are counted with
multiplicity, as required by Section 7.
-/

namespace Submission.Lib.FixedPriceRankInfrastructure

/-- The finite set of generator indices appearing in a signed word. -/
def wordSupport {V : Type*} [DecidableEq V] (w : List (V × Bool)) : Finset V :=
  (w.map Prod.fst).toFinset

/-- Number of occurrences outside the coefficient alphabet. -/
def exteriorCount {V : Type*} [DecidableEq V] (S : Finset V) (w : List (V × Bool)) : ℕ :=
  (w.filter (fun x => x.1 ∉ S)).length

lemma mem_wordSupport {V : Type*} [DecidableEq V] (w : List (V × Bool)) (v : V) :
    v ∈ wordSupport w ↔ ∃ x ∈ w, x.1 = v := by
  simp [wordSupport]

lemma wordSupport_sdiff {V : Type*} [DecidableEq V] (S : Finset V)
    (w : List (V × Bool)) :
    wordSupport w \ S = wordSupport (w.filter (fun x => x.1 ∉ S)) := by
  ext v
  simp only [Finset.mem_sdiff, mem_wordSupport, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxS⟩
    exact ⟨x, ⟨hx, hxS⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxS⟩

lemma wordSupport_sdiff_card_le_exteriorCount {V : Type*} [DecidableEq V]
    (S : Finset V) (w : List (V × Bool)) :
    (wordSupport w \ S).card ≤ exteriorCount S w := by
  rw [wordSupport_sdiff]
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

lemma exteriorCount_eq_zero_iff {V : Type*} [DecidableEq V]
    (S : Finset V) (w : List (V × Bool)) :
    exteriorCount S w = 0 ↔ wordSupport w ⊆ S := by
  constructor
  · intro hz v hv
    obtain ⟨x, hx, rfl⟩ := (mem_wordSupport w v).mp hv
    by_contra hxS
    have hmem : x ∈ w.filter (fun x => x.1 ∉ S) := List.mem_filter.mpr ⟨hx, by simpa using hxS⟩
    have hnil : w.filter (fun x => x.1 ∉ S) = [] := List.length_eq_zero_iff.mp hz
    simp only [hnil, List.not_mem_nil] at hmem
  · intro hsub
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have hmem := hsub ((mem_wordSupport w x.1).mpr ⟨x, hx, rfl⟩)
    simp [hmem]

/-- Distinct-column saturation implies occurrence saturation for an arc. -/
lemma exteriorCount_zero_or_gt_thirty {V : Type*} [DecidableEq V]
    (S : Finset V) (w : List (V × Bool))
    (hsat : (wordSupport w \ S).card ≤ 30 → wordSupport w ⊆ S) :
    exteriorCount S w = 0 ∨ 30 < exteriorCount S w := by
  by_cases hlen : 30 < exteriorCount S w
  · exact Or.inr hlen
  · apply Or.inl
    apply (exteriorCount_eq_zero_iff S w).mpr
    exact hsat ((wordSupport_sdiff_card_le_exteriorCount S w).trans (by omega))

/-- The saturated alphabet for a family of word-labelled arcs. -/
theorem exists_word_saturated_alphabet {n a k : ℕ}
    (c : Fin n → Fin 100 → Fin n) (arcs : Fin a → List (Fin n × Bool)) (α : ℝ)
    (hα : 0 < α) (hαsmall : α < 1 / 200) (hr : 1 ≤ α * n)
    (hbad : 100 * ((badRows c).card : ℝ) ≤ α * n)
    (hexpand : ∀ T : Finset (Fin n), 1 ≤ T.card → (T.card : ℝ) ≤ α * n →
      96 * T.card < Set.ncard {v : Fin n | ∃ t ∈ T, ∃ i, c t i = v})
    (ha : a ≤ 3 * k) (hk : (k : ℝ) ≤ α * n / 100) :
    ∃ S : Finset (Fin n),
      neighbors c (badRows c) ⊆ S ∧ S.card < n ∧
      (S.card : ℝ) < 92 * (α * n) ∧
      (∀ j, exteriorCount S (arcs j) = 0 ∨ 30 < exteriorCount S (arcs j)) ∧
      (∀ t, 10 ≤ (rowColumns c t ∩ S).card → rowColumns c t ⊆ S) ∧
      (∀ t, ¬ rowColumns c t ⊆ S →
        Function.Injective (c t) ∧ 91 ≤ (rowColumns c t \ S).card ∧
          ∀ y : Fin n, y ≠ t → (rowColumns c t ∩ rowColumns c y).card ≤ 1) := by
  obtain ⟨S, hseed, hn, hcard, harcs, hrows, hgood⟩ :=
    exists_rank_saturated_alphabet c (fun j => wordSupport (arcs j)) α
      hα hαsmall hr hbad hexpand ha hk
  exact ⟨S, hseed, hn, hcard,
    fun j => exteriorCount_zero_or_gt_thirty S (arcs j) (harcs j), hrows, hgood⟩

end Submission.Lib.FixedPriceRankInfrastructure
