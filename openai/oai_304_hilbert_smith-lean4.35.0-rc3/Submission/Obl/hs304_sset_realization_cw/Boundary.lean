import Submission.Obl.hs304_sset_realization_cw.FinalTopology
import Mathlib.Tactic.Choose

noncomputable section

open CategoryTheory Limits Opposite Convexity Set
open scoped Simplicial

namespace Submission.Obl.hs304_sset_realization_cw

/-- A simplex boundary is covered by the nondegenerate roots of its finitely many faces. -/
lemma boundary_finite_topologySimplexMaps (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌) :
    ∃ I : (m : ℕ) → Finset (X.nonDegenerate m),
      MapsTo (topologySimplexMap X n x) {p | ∀ j, 0 < p.weights j}ᶜ
        (⋃ (m < n) (y ∈ I m), Set.range (topologySimplexMap X m y.1)) := by
  classical
  cases n with
  | zero =>
    letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨fun _ ↦ ∅, fun p hp ↦ ?_⟩
    apply False.elim
    apply hp
    intro j
    rw [p.weights_apply_eq_one j]
    exact zero_lt_one
  | succ n =>
    choose m f hf y hy using
      fun i : Fin (n + 2) ↦ X.exists_nonDegenerate (X.δ i x)
    let I (k : ℕ) : Finset (X.nonDegenerate k) :=
      Finset.univ.biUnion fun i : Fin (n + 2) ↦
        if h : m i = k then {h ▸ y i} else ∅
    refine ⟨I, fun p hp ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, p.weights i = 0 := by
      obtain ⟨i, hi⟩ := not_forall.mp hp
      exact ⟨i, le_antisymm (not_lt.mp hi) (p.weights_nonneg i)⟩
    have hp_range : p ∈ Set.range (StdSimplex.map i.succAbove) := by
      apply (StdSimplex.mem_range_map_iff i.succAbove p).mpr
      intro j hj
      have hji : j = i := by simpa only [Fin.range_succAbove, mem_compl_iff,
        mem_singleton_iff, not_not] using hj
      simpa only [hji] using hi
    obtain ⟨q, rfl⟩ := hp_range
    change topologySimplexMap X (n + 1) x (StdSimplex.map (SimplexCategory.δ i) q) ∈ _
    rw [← topologySimplexMap_map]
    change topologySimplexMap X n (X.δ i x) q ∈ _
    rw [hy i, topologySimplexMap_map]
    letI := hf i
    have hm : m i < n + 1 := Nat.lt_succ_of_le (SimplexCategory.len_le_of_epi (f i))
    have hIy : y i ∈ I (m i) := by
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_univ _, by simp⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨m i, hm, y i, hIy, ⟨StdSimplex.map (f i) q, rfl⟩⟩

end Submission.Obl.hs304_sset_realization_cw
