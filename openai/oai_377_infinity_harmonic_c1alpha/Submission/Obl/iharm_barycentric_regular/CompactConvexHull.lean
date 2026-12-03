import Mathlib

/-!
Written on o011 branch x0029 for this child of Proposition 5.4.
 Compactness of finite-dimensional convex hulls, from Carathéodory's theorem. -/

open scoped BigOperators
open Set

namespace Submission.Obl.iharm_barycentric_regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def hullPiece (K : Set E) (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ : Fin n => K))

private lemma isCompact_hullPiece {K : Set E} (hK : IsCompact K) (n : ℕ) :
    IsCompact (hullPiece K n) := by
  have hprod : IsCompact (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ : Fin n => K)) :=
    (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hK)
  exact hprod.image (by fun_prop)

private lemma hullPiece_subset (K : Set E) (n : ℕ) :
    hullPiece K n ⊆ convexHull ℝ K := by
  rintro x ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
  exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
    (fun i => hz i (Set.mem_univ i)) rfl

lemma compact_convexHull [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  have heq : convexHull ℝ K =
      ⋃ n : Fin (Module.finrank ℝ E + 2), hullPiece K n.val := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hι, z, w, hz, hi, hpos, hsum, hmean⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      letI := hι
      have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let n : Fin (Module.finrank ℝ E + 2) := ⟨Fintype.card ι, by omega⟩
      let e := Fintype.equivFin ι
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      refine ⟨((fun i => w (e.symm i)), (fun i => z (e.symm i))), ⟨?_, ?_⟩, ?_⟩
      · refine ⟨(fun i => (hpos (e.symm i)).le), ?_⟩
        simpa only [Equiv.sum_comp] using hsum
      · intro i _
        exact hz ⟨e.symm i, rfl⟩
      · exact (e.symm.sum_comp (fun i => w i • z i)).trans hmean
    · exact Set.iUnion_subset fun n => hullPiece_subset K n.val
  rw [heq]
  exact isCompact_iUnion fun n => isCompact_hullPiece hK n.val

end Submission.Obl.iharm_barycentric_regular
