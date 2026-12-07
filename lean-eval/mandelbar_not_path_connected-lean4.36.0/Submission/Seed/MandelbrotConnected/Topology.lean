import Submission.Port.RealIrreducible
import Submission.Seed.MandelbrotConnected.Helpers

open Set

namespace Submission.Seed.MandelbrotConnected.Topology

/-- A decreasing sequence of nonempty compact connected closed sets has a
connected intersection. -/
theorem isConnected_iInter_of_sequence {X : Type*} [TopologicalSpace X]
    [NormalSpace X] (K : ℕ → Set X)
    (hdecr : ∀ n : ℕ, K (n + 1) ⊆ K n)
    (hconn : ∀ n : ℕ, IsConnected (K n))
    (hcompact : IsCompact (K 0))
    (hclosed : ∀ n : ℕ, IsClosed (K n)) :
    IsConnected (⋂ n : ℕ, K n) := by
  let I := ⋂ n : ℕ, K n
  have hI_nonempty : I.Nonempty := by
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hdecr (fun n ↦ (hconn n).nonempty) hcompact hclosed
  have hI_closed : IsClosed I := isClosed_iInter hclosed
  refine ⟨hI_nonempty, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hI_closed]
  intro a b ha hb hIcover hab
  by_cases hIa : I ⊆ a
  · exact Or.inl hIa
  · apply Or.inr
    by_contra hIb
    have hA_nonempty : (I ∩ a).Nonempty := by
      rcases Set.not_subset.mp hIb with ⟨x, hxI, hxb⟩
      exact ⟨x, hxI, (hIcover hxI).resolve_right hxb⟩
    have hB_nonempty : (I ∩ b).Nonempty := by
      rcases Set.not_subset.mp hIa with ⟨x, hxI, hxa⟩
      exact ⟨x, hxI, (hIcover hxI).resolve_left hxa⟩
    have hAB : Disjoint (I ∩ a) (I ∩ b) :=
      hab.mono inter_subset_right inter_subset_right
    rcases normal_separation (hI_closed.inter ha) (hI_closed.inter hb) hAB with
      ⟨u, v, hu, hv, hAu, hBv, huv⟩
    have hIuv : I ⊆ u ∪ v := by
      intro x hx
      rcases hIcover hx with hxa | hxb
      · exact Or.inl (hAu ⟨hx, hxa⟩)
      · exact Or.inr (hBv ⟨hx, hxb⟩)
    have h_eventually_subset :
        ∀ O : Set X, IsOpen O → I ⊆ O → ∃ n : ℕ, K n ⊆ O := by
      intro O hO hIO
      by_contra hnone
      push Not at hnone
      have hdiff_nonempty : ∀ n : ℕ, (K n \ O).Nonempty :=
        fun n ↦ Set.nonempty_of_not_subset (hnone n)
      have hdiff_decr : ∀ n : ℕ, K (n + 1) \ O ⊆ K n \ O :=
        fun n ↦ Set.sdiff_subset_sdiff (hdecr n) Subset.rfl
      have hdiff_inter :
          (⋂ n : ℕ, K n \ O).Nonempty := by
        exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun n ↦ K n \ O) hdiff_decr hdiff_nonempty
          (hcompact.diff hO) (fun n ↦ (hclosed n).sdiff hO)
      rcases hdiff_inter with ⟨x, hx⟩
      have hxI : x ∈ I :=
        mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1
      exact (mem_iInter.mp hx 0).2 (hIO hxI)
    obtain ⟨N, hKN⟩ := h_eventually_subset (u ∪ v) (hu.union hv) hIuv
    rcases hA_nonempty with ⟨x, hxI, hxa⟩
    rcases hB_nonempty with ⟨y, hyI, hyb⟩
    have hoverlap : (K N ∩ (u ∩ v)).Nonempty :=
      (hconn N).isPreconnected u v hu hv hKN
        ⟨x, mem_iInter.mp hxI N, hAu ⟨hxI, hxa⟩⟩
        ⟨y, mem_iInter.mp hyI N, hBv ⟨hyI, hyb⟩⟩
    rcases hoverlap with ⟨z, -, hzu, hzv⟩
    exact Set.disjoint_left.mp huv hzu hzv

end Submission.Seed.MandelbrotConnected.Topology
