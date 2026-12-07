import Submission.P2M.Context_ff2f115d5fa646a4871768e06ba657f9
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Compactness.Compact
                                                                    
                                           

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_565c76f384cb4d31b8ad5c14c2cbf6f0.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (K : Set (DirectLimit X f)) (hK : IsCompact K) :
    ∃ i, ∃ L : Set (X i), IsCompact L ∧
      (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' L = K := by
  let q : ∀ i, X i → DirectLimit X f := fun i x => ⟦⟨i, x⟩⟧
  have hq := directLimit_open_embeddings X f hf
  have hmono {i j : ι} (h : i ≤ j) : range (q i) ⊆ range (q j) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f i j h x, DirectLimit.mk_apply i j x h⟩
  have hcover : K ⊆ ⋃ i, range (q i) := by
    intro z _
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f z
    exact mem_iUnion.mpr ⟨i, mem_range_self _⟩
  obtain ⟨i, hi⟩ := hK.elim_directed_cover (fun i => range (q i))
    (fun i => (hq i).isOpen_range) hcover (fun i j => by
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      exact ⟨k, hmono hik, hmono hjk⟩)
  have heq : q i '' (q i ⁻¹' K) = K := image_preimage_eq_of_subset hi
  refine ⟨i, q i ⁻¹' K, ?_, heq⟩
  exact (hq i).isEmbedding.isCompact_iff.mpr (heq.symm ▸ hK)

