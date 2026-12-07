import Submission.P2M.Context_0a5fef01615742ad83a380803a049e38
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_hausdorff_secondCountable
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_compact_subset_lifts
import Mathlib.Topology.Compactness.SigmaCompact
                                                                    
                                                                              
                                                                         
                                                

open Geometry.Equichordal Set Topology Filter

theorem _root_.P2M_Sol_5c27b48c01ba449aab34c432b55e4f84.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] [∀ n, SecondCountableTopology (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (hc : ∀ n, IsCompact (closure (range (f n (n + 1) (Nat.le_succ n))))) :
    LocallyCompactSpace (DirectLimit X f) ∧
      (∀ n, IsCompact (closure (range (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f))))) ∧
      (∃ K : CompactExhaustion (DirectLimit X f), ∀ n, ∃ i, ∃ L : Set (X i),
        IsCompact L ∧ (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f)) '' L = K n) := by
  let q : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  have hq := directLimit_open_embeddings X f hf
  obtain ⟨hT2, hcount⟩ := directLimit_hausdorff_secondCountable X f hf
  letI := hT2
  letI := hcount
  have hbound (n : ℕ) : range (q n) ⊆
      q (n + 1) '' closure (range (f n (n + 1) (Nat.le_succ n))) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f n (n + 1) (Nat.le_succ n) x, subset_closure (mem_range_self x),
      DirectLimit.mk_apply n (n + 1) x (Nat.le_succ n)⟩
  have hpre (n : ℕ) : IsCompact (closure (range (q n))) :=
    ((hc n).image (hq (n + 1)).continuous).of_isClosed_subset isClosed_closure
      (closure_minimal (hbound n) ((hc n).image (hq (n + 1)).continuous).isClosed)
  letI : WeaklyLocallyCompactSpace (DirectLimit X f) := {
    exists_compact_mem_nhds := fun x => by
      obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk f x
      exact ⟨closure (range (q n)), hpre n,
        mem_of_superset ((hq n).isOpen_range.mem_nhds (mem_range_self y)) subset_closure⟩ }
  have hlocal : LocallyCompactSpace (DirectLimit X f) := inferInstance
  let K := CompactExhaustion.choice (DirectLimit X f)
  exact ⟨hlocal, hpre, K, fun n =>
    directLimit_compact_subset_lifts X f hf (K n) (K.isCompact n)⟩

