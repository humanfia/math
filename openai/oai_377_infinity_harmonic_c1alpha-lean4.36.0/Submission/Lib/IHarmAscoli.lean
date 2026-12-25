import Mathlib

/-!
# Ascoli subsequence extraction in the topology of compact convergence

Adapted from: here:o010
-/

namespace Submission.Lib.IHarmAscoli

open Set Filter Topology

/-- Ascoli extraction on a locally compact, sigma-compact domain. -/
theorem exists_locally_uniform_subsequence {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X]
    (v : ℕ → X → ℝ) (hcont : ∀ n, Continuous (v n)) (heq : Equicontinuous v)
    (hbound : ∀ x, ∃ M : ℝ, ∀ n, |v n x| ≤ M) :
    ∃ f : X → ℝ, Continuous f ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoLocallyUniformly (fun n => v (s n)) f atTop := by
  classical
  letI : T2Space (UniformOnFun X ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      ext x
      simp only [mem_univ, iff_true]
      exact mem_sUnion.mpr ⟨{x}, isCompact_singleton, mem_singleton x⟩)
  let F : ℕ → C(X, ℝ) := fun n => ⟨v n, hcont n⟩
  have hFeq : Equicontinuous (fun f : range F => (f.val : X → ℝ)) := by
    intro x
    simpa only [EquicontinuousAt, forall_subtype_range_iff, F, ContinuousMap.coe_mk] using heq x
  have hcompact : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set X | IsCompact K}) (F := fun f : C(X, ℝ) => (f : X → ℝ))
      (fun K hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      exact hFeq.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨M, hM⟩ := hbound x
      refine ⟨Icc (-M) M, isCompact_Icc, ?_⟩
      rintro f ⟨n, rfl⟩
      exact abs_le.mp (hM n)
  obtain ⟨f, hf, s, hs, hlim⟩ := hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨f, f.continuous, s, hs,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩

end Submission.Lib.IHarmAscoli
