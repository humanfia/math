import Submission.P2M.Context_10fbeed6d3da475f98a1b04ddedac1e5
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_append_laws
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_proper_projections
                                                                                
                                                                                       

open Geometry.Equichordal Topology Set

theorem _root_.P2M_Sol_9e62430b603145d085dcfe7de6a6704e.solution {B : Type*} [TopologicalSpace B] [T2Space B]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ)
    (s : B → B) (hs : IsOpenEmbedding s)
    (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z)))
    (hzero : IsOpen (range (anchoredHistoryAppend s h 0))) :
    (∀ n, IsOpenEmbedding (anchoredHistoryAppend s h n)) ∧
    (IsCompact (closure (range s)) →
      ∀ n, IsCompact (closure (range (anchoredHistoryAppend s h n)))) := by
  have hcparam (n : ℕ) : Continuous (@anchoredHistoryParameter B b φ n) :=
    continuous_fst.comp continuous_subtype_val
  have hcphase (n : ℕ) (i : Fin (n + 1)) :
      Continuous (fun x : AnchoredProjectiveHistory b φ n => anchoredHistoryPhase x i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))
  have hcapp (n : ℕ) : Continuous (anchoredHistoryAppend s h n) := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (hs.continuous.comp (hcparam n))
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Function.comp_def, anchoredHistoryParameter]
        using hφ.comp (hs.continuous.comp (hcparam n))
    | cast i => simpa only [Fin.snoc_castSucc, anchoredHistoryPhase] using hcphase n i
  have hcedge (n : ℕ) : Continuous (@anchoredHistoryLastEdge B b φ n) := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (hcparam (n + 1))
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact hcphase (n + 1) (Fin.last n).castSucc
    · exact hcphase (n + 1) (Fin.last (n + 1))
  have hlaws := anchored_projective_history_append_laws b φ s h
  have hopen (n : ℕ) : IsOpenEmbedding (anchoredHistoryAppend s h n) := by
    let g : AnchoredProjectiveHistory b φ (n + 1) → B × (Fin (n + 1) → CP2) :=
      fun x => (anchoredHistoryParameter x, fun i => anchoredHistoryPhase x i.castSucc)
    have hcg : Continuous g := (hcparam (n + 1)).prodMk
      (continuous_pi (fun i => hcphase (n + 1) i.castSucc))
    have hbase : IsEmbedding (fun x : AnchoredProjectiveHistory b φ n =>
        (anchoredHistoryParameter x, anchoredHistoryPhase x)) :=
      (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
    have hemb : IsEmbedding (g ∘ anchoredHistoryAppend s h n) := by
      have hh := (hs.isEmbedding.prodMap IsEmbedding.id).comp hbase
      have heq : g ∘ anchoredHistoryAppend s h n =
          fun x => (s (anchoredHistoryParameter x), anchoredHistoryPhase x) := by
        funext x
        exact Prod.ext (hlaws.1 n x).1 (funext (hlaws.1 n x).2)
      rwa [heq]
    refine ⟨IsEmbedding.of_comp (hcapp n) hcg hemb, ?_⟩
    rw [hlaws.2.2.2.2 n]
    exact hzero.preimage (hcedge n)
  refine ⟨hopen, ?_⟩
  intro hcompact n
  have hp := (anchored_projective_history_proper_projections b φ hφ (n + 1)).1
  have hbound : range (anchoredHistoryAppend s h n) ⊆
      anchoredHistoryParameter ⁻¹' closure (range s) := by
    rintro _ ⟨x, rfl⟩
    exact subset_closure ⟨anchoredHistoryParameter x, (hlaws.1 n x).1.symm⟩
  exact (hp.isCompact_preimage hcompact).of_isClosed_subset isClosed_closure
    (closure_minimal hbound (isClosed_closure.preimage hp.continuous))

