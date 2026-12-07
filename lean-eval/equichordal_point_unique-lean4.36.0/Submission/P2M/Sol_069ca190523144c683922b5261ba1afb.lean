import Submission.P2M.Context_1290cdae669e4c4e89c8943ce03882d4
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_history_compact
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_history_projections_proper_surjective
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
                                                                       
                                                                             
                                                                                                   
                                                                            

open Geometry.Equichordal Topology Set

theorem _root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution {B : Type*} [TopologicalSpace B] [T2Space B]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ) (n : ℕ) :
    IsProperMap (@anchoredHistoryParameter B b φ n) ∧
    Function.Surjective (@anchoredHistoryParameter B b φ n) ∧
    IsProperMap (@anchoredHistoryDrop B b φ n) ∧
    Function.Surjective (@anchoredHistoryDrop B b φ n) := by
  let : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  have hproper (k : ℕ) : IsProperMap (@anchoredHistoryParameter B b φ k) := by
    let : CompactSpace (CartesianProjectiveHistory b k) :=
      (cartesian_projective_history_compact b k).1
    have hclosed : IsClosed {p : B × CartesianProjectiveHistory b k |
        p.2.val (Fin.last k) = φ p.1} :=
      isClosed_eq (((cartesian_projective_history_compact b k).2.2.2.1
        (Fin.last k)).continuous.comp continuous_snd) (hφ.comp continuous_fst)
    exact isProperMap_fst_of_compactSpace.restrict hclosed
  have hdrop : Continuous (@anchoredHistoryDrop B b φ n) := by
    unfold anchoredHistoryDrop
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply i.succ).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hp : Continuous (@anchoredHistoryParameter B b φ n) := (hproper n).continuous
  let : T2Space (CartesianProjectiveHistory b n) :=
    (cartesian_projective_history_compact b n).2.1
  let : T2Space (AnchoredProjectiveHistory b φ n) :=
    inferInstanceAs (T2Space {p : B × CartesianProjectiveHistory b n |
      p.2.val (Fin.last n) = φ p.1})
  refine ⟨hproper n, ?_, isProperMap_of_comp_of_t2 hdrop hp (hproper (n + 1)), ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := (cartesian_projective_history_projections_proper_surjective
      b n (Fin.last n)).2 (φ z)
    exact ⟨⟨(z, x), hx⟩, rfl⟩
  · intro x
    obtain ⟨e, he⟩ := (cartesian_projective_history_projections_proper_surjective
      b 1 1).2 (anchoredHistoryPhase x 0)
    have hr : CartesianProjectiveRelation b (e.val 0) (anchoredHistoryPhase x 0) := by
      rw [← he]
      exact e.property 0
    refine ⟨anchoredHistoryPrepend x (e.val 0) hr, ?_⟩
    apply Subtype.ext
    apply Prod.ext rfl
    apply Subtype.ext
    funext i
    rfl

