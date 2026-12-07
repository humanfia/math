import Submission.P2M.Context_e236f88513a643ad860f52e369e0f1d9
import Submission.Theorems.Thm_Geometry_Equichordal_finite_continuous_graphs_open_lift
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_open_precompact_append
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
import Mathlib.Tactic.FinCases
                                                                           
                                                                                           
                                                                            
                              

open Geometry.Equichordal Topology Set

theorem _root_.P2M_Sol_cb7abfc472f344809d9f82add9098c27.solution {B ι : Type*} [TopologicalSpace B] [T2Space B]
    [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ)
    (s : B → B) (hs : IsOpenEmbedding s)
    (h : ∀ z, CartesianProjectiveRelation b (φ z) (φ (s z)))
    (f : ι → B → CP2) (hf : ∀ i, Continuous (f i))
    (hinj : ∀ z, Function.Injective (fun i => f i z))
    (hfull : ∀ z p, CartesianProjectiveRelation b p (φ (s z)) ↔
      ∃ i, f i z = p) :
    (∀ n, IsOpenEmbedding (anchoredHistoryAppend s h n)) ∧
    (IsCompact (closure (range s)) →
      ∀ n, IsCompact (closure (range (anchoredHistoryAppend s h n)))) := by
  letI : T2Space CP2 := (complexProjective_compact_hausdorff 2).2.1
  let S := {p : B × CP2 | ∃ i, f i p.1 = p.2}
  let F : S → AnchoredProjectiveHistory b φ 1 := fun x =>
    ⟨(s x.val.1, ⟨![x.val.2, φ (s x.val.1)], by
      intro i
      fin_cases i
      exact (hfull x.val.1 x.val.2).mpr x.property⟩), by simp⟩
  have hcF : Continuous F := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (hs.continuous.comp (continuous_fst.comp continuous_subtype_val))
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd.comp continuous_subtype_val
    · exact hφ.comp (hs.continuous.comp (continuous_fst.comp continuous_subtype_val))
  let extract : AnchoredProjectiveHistory b φ 1 → B × CP2 := fun x =>
    (anchoredHistoryParameter x, anchoredHistoryPhase x 0)
  have hce : Continuous extract :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply 0).comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
  have hemb : IsEmbedding F := by
    apply IsEmbedding.of_comp hcF hce
    exact (hs.isEmbedding.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  have hrange : range F =
      (@anchoredHistoryParameter B b φ 1) ⁻¹' range s := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.1, rfl⟩
    · rintro ⟨z, hz⟩
      have hrel : CartesianProjectiveRelation b (anchoredHistoryPhase x 0) (φ (s z)) := by
        rw [hz]
        change CartesianProjectiveRelation b (x.val.2.val 0) (φ x.val.1)
        rw [← x.property]
        exact x.val.2.property (0 : Fin 1)
      let y : S := ⟨(z, anchoredHistoryPhase x 0), (hfull z _).mp hrel⟩
      refine ⟨y, Subtype.ext (Prod.ext hz (Subtype.ext ?_))⟩
      funext i
      fin_cases i
      · rfl
      · change φ (s z) = x.val.2.val (Fin.last 1)
        rw [hz, x.property]
        rfl
  have hopenF : IsOpenEmbedding F := by
    refine ⟨hemb, ?_⟩
    rw [hrange]
    exact hs.isOpen_range.preimage (continuous_fst.comp continuous_subtype_val)
  let g : B → S := fun z => ⟨(z, φ z), (hfull z _).mp (h z)⟩
  have hopeng : IsOpenEmbedding g :=
    finite_continuous_graphs_open_lift f hf hinj id IsOpenEmbedding.id φ hφ
      (fun z => (hfull z _).mp (h z))
  have hzero : range (anchoredHistoryAppend s h 0) = range (F ∘ g) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨anchoredHistoryParameter y, ?_⟩
      apply Subtype.ext
      refine Prod.ext rfl ?_
      apply Subtype.ext
      funext i
      fin_cases i
      · exact y.property.symm
      · rfl
    · rintro ⟨z, rfl⟩
      refine ⟨anchoredHistoryZero φ z, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      funext i
      fin_cases i <;> rfl
  apply anchored_projective_history_open_precompact_append b φ hφ s hs h
  rw [hzero]
  exact (hopenF.comp hopeng).isOpen_range

