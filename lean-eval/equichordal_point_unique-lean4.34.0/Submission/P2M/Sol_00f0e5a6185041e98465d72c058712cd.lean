import Submission.P2M.Context_5d96733096294b4f85b966eea59f28d9
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHistoryModel_exists_regular_cover
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHistoryModel_predecessor
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryHistoryModel_ordinary_parameter_locus
import Mathlib.Topology.Compactness.Lindelof
                                                                                  
                                                                         
                                                                                      
                                            

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff

private theorem zero_history_ext {cfg : GeneralizedConfig} {D : BoundaryFanData cfg}
    (H K : BoundaryAnchoredHistory D 0)
    (hp : anchoredHistoryParameter H = anchoredHistoryParameter K) : H = K := by
  apply Subtype.ext
  apply Prod.ext hp
  apply Subtype.ext
  funext i
  have hi : i = Fin.last 0 := Fin.ext (by omega)
  subst i
  exact H.property.trans ((congrArg (boundaryHistoryAnchor D) hp).trans K.property.symm)

private theorem dropped_history_ext {cfg : GeneralizedConfig} {D : BoundaryFanData cfg}
    {n : ℕ} (H K : BoundaryAnchoredHistory D (n+1))
    (hp : anchoredHistoryDrop n H = anchoredHistoryDrop n K)
    (h0 : anchoredHistoryPhase H 0 = anchoredHistoryPhase K 0) : H = K := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun L : BoundaryAnchoredHistory D n => anchoredHistoryParameter L) hp
  · apply Subtype.ext
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrArg (fun L => anchoredHistoryPhase L j) hp

theorem _root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (A : BoundaryHistoryModel cfg D n) (E : Set (ball (0 : ℂ) D.r)),
      E.Countable ∧ (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ∉ E ∧
      ∀ H : BoundaryAnchoredHistory D n, anchoredHistoryParameter H ∉ E →
        (∃ x : A.Carrier, A.history x = H) ∧ H.IsOrdinary := by
  have hex (n : ℕ) (A : BoundaryHistoryModel cfg D n) :
      ∃ E : Set (ball (0 : ℂ) D.r),
        E.Countable ∧ (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ∉ E ∧
        ∀ x : A.Carrier, A.parameter x ∉ E → (A.history x).IsOrdinary := by
    obtain ⟨_, _, _, _, hEc, hEd, _, _, hzero, _, hreg, _⟩ :=
      boundaryHistoryModel_ordinary_parameter_locus cfg D n A
    exact ⟨_, hEc.isLindelof.countable_of_isDiscrete hEd, hzero,
      fun x hx => (hreg _).mp hx x rfl⟩
  induction n with
  | zero =>
      obtain ⟨A, _⟩ := boundaryHistoryModel_exists_regular_cover cfg D 0
      obtain ⟨E, hE, hE0, hreg⟩ := hex 0 A
      refine ⟨A, E, hE, hE0, ?_⟩
      intro H hH
      obtain ⟨x, hx⟩ := A.parameter_surjective (anchoredHistoryParameter H)
      have heq : A.history x = H := zero_history_ext _ _ ((A.history_parameter x).trans hx)
      exact ⟨⟨x, heq⟩, heq ▸ hreg x (hx ▸ hH)⟩
  | succ n ih =>
      obtain ⟨A, E, hE, hE0, hcover⟩ := ih
      obtain ⟨B, f, _, _, _, _, _, hparam, hdrop, _, hfull⟩ :=
        boundaryHistoryModel_predecessor cfg D n A
      obtain ⟨F, hF, hF0, hreg⟩ := hex (n+1) B
      refine ⟨B, E ∪ F, hE.union hF, fun h => h.elim hE0 hF0, ?_⟩
      intro H hH
      have hHE : anchoredHistoryParameter H ∉ E := fun h => hH (Or.inl h)
      have hHF : anchoredHistoryParameter H ∉ F := fun h => hH (Or.inr h)
      obtain ⟨⟨x, hx⟩, hordinary⟩ := hcover (anchoredHistoryDrop n H) hHE
      obtain ⟨v, hv, _, hvneg⟩ := hordinary 0
      have ht : ∃ v : ℂ × ℂ,
          anchoredHistoryPhase (A.history x) 0 = affineToCP2 v ∧
          affineDiscriminant (-(cfg.b : ℂ)) v ≠ 0 := by
        refine ⟨v, hx ▸ hv, ?_⟩
        simpa only [affineDiscriminant, sub_neg_eq_add] using hvneg
      have harr : CartesianProjectiveRelation (cfg.b : ℂ)
          (anchoredHistoryPhase H 0) (anchoredHistoryPhase (A.history x) 0) := by
        rw [hx]
        exact H.val.2.property 0
      obtain ⟨y, hy, hy0⟩ := hfull x (anchoredHistoryPhase H 0) ht harr
      have heq : B.history y = H := dropped_history_ext _ _
        ((hdrop y).trans ((congrArg A.history hy).trans hx)) hy0
      have hpy : B.parameter y = anchoredHistoryParameter H :=
        (B.history_parameter y).symm.trans (congrArg anchoredHistoryParameter heq)
      exact ⟨⟨y, heq⟩, heq ▸ hreg y (hpy ▸ hHF)⟩

