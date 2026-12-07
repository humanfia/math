import Submission.P2M.Context_c602680e7bdf4c588dc537863cbf7485
import Submission.Theorems.Thm_Geometry_Equichordal_isLocalHomeomorphOn_pullback
import Submission.Theorems.Thm_Geometry_Equichordal_anchored_projective_history_zero_homeomorph
                                                                     
                                                                                    

open Geometry.Equichordal Set Topology

private def historyArrow {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    (x : AnchoredProjectiveHistory b φ n) (i : Fin n) : CartesianProjectiveArrow b :=
  ⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ), x.val.2.property i⟩

private abbrev historyPullback {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (n : ℕ) :=
  {p : AnchoredProjectiveHistory b φ n × CartesianProjectiveArrow b //
    anchoredHistoryPhase p.1 0 = p.2.val.2}

private noncomputable def historyPullbackHomeomorph {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (n : ℕ) :
    AnchoredProjectiveHistory b φ (n + 1) ≃ₜ historyPullback b φ n := by
  let e : AnchoredProjectiveHistory b φ (n + 1) ≃ historyPullback b φ n :=
    { toFun := fun x => ⟨(anchoredHistoryDrop n x, historyArrow x 0), rfl⟩
      invFun := fun y => anchoredHistoryPrepend y.val.1 y.val.2.val.1 (by
        rw [y.property]
        exact y.val.2.property)
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          funext i
          induction i using Fin.cases with
          | zero => rfl
          | succ i => rfl
      right_inv := fun y => by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            rfl
        · apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact y.property }
  have he : Continuous e := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact continuous_fst.comp continuous_subtype_val
      · apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        exact (continuous_apply i.succ).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    · apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact (continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      · exact (continuous_apply (0 : Fin (n + 1)).succ).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hei : Continuous e.symm := by
    have hc : Continuous (fun y : historyPullback b φ n => y.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have ha : Continuous (fun y : historyPullback b φ n => y.val.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_fst.comp continuous_subtype_val).comp hc
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      induction i using Fin.cases with
      | zero => exact continuous_fst.comp ha
      | succ i =>
          have hh : Continuous (fun x : AnchoredProjectiveHistory b φ n =>
              anchoredHistoryPhase x i) :=
            (continuous_apply i).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
          exact hh.comp hc
  exact ⟨e, he, hei⟩

theorem _root_.P2M_Sol_ba523d64f59b4389895fdfa4ba2d03e7.solution {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ)
    (s : Set (CartesianProjectiveArrow b))
    (hs : IsLocalHomeomorphOn (fun a : CartesianProjectiveArrow b => a.val.2) s)
    (n : ℕ) :
    IsLocalHomeomorphOn (anchoredHistoryParameter (b := b) (φ := φ) (n := n))
      {x | ∀ i : Fin n,
        (⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ),
          x.val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s} := by
  induction n with
  | zero =>
      obtain ⟨e, -, he⟩ := anchored_projective_history_zero_homeomorph b φ hφ
      have hh : anchoredHistoryParameter (b := b) (φ := φ) (n := 0) = e.symm :=
        funext fun x => (he x).symm
      rw [hh]
      exact e.symm.isLocalHomeomorph.isLocalHomeomorphOn
  | succ n ih =>
      let E := historyPullbackHomeomorph b φ n
      have hc : Continuous (fun x : AnchoredProjectiveHistory b φ n =>
          anchoredHistoryPhase x 0) :=
        (continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      have hp := Geometry.Equichordal.isLocalHomeomorphOn_pullback
        (fun a : CartesianProjectiveArrow b => a.val.2)
        (fun x : AnchoredProjectiveHistory b φ n => anchoredHistoryPhase x 0) hc s hs
      have hd : IsLocalHomeomorphOn (anchoredHistoryDrop (b := b) (φ := φ) n)
          {x | ∀ i : Fin (n + 1), historyArrow x i ∈ s} := by
        apply hp.comp E.isLocalHomeomorph.isLocalHomeomorphOn
        intro x hx
        exact hx 0
      exact ih.comp hd (fun x hx i => hx i.succ)

