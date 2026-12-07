import Submission.P2M.Context_3bd5fa007b384986bc84b242f9d6aee6
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories
import Mathlib.Topology.IsLocalHomeomorph
                                                                       
                                         

open Geometry.Equichordal Set Topology

private def historyArrow {B : Type*} {b : ℂ} {φ : B → CP2} {n : ℕ}
    (x : AnchoredProjectiveHistory b φ n) (i : Fin n) : CartesianProjectiveArrow b :=
  ⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ), x.val.2.property i⟩

theorem _root_.P2M_Sol_c30e8645b09a4a98aaa95c21b0d71905.solution {B : Type*} [TopologicalSpace B]
    (b : ℂ) (φ : B → CP2) (hφ : Function.Injective φ)
    (s : Set (CartesianProjectiveArrow b))
    (hs : IsLocalHomeomorphOn (fun a : CartesianProjectiveArrow b => a.val.1) s)
    (n : ℕ) (x : AnchoredProjectiveHistory b φ n)
    (hx : ∀ i : Fin n,
      (⟨(anchoredHistoryPhase x i.castSucc, anchoredHistoryPhase x i.succ),
        x.val.2.property i⟩ : CartesianProjectiveArrow b) ∈ s) :
    ∃ U : Set (AnchoredProjectiveHistory b φ n), IsOpen U ∧ x ∈ U ∧
      InjOn (fun y : AnchoredProjectiveHistory b φ n => anchoredHistoryPhase y 0) U := by
  classical
  choose e hxe he using fun i : Fin n => hs (historyArrow x i) (hx i)
  have hc (i : Fin n) : Continuous (fun y : AnchoredProjectiveHistory b φ n =>
      historyArrow y i) := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_apply i.castSucc).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    · exact (continuous_apply i.succ).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  let U : Set (AnchoredProjectiveHistory b φ n) :=
    ⋂ i : Fin n, (fun y => historyArrow y i) ⁻¹' (e i).source
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => (e i).open_source.preimage (hc i)
  refine ⟨U, hU, mem_iInter.mpr hxe, ?_⟩
  intro y hy z hz hyz
  have heq : ∀ k : ℕ, ∀ hk : k ≤ n,
      anchoredHistoryPhase y ⟨k, Nat.lt_succ_of_le hk⟩ =
        anchoredHistoryPhase z ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact hyz
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have ha : historyArrow y i = historyArrow z i := by
        apply (e i).injOn (mem_iInter.mp hy i) (mem_iInter.mp hz i)
        rw [← he i]
        exact ih (Nat.le_of_succ_le hk)
      exact congrArg (fun a : CartesianProjectiveArrow b => a.val.2) ha
  apply Subtype.ext
  apply Prod.ext
  · apply hφ
    exact y.property.symm.trans ((heq n le_rfl).trans z.property)
  · apply Subtype.ext
    funext i
    exact heq i.val (Nat.le_of_lt_succ i.isLt)

