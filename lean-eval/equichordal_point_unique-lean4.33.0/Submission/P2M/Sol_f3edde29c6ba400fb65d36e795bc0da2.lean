import Submission.P2M.Context_198dea43441e45319f6db63240ebf910
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_projective_complete_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
                                                            
                                                                                 
                                                               

open Geometry.Equichordal Set

private theorem history_head (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ)
    (n : ℕ) (w : Fin n → Bool) (z : ℂ) :
    fanHistory b μ φ w z 0 = semiProjectivePoint b
      (fanWordCurve b μ φ (List.ofFn w) z).1 (fanWordCurve b μ φ (List.ofFn w) z).2 := by
  simpa only [Fin.val_zero, List.drop_zero, pow_zero, one_mul]
    using (fanHistory_coordinates b μ φ n w z).2 0

theorem _root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hdom : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ < r →
      fanWordCurve b μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain b)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < r) (p : CartesianProjectiveHistory b n)
    (hp : p.val (Fin.last n) = affineToCP2 (semiProjectivePoint b
      (φ ((μ : ℂ) ^ n * z)).1 (φ ((μ : ℂ) ^ n * z)).2)) :
    ∃! w : Fin n → Bool, ∀ i : Fin (n + 1),
      p.val i = affineToCP2 (fanHistory b μ φ w z i) := by
  induction n generalizing z with
  | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i
        rw [show i = Fin.last 0 by apply Fin.ext; omega]
        simpa only [fanHistory, pow_zero, one_mul] using hp
      · intro v _
        funext i
        exact Fin.elim0 i
  | succ n ih =>
      have hzμ : ‖(μ : ℂ) * z‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ]
        exact (mul_le_of_le_one_left (norm_nonneg z) hμ1).trans_lt hz
      let t : CartesianProjectiveHistory b n :=
        ⟨fun i => p.val i.succ, fun i => p.property i.succ⟩
      have ht : t.val (Fin.last n) = affineToCP2 (semiProjectivePoint b
          (φ ((μ : ℂ) ^ n * ((μ : ℂ) * z))).1
          (φ ((μ : ℂ) ^ n * ((μ : ℂ) * z))).2) := by
        simpa only [t, Fin.succ_last, pow_succ, mul_assoc] using hp
      obtain ⟨w, hw, hwu⟩ := ih ((μ : ℂ) * z) hzμ t ht
      let q := fanWordCurve b μ φ (List.ofFn w) ((μ : ℂ) * z)
      have hq : q ∈ fanPredecessorDomain b := hdom (List.ofFn w) z hz
      have ht0 : p.val (0 : Fin (n + 1)).succ =
          affineToCP2 (semiProjectivePoint b q.1 q.2) :=
        (hw 0).trans (congrArg affineToCP2 (history_head b μ φ n w ((μ : ℂ) * z)))
      have hr : CartesianProjectiveRelation b (p.val 0)
          (affineToCP2 (semiProjectivePoint b q.1 q.2)) := by
        rw [← ht0]
        exact p.property 0
      obtain ⟨s, hs, hsu⟩ := (fanPredecessor_projective_complete_fiber b q hq).2.2 (p.val 0) |>.mp hr
      refine ⟨Fin.cons s w, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero =>
            simpa only [fanHistory, List.ofFn_cons, Fin.tail_cons, Fin.cons_zero,
              fanWordCurve] using hs
        | succ i =>
            simpa only [fanHistory, Fin.tail_cons, Fin.cons_succ] using hw i
      · intro v hv
        have htail : Fin.tail v = w := by
          apply hwu
          intro i
          simpa only [fanHistory, Fin.cons_succ] using hv i.succ
        have hvw : v = Fin.cons (v 0) w := by
          funext i
          induction i using Fin.cases with
          | zero => rfl
          | succ i => exact congrFun htail i
        have hv0 : p.val 0 = affineToCP2 (semiProjectivePoint b
            (fanPredecessor b (v 0) q).1 (fanPredecessor b (v 0) q).2) := by
          have hv' := hv 0
          rw [hvw] at hv'
          simpa only [fanHistory, List.ofFn_cons, Fin.tail_cons, Fin.cons_zero,
            fanWordCurve] using hv'
        exact hvw.trans (congrArg
          (fun a : Bool => Fin.cons (α := fun _ : Fin (n + 1) => Bool) a w) (hsu (v 0) hv0))

