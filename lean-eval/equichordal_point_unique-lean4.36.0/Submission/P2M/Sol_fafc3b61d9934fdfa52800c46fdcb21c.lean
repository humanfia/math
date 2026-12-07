import Submission.P2M.Context_4d7b7832a8e34d30bfb3a38d4d59fa6d
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic
                                                                                 
                                                
                                           
                                           
                                              
                     

open Geometry.Equichordal ContinuousLinearMap Topology Filter Metric Set

private theorem transfer_analytic (b : ℂ) (q : ℂ × ℂ) (hq : q.1 + b ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => fanSlopeTransfer b p.1) q := by
  show AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1 - b) / (p.1 + b)) q
  exact (analyticAt_fst.fun_sub analyticAt_const).fun_div
    (analyticAt_fst.fun_add analyticAt_const) hq

private theorem slope_analytic (b : ℂ) (q : ℂ × ℂ) (hq : q.1 + b ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => fanSlopeTransfer b p.1 * p.2) q :=
  (transfer_analytic b q hq).mul analyticAt_snd

theorem _root_.P2M_Sol_fafc3b61d9934fdfa52800c46fdcb21c.solution (b : ℂ) (s : Bool) :
    IsOpen (fanPredecessorDomain b) ∧
    AnalyticOnNhd ℂ (fanPredecessor b s) (fanPredecessorDomain b) ∧
    ∀ x : ℂ, x + b ≠ 0 →
      (x, 0) ∈ fanPredecessorDomain b ∧
      fanPredecessor b s (x, 0) = ((if s then 1 else -1) - x, 0) ∧
      HasFDerivAt (fanPredecessor b s) (fanPredecessorDerivative b x) (x, 0) := by
  have hA := fanDirectionFunction_analytic_identities
  refine ⟨?_, ?_, ?_⟩
  · apply isOpen_iff_mem_nhds.2
    intro q hq
    have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 q, p.1 + b ≠ 0 :=
      (continuousAt_fst.add continuousAt_const).eventually_ne hq.1
    have hlt : ∀ᶠ p : ℂ × ℂ in 𝓝 q,
        ‖fanSlopeTransfer b p.1 * p.2‖ < 1 :=
      (slope_analytic b q hq.1).continuousAt.norm.eventually (gt_mem_nhds hq.2)
    filter_upwards [hne, hlt] with p hp hp'
    exact ⟨hp, hp'⟩
  · intro q hq
    have hw := slope_analytic b q hq.1
    have ha := (hA.1 _ (by simpa using hq.2)).comp hw
    exact (analyticAt_fst.neg.add (analyticAt_const.mul ha)).prod hw
  · intro x hx
    refine ⟨by simp [fanPredecessorDomain, hx], ?_, ?_⟩
    · simp [fanPredecessor, hA.2.1, sub_eq_add_neg, add_comm]
    · have hw : HasFDerivAt
          (fun p : ℂ × ℂ => fanSlopeTransfer b p.1 * p.2)
          (fanSlopeTransfer b x • snd ℂ ℂ ℂ) (x, 0) := by
        have ht : HasFDerivAt (fun p : ℂ × ℂ => fanSlopeTransfer b p.1)
            (fderiv ℂ (fun p : ℂ × ℂ => fanSlopeTransfer b p.1) (x, 0)) (x, 0) :=
          (transfer_analytic b (x, 0) hx).differentiableAt.hasFDerivAt
        have hs : HasFDerivAt (Prod.snd : ℂ × ℂ → ℂ) (snd ℂ ℂ ℂ) (x, 0) :=
          hasFDerivAt_snd
        exact (ht.mul hs).congr_fderiv (by
          apply ContinuousLinearMap.ext
          intro v
          change fanSlopeTransfer b x * v.2 + (0 : ℂ) * _ = fanSlopeTransfer b x * v.2
          ring)
      have hd : HasFDerivAt
          (fun p : ℂ × ℂ => fanDirectionFunction (fanSlopeTransfer b p.1 * p.2))
          (0 : (ℂ × ℂ) →L[ℂ] ℂ) (x, 0) := by
        have hh := hA.2.2.1.comp_hasFDerivAt_of_eq (x, (0 : ℂ)) hw (by simp)
        exact hh.congr_fderiv (by
          apply ContinuousLinearMap.ext
          intro v
          change (0 : ℂ) * _ = 0
          ring)
      have hf := (hasFDerivAt_fst (𝕜 := ℂ) (p := (x, (0 : ℂ)))).neg.add
        (hd.const_mul (if s then 1 else -1))
      exact (hf.prodMk hw).congr_fderiv (by
        apply ContinuousLinearMap.ext
        intro v
        apply Prod.ext
        · change -v.1 + (if s then 1 else -1) * (0 : ℂ) = -v.1
          ring
        · rfl)

