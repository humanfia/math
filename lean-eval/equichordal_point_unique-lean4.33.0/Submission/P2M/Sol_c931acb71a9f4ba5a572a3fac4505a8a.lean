import Submission.P2M.Context_66296c9fe6b54828a7eec06bd0ec6fad
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic
                                         
                                     
                                           
                     

open Filter Topology Set

theorem _root_.P2M_Sol_c931acb71a9f4ba5a572a3fac4505a8a.solution (f : ℂ → ℂ) (hf : Meromorphic f)
    (hinf : MeromorphicAt (fun z => f z⁻¹) 0) :
    {a : ℂ | ¬ AnalyticAt ℂ f a}.Finite := by
  have hcod : {a : ℂ | AnalyticAt ℂ f a} ∈ codiscrete ℂ :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hc : IsClosed {a : ℂ | ¬ AnalyticAt ℂ f a} :=
    (mem_codiscrete'.mp hcod).1.isClosed_compl
  have hd : IsDiscrete {a : ℂ | ¬ AnalyticAt ℂ f a} :=
    (mem_codiscrete'.mp hcod).2
  have hb : Bornology.IsBounded {a : ℂ | ¬ AnalyticAt ℂ f a} := by
    change ∀ᶠ a in Bornology.cobounded ℂ, ¬ ¬ AnalyticAt ℂ f a
    filter_upwards [tendsto_inv₀_cobounded'.eventually hinf.eventually_analyticAt,
      tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with a ha hane
    apply not_not.mpr
    have ha0 : a ≠ 0 := by simpa using hane
    have h := ha.comp (analyticAt_id.inv ha0)
    simpa only [Function.comp_def, inv_inv] using h
  exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩).finite hd

