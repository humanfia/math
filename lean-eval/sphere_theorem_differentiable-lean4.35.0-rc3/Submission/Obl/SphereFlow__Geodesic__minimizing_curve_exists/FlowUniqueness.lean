import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.StaticFlow

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace StaticFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f : E → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)

/-- A solution defined only on a closed interval agrees there with the global cutoff flow.
Only one-sided derivatives are needed at the interval endpoints. -/
theorem eqOn_of_hasDerivWithinAt
    {α : ℝ → E} {a b : ℝ}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f (α t)) (Icc a b) t) :
    EqOn α (fun t => flow f hf hc (t - a) (α a)) (Icc a b) := by
  let V := EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hc)
  have hlip (t : ℝ) : LipschitzWith V.lipschitzConstant (fun x => f x) := V.lipschitz t
  have hαcont : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hαder (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt α (f (α t)) (Ici t) t := by
    apply (hα t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
    apply Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2)))
    intro s hs
    exact ⟨ht.1.trans hs.1, hs.2⟩
  have hβder (t : ℝ) :
      HasDerivAt (fun t => flow f hf hc (t - a) (α a))
        (f (flow f hf hc (t - a) (α a))) t := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hasDerivAt f hf hc (t - a) (α a)).scomp t ((hasDerivAt_id t).sub_const a)
  apply ODE_solution_unique hlip hαcont hαder
    (HasDerivAt.continuousOn (fun t _ => hβder t))
    (fun t _ => (hβder t).hasDerivWithinAt)
  simp only [sub_self, initial]


/-- A solution defined only on a closed interval agrees there with the global cutoff flow.
Only one-sided derivatives are needed at the interval endpoints. -/
theorem eqOn_of_hasDerivWithinAt_from_right
    {α : ℝ → E} {a b : ℝ}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (f (α t)) (Icc a b) t) :
    EqOn α (fun t => flow f hf hc (t - b) (α b)) (Icc a b) := by
  let V := EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hc)
  have hlip (t : ℝ) : LipschitzWith V.lipschitzConstant (fun x => f x) := V.lipschitz t
  have hαcont : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hαder (t : ℝ) (ht : t ∈ Ioc a b) :
      HasDerivWithinAt α (f (α t)) (Iic t) t := by
    apply (hα t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
    apply Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht.1)))
    intro s hs
    exact ⟨hs.2, hs.1.trans ht.2⟩
  have hβder (t : ℝ) :
      HasDerivAt (fun t => flow f hf hc (t - b) (α b))
        (f (flow f hf hc (t - b) (α b))) t := by
    simpa only [Function.comp_def, one_smul, id_eq] using
      (hasDerivAt f hf hc (t - b) (α b)).scomp t ((hasDerivAt_id t).sub_const b)
  apply ODE_solution_unique_of_mem_Icc_left
    (s := fun _ => univ) (fun t _ => (hlip t).lipschitzOnWith) hαcont hαder
    (fun _ _ => mem_univ _) (HasDerivAt.continuousOn (fun t _ => hβder t))
    (fun t _ => (hβder t).hasDerivWithinAt) (fun _ _ => mem_univ _)
  simp only [sub_self, initial]

end StaticFlow
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
