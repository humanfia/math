-- Adapted from this LOT tree, o074/x0186 at 7b8c284, SolutionComparison.lean.
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniqueness on the full surviving interval, including a starting time at either end. -/

namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings

open Set Metric
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem eqOn_of_smooth_ode {v : ℝ × X → X} (hv : ContDiff ℝ ∞ v)
    {f g : ℝ → X} {a b s : ℝ} (hs : s ∈ Icc a b) (eqs : f s = g s)
    (df : ∀ t ∈ Icc a b, HasDerivAt f (v (t,f t)) t)
    (dg : ∀ t ∈ Icc a b, HasDerivAt g (v (t,g t)) t) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (df t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  let S := closedBall (0 : X) (max r R)
  obtain ⟨K,lip⟩ := hv.contDiffOn.exists_lipschitzOnWith (s := Icc a b ×ˢ S) (by simp)
    ((convex_Icc a b).prod (convex_closedBall _ _)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  have lv (t : ℝ) (ht : t ∈ Icc a b) : LipschitzOnWith K (fun x => v (t,x)) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using lip.dist_le_mul (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩
  have hf (t : ℝ) (ht : t ∈ Icc a b) : f t ∈ S := by
    simpa [S] using (hr t ht).trans (le_max_left _ R)
  have hg (t : ℝ) (ht : t ∈ Icc a b) : g t ∈ S := by
    simpa [S] using (hR t ht).trans (le_max_right r _)
  intro t ht
  rcases le_total t s with h | h
  · have sub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    have inc : Ioc t s ⊆ Icc a b := Ioc_subset_Icc_self.trans sub
    exact ODE_solution_unique_of_mem_Icc_left (fun u hu => lv u (inc hu))
      (cf.mono sub) (fun u hu => (df u (inc hu)).hasDerivWithinAt) (fun u hu => hf u (inc hu))
      (cg.mono sub) (fun u hu => (dg u (inc hu)).hasDerivWithinAt) (fun u hu => hg u (inc hu))
      eqs (left_mem_Icc.mpr h)
  · have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have inc : Ico s t ⊆ Icc a b := Ico_subset_Icc_self.trans sub
    exact ODE_solution_unique_of_mem_Icc_right (fun u hu => lv u (inc hu))
      (cf.mono sub) (fun u hu => (df u (inc hu)).hasDerivWithinAt) (fun u hu => hf u (inc hu))
      (cg.mono sub) (fun u hu => (dg u (inc hu)).hasDerivWithinAt) (fun u hu => hg u (inc hu))
      eqs (right_mem_Icc.mpr h)

theorem eq_of_smooth_ode {v : ℝ × X → X} (hv : ContDiff ℝ ∞ v)
    {f g : ℝ → X} {s : ℝ} (eqs : f s = g s)
    (df : ∀ t, HasDerivAt f (v (t,f t)) t) (dg : ∀ t, HasDerivAt g (v (t,g t)) t) : f = g := by
  funext t
  exact eqOn_of_smooth_ode hv (left_mem_uIcc (a := s) (b := t)) eqs (fun u _ => df u)
    (fun u _ => dg u) right_mem_uIcc

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings
