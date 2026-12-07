-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/DirectionalWeights.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PhysicalWeightBranches

/-! Directional lower bounds for continuous finite selections of smooth
scalar functions. The bound holds on all parallel displaced segments in a
neighborhood and is suitable for averaging. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology LeanEval.KnotTheory
open scoped ContDiff

/-- A continuous selection of finitely many increasing functions on a
closed interval attains its maximum at the right endpoint. -/
private theorem max_of_increasing_selection {ι : Type*} [Finite ι] {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (g : ι → ℝ → ℝ) (cf : ContinuousOn f (Icc a b))
    (cg : ∀ i, ContinuousOn (g i) (Icc a b)) (mono : ∀ i, StrictMonoOn (g i) (Icc a b))
    (sel : ∀ y ∈ Icc a b, ∃ i, f y = g i y) : f a ≤ f b := by
  obtain ⟨c,hc,maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cf
  suffices c = b by subst b; exact maximum (left_mem_Icc.mpr hab)
  by_contra ne
  have cb := lt_of_le_of_ne hc.2 ne
  have active (i : ι) : ∀ᶠ y in 𝓝[Icc a b] c, f y = g i y → f c = g i c := by
    by_cases h : f c = g i c
    · exact .of_forall (fun _ _ => h)
    · filter_upwards [((cf c hc).sub (cg i c hc)).eventually_ne (sub_ne_zero.mpr h)] with y hy eq
      exact (hy (sub_eq_zero.mpr eq)).elim
  obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp (eventually_all.mpr active)
  obtain ⟨y,cy,ys⟩ := exists_between (lt_min cb (lt_add_of_pos_right c hr))
  have hy : y ∈ Icc a b := ⟨hc.1.trans cy.le,(ys.trans_le (min_le_left ..)).le⟩
  have close : y ∈ ball c r := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr cy)]
    linarith [ys.trans_le (min_le_right b (c+r))]
  obtain ⟨i,e⟩ := sel y hy
  have inc := mono i hc hy cy
  rw [← near ⟨close,hy⟩ i e,← e] at inc
  exact (maximum hy).not_gt inc

namespace ScalarBranchesAt
variable {h : R3 → ℝ} {x v : R3} {slope : ℝ}

/-- Any strictly smaller slope holds on segments in a joint neighborhood
of the basepoint and the direction. -/
theorem directional_secants (B : ScalarBranchesAt h x v slope) (ch : Continuous h)
    {c : ℝ} (hc : c < slope) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ u ∈ ball v r, ∀ t : ℝ, 0 ≤ t → y+t • u ∈ ball x r →
      c*t ≤ h (y+t • u) - h y := by
  classical
  let I := ↥B.branches
  have deriv (i : I) : ∀ᶠ p : R3 × R3 in 𝓝 (x,v), DifferentiableAt ℝ i.val p.1 ∧
      c < fderiv ℝ i.val p.1 p.2 := by
    have sm := B.smooth i.val i.property
    have dif := (sm.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    have C := ((sm.continuousAt_fderiv (by simp)).comp (x := (x,v)) continuousAt_fst).clm_apply continuousAt_snd
    have lower : c < fderiv ℝ i.val x v := (B.derivative i.val i.property).symm ▸ hc
    exact (((continuous_fst.tendsto (x,v)).eventually dif).mono
      (fun p hd => hd.differentiableAt one_ne_zero)).and (C.eventually (lt_mem_nhds lower))
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp
    (((continuous_fst.tendsto (x,v)).eventually B.select).and (eventually_all.mpr deriv))
  refine ⟨r,hr,?_⟩
  intro y hy u hu t ht endNear
  let l (s : ℝ) := y+s • u
  have dl (s : ℝ) : HasDerivAt l u s := by
    simpa [l] using ((hasDerivAt_id s).smul_const u).const_add y
  have data (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∃ i : I, h (l s) = i.val (l s)) ∧
        ∀ i : I, DifferentiableAt ℝ i.val (l s) ∧ c < fderiv ℝ i.val (l s) u := by
    have seg : l s ∈ ball x r := by
      apply (convex_ball x r).segment_subset hy endNear
      rcases ht.eq_or_lt with rfl | positive
      · have zero := le_antisymm hs.2 hs.1
        simp [l,zero]
      · have k : s/t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hs.1 ht,(div_le_one positive).mpr hs.2⟩
        have line := lineMap_mem_segment ℝ y (y+t • u) k
        rw [AffineMap.lineMap_apply_module',add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ positive.ne'] at line
        simpa only [l,add_comm y] using line
    have ind : (l s,u) ∈ ball (x,v) r := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (mem_ball.mp seg) (mem_ball.mp hu)
    obtain ⟨⟨H,mem,sel⟩,der⟩ := near ind
    exact ⟨⟨⟨H,mem⟩,sel⟩,der⟩
  let F (i : I) (s : ℝ) := i.val (l s) - c*s
  have df (i : I) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (F i) (fderiv ℝ i.val (l s) u - c) s := by
    simpa [F,Function.comp_def,Pi.sub_def] using
      (((data s hs).2 i).1.hasFDerivAt.comp_hasDerivAt s (dl s)).sub ((hasDerivAt_id s).const_mul c)
  have cf (i : I) : ContinuousOn (F i) (Icc 0 t) := fun s hs => (df i s hs).continuousAt.continuousWithinAt
  have bound := max_of_increasing_selection ht (fun s => h (l s) - c*s) F
    ((ch.comp (show Continuous l by dsimp [l]; fun_prop)).sub (continuous_const.mul continuous_id)).continuousOn cf
    (fun i => strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..) (cf i)
      (fun s hs => (df i s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => sub_pos.mpr ((data s (interior_subset hs)).2 i).2))
    (fun s hs => ((data s hs).1).imp (fun i eq => congrArg (fun z : ℝ => z-c*s) eq))
  simpa only [l,zero_smul,add_zero,mul_zero,sub_zero] using (le_sub_comm.mp bound)

end ScalarBranchesAt
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
