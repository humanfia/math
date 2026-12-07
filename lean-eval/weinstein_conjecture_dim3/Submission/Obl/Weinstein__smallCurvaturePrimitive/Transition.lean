import Submission.Obl.Weinstein__smallCurvaturePrimitive.ChartGauges

namespace Submission.Obl.Weinstein__smallCurvaturePrimitive

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Filter Metric
open scoped Topology ContDiff Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option linter.unusedSectionVars false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

local notation "IB" => 𝓘(ℝ, BoxSpace)

def jac (I : ModelWithCorners ℝ E H) (e : BoxSpace → M) (p : BoxSpace) : BoxSpace →L[ℝ] E :=
  mfderiv IB I e p

def invJac (I : ModelWithCorners ℝ E H) (e : M → BoxSpace) (x : M) : E →L[ℝ] BoxSpace :=
  mfderiv I IB e x

private def K := closedBall (0 : BoxSpace) 1
private theorem K_compact : IsCompact K := isCompact_closedBall ..
private theorem box_K : box ⊆ K := box_ball ▸ ball_subset_closedBall
private theorem K_double : K ⊆ closedBall (0 : BoxSpace) 2 := closedBall_subset_closedBall (by norm_num)

private theorem jac_factor (c : BoxCover I M) (i j : Fin c.size) {p q : BoxSpace}
    (hp : p ∈ box) (hq : q ∈ box) (heq : c.chart i p = c.chart j q) :
    (jac I (c.chart j) q).comp (fderiv ℝ ((c.chart j).symm ∘ c.chart i) p) = jac I (c.chart i) p := by
  let e := c.chart i
  let f := c.chart j
  let tr := f.symm ∘ e
  have hj := c.smooth j q (box_in_double hq)
  have hi := c.smooth i p (box_in_double hp)
  have hs : ContMDiffAt I IB ∞ f.symm (e p) := heq ▸ hj.2.2
  have htr : fderiv ℝ tr p =
      (invJac I f.symm (f q)).comp (jac I e p) := by
    have hh := mfderiv_comp (I := IB) p (hs.mdifferentiableAt (by simp)) (hi.2.1.mdifferentiableAt (by simp))
    change mfderiv IB IB tr p =
      (invJac I f.symm (c.chart i p)).comp (jac I e p) at hh
    rw [heq] at hh
    exact mfderiv_eq_fderiv.symm.trans hh
  obtain ⟨hcomp,_⟩ := chart_inverse_derivatives hj.1 hj.2.1 hj.2.2
  change (jac I f q).comp (fderiv ℝ tr p) = _
  rw [htr, ← ContinuousLinearMap.comp_assoc]
  change (jac I f q).comp (invJac I f.symm (f q)) = ContinuousLinearMap.id ℝ E at hcomp
  rw [hcomp]
  rfl

private theorem pair_bound (c : BoxCover I M) (i j : Fin c.size) :
    ∃ T : ℝ, ∀ p ∈ box, ∀ q ∈ box, c.chart i p = c.chart j q →
      ∀ R : E →L[ℝ] ℝ, ‖R.comp (jac I (c.chart i) p)‖ ≤ T * ‖R.comp (jac I (c.chart j) q)‖ := by
  let e := c.chart i
  let f := c.chart j
  let tr := f.symm ∘ e
  let : CompactSpace K := isCompact_iff_compactSpace.mp K_compact
  have hc (i : Fin c.size) : ContinuousOn (c.chart i) K :=
    fun p hp ↦ (c.smooth i p (K_double hp)).2.1.continuousAt.continuousWithinAt
  let S := {p : K | e p ∈ f '' K}
  have hS : IsCompact S :=
    ((K_compact.image_of_continuousOn (hc j)).isClosed.preimage (hc i).domRestrict).isCompact
  have hD : ContinuousOn (fun p : K ↦ fderiv ℝ tr p) S := by
    rintro p ⟨q,hq,heq⟩
    have hs : ContMDiffAt I IB ∞ f.symm (e p) := heq ▸ (c.smooth j q (K_double hq)).2.2
    have ht : ContDiffAt ℝ ∞ tr p :=
      (hs.comp _ (c.smooth i p (K_double p.2)).2.1).contDiffAt
    exact ((ht.continuousAt_fderiv (by simp)).comp continuousAt_subtype_val).continuousWithinAt
  obtain ⟨T,hT⟩ := hS.exists_bound_of_continuousOn hD
  refine ⟨T,?_⟩
  intro p hp q hq heq R
  have hjac := jac_factor c i j hp hq heq
  have ht := hT ⟨p,box_K hp⟩ ⟨q,box_K hq,heq.symm⟩
  calc
    _ = ‖(R.comp (jac I f q)).comp (fderiv ℝ tr p)‖ := by
      rw [ContinuousLinearMap.comp_assoc, hjac]
    _ ≤ _ := ((R.comp (jac I f q)).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left ht (norm_nonneg (R.comp (jac I f q)))).trans_eq (mul_comm ..))

/-- Uniform comparison between chart norms on all overlaps, including points approaching
the edges of the unit boxes. It uses smoothness of both charts on the closed double box. -/
theorem transition_bound (c : BoxCover I M) : ∃ T > (0:ℝ),
    ∀ i p, p ∈ box → ∀ j q, q ∈ box → c.chart i p = c.chart j q →
    ∀ R : E →L[ℝ] ℝ, ‖R.comp (jac I (c.chart i) p)‖ ≤ T * ‖R.comp (jac I (c.chart j) q)‖ := by
  choose D hD using pair_bound c
  obtain ⟨T,hT⟩ := Finite.exists_le (Function.uncurry D)
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro i p hp j q hq he R
  exact (hD i j p hp q hq he R).trans (mul_le_mul_of_nonneg_right
    ((hT (i,j)).trans (le_max_right ..)) (norm_nonneg _))

end
end Submission.Obl.Weinstein__smallCurvaturePrimitive
