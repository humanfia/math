-- Adapted from o003/x0008, 6acd3fd, Submission/Obl/Disk__nontrivialFundamentalGroup/FarEdge.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CollisionPullback

/-!
# Exterior edge forms over the closed clutching square

The motion agrees with the identity beyond its collar. The closed square
has unique derivatives on both sides and at its corners, so the exterior
prescription determines the full ambient pullback there.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.DiskAngular
open Set Filter Topology
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Interpolated position of a finite endpoint in the exterior formula. -/
def interpolatedVertex (p : SmoothLoop) (q : Base) (x : E) : E :=
  x + q.1 • (p.motion (q.2,x) - x)

theorem smooth_interpolatedVertex (p : SmoothLoop) {b : X → Base} {v : X → E}
    (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ interpolatedVertex p (b x) (v x)) :=
  hv.add (hb.fst.smul ((p.smooth_motion.comp (hb.snd.prodMk hv)).sub hv))

private theorem pull_eq_of_eqOn {f g : X → Y} {s : Set X} {x : X} (η : ThreeForm Y)
    (h : EqOn f g s) (hx : x ∈ s) (hu : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) : pull f η x = pull g η x := by
  have hd : fderiv ℝ f x = fderiv ℝ g x := by
    rw [← hf.fderivWithin hu, ← hg.fderivWithin hu]
    exact fderivWithin_congr' h hx
  simp only [pull, h hx, hd]

private def finiteToFar (p : SmoothLoop) (z : PairChart) : E :=
  z.2.2 - interpolatedVertex p z.1 z.2.1

private theorem smooth_finiteToFar (p : SmoothLoop) : ContDiff ℝ ∞ (finiteToFar p) :=
  (contDiff_snd.comp contDiff_snd).sub (smooth_interpolatedVertex p contDiff_fst (contDiff_fst.comp contDiff_snd))

private theorem smooth_exteriorDifference (p : SmoothLoop) : ContDiff ℝ ∞ (exteriorDifference p) :=
  (smooth_interpolatedVertex p contDiff_fst (contDiff_snd.comp contDiff_snd)).sub
    (smooth_interpolatedVertex p contDiff_fst (contDiff_fst.comp contDiff_snd))

private theorem exteriorDifference_pull_far (p : SmoothLoop) {z : PairChart}
    (hz : z.1 ∈ square) (hlarge : 1 < ‖z.2.2‖) : pull (exteriorDifference p) normalizedAngular z =
      pull (finiteToFar p) normalizedAngular z := by
  obtain ⟨r,hr,hcollar⟩ := p.collar
  let D : Set PairChart := square ×ˢ (univ : Set E) ×ˢ {y : E | 1 < ‖y‖}
  have hD : UniqueDiffOn ℝ D := ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod
    (uniqueDiffOn_univ.prod (isOpen_lt continuous_const continuous_norm).uniqueDiffOn)
  have hmem : z ∈ D := ⟨hz,mem_univ _,hlarge⟩
  apply pull_eq_of_eqOn normalizedAngular _ hmem (hD z hmem)
    ((smooth_exteriorDifference p).differentiable (by simp) _) ((smooth_finiteToFar p).differentiable (by simp) _)
  intro y hy
  have hm := (hcollar y.1 hy.1 y.2.2 (hr.trans hy.2.2)).1
  simp [exteriorDifference,finiteToFar,interpolatedVertex,hm]

/-- The positive-radius trace of an infinity edge recovers the given
propagator, including at endpoints of the closed parameter square. -/
theorem infinityEdge_eq_propagator_at {p : SmoothLoop} (w : Propagator p)
    {b : X → Base} {r : X → ℝ} {u c : X → E} {x : X}
    (hb : DifferentiableAt ℝ b x) (hr : DifferentiableAt ℝ r x) (hu : DifferentiableAt ℝ u x)
    (hc : DifferentiableAt ℝ c x) (hbase : b x ∈ square) (hpos : 0 < r x)
    (hl : 1 < ‖(r x)⁻¹ • u x‖) (hn : u x - r x • interpolatedVertex p (b x) (c x) ≠ 0)
    (he : interior w.form (b x,c x,(r x)⁻¹ • u x) =
      pull (exteriorDifference p) normalizedAngular (b x,c x,(r x)⁻¹ • u x)) :
    infinityEdge r u (fun y ↦ interpolatedVertex p (b y) (c y)) x =
      pull (fun y ↦ (b y,c y,(r y)⁻¹ • u y)) (interior w.form) x := by
  let A (y : X) := interpolatedVertex p (b y) (c y)
  let F (y : X) : PairChart := (b y,c y,(r y)⁻¹ • u y)
  have hF : DifferentiableAt ℝ F x := hb.prodMk (hc.prodMk ((hr.inv hpos.ne').smul hu))
  have hA : DifferentiableAt ℝ A x := hc.add (hb.fst.smul
    (((p.smooth_motion.differentiable (by simp) _).comp x (hb.snd.prodMk hc)).sub hc))
  change infinityEdge r u A x = (interior w.form (F x)).compContinuousLinearMap (fderiv ℝ F x)
  rw [infinityEdge_eq_longChord hr hu hA hpos hn, he.trans (exteriorDifference_pull_far p hbase hl)]
  exact (pull_comp_at normalizedAngular hF ((smooth_finiteToFar p).differentiable (by simp) _)).symm

/-- Symmetry of the given propagator reverses an edge in any coordinate chart. -/
theorem pull_pair_symmetric {p : SmoothLoop} (w : Propagator p) {b : X → Base} {v u : X → E} {x : X}
    (hb : DifferentiableAt ℝ b x) (hv : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ u x)
    (hx : b x ∈ square) (hne : v x ≠ u x) :
    pull (fun y ↦ (b y,v y,u y)) (interior w.form) x = pull (fun y ↦ (b y,u y,v y)) (interior w.form) x := by
  let f (y : X) : PairChart := (b y,v y,u y)
  let swap (z : PairChart) : PairChart := (z.1,z.2.swap)
  have hs : DifferentiableAt ℝ swap (f x) := by dsimp [swap,Prod.swap]; fun_prop
  have he := w.symmetric (f x) hx hne
  change (interior w.form (f x)).compContinuousLinearMap (fderiv ℝ f x) = _
  rw [← he]
  exact pull_comp_at (interior w.form) (hb.prodMk (hv.prodMk hu)) hs

/-- Uniform control on all transformed finite endpoints in a fixed ball
and for the entire parameter square. -/
theorem exists_endpoint_bound (p : SmoothLoop) (R : ℝ) : ∃ M : ℝ, 1 < M ∧ R < M ∧
    ∀ q ∈ square, ∀ y : E, ‖y‖ ≤ R → ‖interpolatedVertex p q y‖ < M := by
  let D := square ×ˢ Metric.closedBall (0 : E) R
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hf : Continuous (fun z : Base × E ↦ ‖interpolatedVertex p z.1 z.2‖) :=
    (smooth_interpolatedVertex p contDiff_fst contDiff_snd).continuous.norm
  obtain ⟨B,hB⟩ := (hc.image hf).bddAbove
  refine ⟨max 1 (max R B) + 1, by linarith [le_max_left (1:ℝ) (max R B)],
    by linarith [(le_max_left R B).trans (le_max_right 1 (max R B))], ?_⟩
  intro q hq y hy
  have hm : (q,y) ∈ D := ⟨hq, by simpa [Metric.mem_closedBall,dist_eq_norm] using hy⟩
  have h := hB (mem_image_of_mem (fun z : Base × E ↦ ‖interpolatedVertex p z.1 z.2‖) hm)
  exact lt_of_le_of_lt h (by linarith [(le_max_right R B).trans (le_max_right 1 (max R B))])

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
