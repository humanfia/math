import Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorCorrection

/- Adapted from this LOT tree, o020, x0089 at 7a6c56e, ExteriorNormalization.lean. -/

/-!
# Recovering the frozen exterior prescription

The input is the smooth polar form of a square chart whose tangential
traces are normalized. Its exterior angular form is expressed using
the chart's endpoint displacement. Restricting the correction cylinder
at time one gives a propagator with the frozen interpolated chord.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord

open Submission.Lib Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Function Filter NormedSpace
open scoped ContDiff Topology

noncomputable section

structure ChartForm (p : SmoothLoop) where
  displacement : Displacement
  form : ThreeForm PolarChart
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ form z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → extDeriv (interior form) z = 0
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior form) z = interior form z
  collision : ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) form z =
      pull (fun w : PairChart ↦ p.frame (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z
  exterior : ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ → interior form z = pull (chord displacement) DiskAngular.normalizedAngular z
  bottom : TetrahedronIntegral.SideTrace form (fun t ↦ (0,t)) Prod.snd
  top : TetrahedronIntegral.SideTrace form (fun t ↦ (1,t)) p.motion
  left : TetrahedronIntegral.SideTrace form (fun s ↦ (s,0)) Prod.snd
  right : TetrahedronIntegral.SideTrace form (fun s ↦ (s,1)) Prod.snd
  side_shift : ∀ q ∈ square, q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 →
    ∀ x, (frozen p).shift (q,x) = displacement.shift (q,x)

variable {p : SmoothLoop}

def ChartForm.family (U : ChartForm p) := cylinder U.form U.displacement (frozen p)

def slice (A : ThreeForm PolarFamily) (b : ℝ) : ThreeForm PolarChart := pull (Prod.mk b) A

theorem slice_end (A : ThreeForm PolarFamily) (b : ℝ) {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior (slice A b) z = pull (Prod.mk b) (pairForm A) z :=
  pull_commute A (f := pairPolar) (B := Prod.mk b) (A := Prod.mk b) (g := toPolar) rfl
    ((smoothAt_pairPolar hz).differentiableAt (by simp)) ((differentiableAt_const _).prodMk differentiableAt_id)
    ((differentiableAt_const _).prodMk differentiableAt_id) ((smooth_toPolar (z := (b,z)) hz).differentiableAt (by simp))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pull_slice_pair (A : ThreeForm PolarFamily) (b : ℝ) {f : X → PairChart} {z : X}
    (hf : DifferentiableAt ℝ f z) (hz : (f z).2.1 ≠ (f z).2.2) :
    pull f (interior (slice A b)) z = pull (Prod.mk b ∘ f) (pairForm A) z := by
  rw [pull_eq_at f (slice_end A b hz),pull_compose _ hf ((differentiableAt_const _).prodMk differentiableAt_id)]

private theorem near_slice (A : ThreeForm PolarFamily) (b : ℝ) {z : PairChart} (hz : z.2.1 ≠ z.2.2) :
    interior (slice A b) =ᶠ[𝓝 z] pull (Prod.mk b) (pairForm A) := by
  filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mem_nhds hz]
    with w hw
  exact slice_end A b hw

theorem ChartForm.smooth_family (U : ChartForm p) {z : PolarFamily} (hb : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hr : 0 ≤ z.2.2.2.1) (hu : ‖z.2.2.2.2‖ = 1) :
    ContDiffAt ℝ ∞ U.family z := smooth_cylinder _ _ (U.smooth _ hq hr hu) hb hq hu

theorem ChartForm.closed_family (U : ChartForm p) {z : PairFamily} (hb : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hz : z.2.2.1 ≠ z.2.2.2) : extDeriv (pairForm U.family) z = 0 :=
  closed_cylinder _ _ (smoothAt_pull (f := pairPolar)
    (U.smooth _ hq (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hz.symm))) (smoothAt_pairPolar hz))
    (U.closed _ hq hz) hb hq hz

theorem ChartForm.collision_family (U : ChartForm p) {z : PairFamily} (hq : z.2.1 ∈ square)
    (hz : z.2.2.2 ≠ 0) :
    pull (fun w : PairFamily ↦ (w.1,w.2.1,w.2.2.1,0,normalize w.2.2.2)) U.family z =
      pull (fun w : PairFamily ↦ p.frame (w.2.1,w.2.2.1) w.2.2.2) DiskAngular.normalizedAngular z := by
  let v (w : PairChart) := p.frame (w.1,w.2.1) w.2.2
  have hv : ContDiff ℝ ∞ v := (p.smooth_frame.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
    (contDiff_snd.comp contDiff_snd)
  exact (collision_cylinder U.form U.displacement (frozen p) hz).trans
    ((pull_eq_at (β := pull v DiskAngular.normalizedAngular) Prod.snd (U.collision _ hq hz)).trans
      (pull_compose _ differentiableAt_snd (hv.differentiable (by simp) _)))

theorem ChartForm.side_family (U : ChartForm p) {side : ℝ → Base} {g : ℝ × E → E}
    (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g) (ht : TetrahedronIntegral.SideTrace U.form side g)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, side t ∈ square ∧
      ((side t).1 = 0 ∨ (side t).1 = 1 ∨ (side t).2 = 0 ∨ (side t).2 = 1)) :
    ClutchingCylinder.SideTrace U.family side (fun w ↦ g w.2) :=
  side_cylinder _ _ hs hg ht (fun t ht ↦ U.side_shift _ (hb t ht).1 (hb t ht).2)

theorem ChartForm.smooth_slice (U : ChartForm p) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {z : PolarChart} (hq : z.1 ∈ square) (hr : 0 ≤ z.2.2.1) (hu : ‖z.2.2.2‖ = 1) :
    ContDiffAt ℝ ∞ (slice U.family b) z := smoothAt_pull (f := Prod.mk b)
      (U.smooth_family (z := (b,z)) hb hq hr hu) (contDiffAt_const.prodMk contDiffAt_id)

theorem ChartForm.closed_slice (U : ChartForm p) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    extDeriv (interior (slice U.family b)) z = 0 := by
  rw [(near_slice U.family b hz).extDeriv_eq]
  have hs : ContDiffAt ℝ ∞ (pairForm U.family) (b,z) := smoothAt_pull (f := toPolar)
    (U.smooth_family (z := toPolar (b,z)) hb hq (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hz.symm)))
    (smooth_toPolar hz)
  exact closed_pull (contDiffAt_const.prodMk contDiffAt_id) hs (U.closed_family hb hq hz)

theorem ChartForm.symmetric_slice (U : ChartForm p) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {z : PairChart} (hq : z.1 ∈ square) (hz : z.2.1 ≠ z.2.2) :
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior (slice U.family b)) z =
      interior (slice U.family b) z := by
  let g (w : PairChart) := (w.1,w.2.swap)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  rw [pull_slice_pair U.family b (f := g) (hg.differentiable (by simp) _) hz.symm,slice_end _ _ hz]
  change pull (swap ∘ Prod.mk b) _ z = _
  rw [← pull_compose _ (f := Prod.mk b) ((differentiableAt_const _).prodMk differentiableAt_id)
    (smooth_swap.differentiable (by simp) _)]
  exact pull_eq_at _ (symmetric_cylinder (z := (b,z)) _ _ (U.symmetric _ hq hz) hb hq hz)

theorem ChartForm.collision_slice (U : ChartForm p) (b : ℝ) {z : PairChart} (hq : z.1 ∈ square)
    (hu : z.2.2 ≠ 0) :
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) (slice U.family b) z =
      pull (fun w : PairChart ↦ p.frame (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z := by
  let g (w : PairChart) : PolarChart := (w.1,w.2.1,0,normalize w.2.2)
  have hg : ContDiffAt ℝ ∞ g z := contDiffAt_fst.prodMk ((contDiffAt_fst.comp z contDiffAt_snd).prodMk
    (contDiffAt_const.prodMk ((smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z
      (contDiffAt_snd.comp z contDiffAt_snd))))
  have h0 : corrPolar U.displacement (frozen p) (b,g z) = 0 :=
    (corrPolar_short _ _ (z := (b,g z)) (by change 0 < threshold _ _ + 1; linarith [threshold_pos U.displacement (frozen p)])).self_of_nhds
  have he : U.family (b,g z) = pull Prod.snd U.form (b,g z) := by
    change _ + corrPolar _ _ _ = _
    rw [h0,add_zero]
  have hs : slice U.family b (g z) = U.form (g z) := by
    rw [slice,pull_eq_at (β := pull Prod.snd U.form) (Prod.mk b) he,pull_compose _
      ((differentiableAt_const _).prodMk differentiableAt_id) differentiableAt_snd]
    change (U.form (g z)).compContinuousLinearMap (fderiv ℝ id (g z)) = _
    rw [fderiv_id]
    rfl
  exact (pull_eq_at g hs).trans (U.collision _ hq hu)

theorem side_slice (A : ThreeForm PolarFamily) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    {side : ℝ → Base} {g : ℝ × E → E} (hs : ContDiff ℝ ∞ side) (hg : ContDiff ℝ ∞ g)
    (h : ClutchingCylinder.SideTrace A side (fun w ↦ g w.2)) :
    TetrahedronIntegral.SideTrace (slice A b) side g := by
  intro z ht hz
  let f (w : ℝ × E × E) : PairChart := (side w.1,w.2)
  let F (y : ℝ × ℝ × E × E) : PairFamily := (y.1,f y.2)
  let v (w : ℝ × E × E) : E := g (w.1,w.2.2)-g (w.1,w.2.1)
  have hf : ContDiff ℝ ∞ f := (hs.comp contDiff_fst).prodMk contDiff_snd
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (hf.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ v := (hg.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))).sub
    (hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have he : pull F (pairForm A) (b,z) = pull (v ∘ Prod.snd) DiskAngular.normalizedAngular (b,z) := h _ hb ht hz
  rw [pull_slice_pair A b (f := f) (hf.differentiable (by simp) _) hz]
  change pull (F ∘ Prod.mk b) _ z = _
  rw [← pull_compose _ (f := Prod.mk b) ((differentiableAt_const _).prodMk differentiableAt_id) (hF.differentiable (by simp) _),
    pull_eq_at (Prod.mk b) he, pull_compose _ (f := Prod.mk b) ((differentiableAt_const _).prodMk differentiableAt_id)
      ((hv.comp contDiff_snd).differentiable (by simp) _)]
  rfl

theorem ChartForm.exterior_terminal (U : ChartForm p) :
    ∃ R > (1 : ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
      interior (slice U.family 1) z = pull (exteriorDifference p) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,hD⟩ := U.exterior
  refine ⟨farRadius U.displacement (frozen p) R, hR.trans (farRadius_gt _ _ _),?_⟩
  intro z hq hn hz
  have he : pairForm U.family (1,z) = pull (fun w : PairFamily ↦ blend U.displacement (frozen p) w.1 w.2)
      DiskAngular.normalizedAngular (1,z) := exterior_cylinder (z := (1,z)) U.displacement (frozen p) hD hq hn hz
  rw [slice_end _ _ hn,pull_eq_at (Prod.mk 1) he,pull_compose _ (f := Prod.mk 1) ((differentiableAt_const _).prodMk differentiableAt_id)
    ((smooth_blend _ _).differentiable (by simp) _)]
  have eqv : (fun w : PairFamily ↦ blend U.displacement (frozen p) w.1 w.2) ∘ Prod.mk 1 = exteriorDifference p := by
    funext w
    simp [Function.comp_apply,blend,chord_frozen]
  rw [eqv]

/-- An admissible propagator for the same square clutch and the same finite collision frame. -/
def ChartForm.normalized (U : ChartForm p) : Propagator p where
  form := slice U.family 1
  smooth _ := U.smooth_slice (right_mem_Icc.mpr zero_le_one)
  closed _ := U.closed_slice (right_mem_Icc.mpr zero_le_one)
  symmetric _ := U.symmetric_slice (right_mem_Icc.mpr zero_le_one)
  collision _ := U.collision_slice 1
  exterior := U.exterior_terminal
  bottom := side_slice _ (right_mem_Icc.mpr zero_le_one) (contDiff_const.prodMk contDiff_id) contDiff_snd
    (U.side_family (contDiff_const.prodMk contDiff_id) contDiff_snd U.bottom
      (fun _ ht ↦ ⟨⟨left_mem_Icc.mpr zero_le_one,ht⟩,Or.inl rfl⟩))
  top := side_slice _ (right_mem_Icc.mpr zero_le_one) (contDiff_const.prodMk contDiff_id) p.smooth_motion
    (U.side_family (contDiff_const.prodMk contDiff_id) p.smooth_motion U.top
      (fun _ ht ↦ ⟨⟨right_mem_Icc.mpr zero_le_one,ht⟩,Or.inr (Or.inl rfl)⟩))
  left := side_slice _ (right_mem_Icc.mpr zero_le_one) (contDiff_id.prodMk contDiff_const) contDiff_snd
    (U.side_family (contDiff_id.prodMk contDiff_const) contDiff_snd U.left
      (fun _ hs ↦ ⟨⟨hs,left_mem_Icc.mpr zero_le_one⟩,Or.inr (Or.inr (Or.inl rfl))⟩))
  right := side_slice _ (right_mem_Icc.mpr zero_le_one) (contDiff_id.prodMk contDiff_const) contDiff_snd
    (U.side_family (contDiff_id.prodMk contDiff_const) contDiff_snd U.right
      (fun _ hs ↦ ⟨⟨hs,right_mem_Icc.mpr zero_le_one⟩,Or.inr (Or.inr (Or.inr rfl))⟩))

theorem ChartForm.finish (U : ChartForm p) : EndTrace U.family 1 U.normalized.form :=
  fun _ _ hz ↦ (slice_end U.family 1 hz).symm

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord
