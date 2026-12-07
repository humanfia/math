-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SmoothImageCircle.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.LengthCharts
import Submission.Lib.MarkedSuperlevels.Extension

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength

open Set Filter Function Metric LeanEval.KnotTheory
open scoped ContDiff Topology

private noncomputable def axis (s : ℝ) : ℂ × ℝ := (s • Complex.I,0)

private theorem smooth_axis : ContDiff ℝ ∞ axis :=
  (contDiff_id.smul contDiff_const).prodMk contDiff_const

private theorem axis_read (s : ℝ) : (axis s).1.im = s := by simp [axis]

private theorem axis_eq {z : ℂ × ℝ} (h₁ : z.1.re = 0) (h₂ : z.2 = 0) :
    axis z.1.im = z := by
  apply Prod.ext
  · apply Complex.ext <;> simp [axis,h₁]
  · exact h₂.symm

private theorem chart_of_line {c : ℝ → R3} (cc : Continuous c) {t : ℝ}
    (loc : ∃ V ∈ 𝓝 t, InjOn c V) (p : OpenPartialHomeomorph R3 (ℂ × ℝ))
    (atPoint : c t ∈ p.source) (sp : ContDiffOn ℝ ∞ p p.source)
    (si : ContDiffOn ℝ ∞ p.symm p.target)
    (line : ∀ s, c s ∈ p.source → (p (c s)).1.re = 0 ∧ (p (c s)).2 = 0) :
    RegularImageAt c t := by
  let read (x : R3) := (p x).1.im
  let θ := read ∘ c
  let Y := axis ⁻¹' p.target
  have yOp : IsOpen Y := p.open_target.preimage smooth_axis.continuous
  have axisVal (s) (hs : c s ∈ p.source) : axis (θ s) = p (c s) :=
    axis_eq (line s hs).1 (line s hs).2
  have ys : θ t ∈ Y := by
    change axis (θ t) ∈ p.target
    rw [axisVal t atPoint]
    exact p.map_source atPoint
  have src : c ⁻¹' p.source ∈ 𝓝 t := (p.open_source.preimage cc).mem_nhds atPoint
  have sr : ContDiffOn ℝ ∞ read p.source := Complex.imCLM.contDiff.comp_contDiffOn sp.fst
  have θc : ContinuousOn θ (c ⁻¹' p.source) := sr.continuousOn.comp cc.continuousOn (mapsTo_preimage ..)
  have τ := θc.continuousAt src
  have sArc : ContDiffOn ℝ ∞ (p.symm ∘ axis) Y := si.comp smooth_axis.contDiffOn (mapsTo_preimage ..)
  obtain ⟨g,sg,_,_,gg⟩ := Lib.MarkedSuperlevels.compact_germ_extension
    (isCompact_singleton (x := θ t)) yOp (singleton_subset_iff.mpr ys) sArc
  have germ := gg (θ t) (mem_singleton _)
  have gt : g (θ t) = c t := by
    rw [germ.self_of_nhds,comp_apply,axisVal t atPoint,p.left_inv atPoint]
  have inv : (read ∘ g) =ᶠ[𝓝 (θ t)] id := by
    filter_upwards [germ,yOp.mem_nhds ys] with s hs hy
    change (p (g s)).1.im = s
    rw [hs,comp_apply,p.right_inv hy,axis_read]
  have gReg : deriv g (θ t) ≠ 0 := by
    intro hzero
    have hRead := (sr.contDiffAt (p.open_source.mem_nhds (gt.symm ▸ atPoint))).differentiableAt (by decide)
    have der := hRead.hasFDerivAt.comp_hasDerivAt (θ t) (sg.differentiable (by decide) _).hasDerivAt
    have e := der.deriv
    rw [inv.deriv_eq,deriv_id,hzero,map_zero] at e
    exact one_ne_zero e
  have agree : c =ᶠ[𝓝 t] (g ∘ θ) := by
    filter_upwards [src,τ.tendsto.eventually germ] with s hs eg
    rw [comp_apply,eg,comp_apply,axisVal s hs,p.left_inv hs]
  obtain ⟨I,ni,ci⟩ := loc
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem src ni) agree)
  let a := t-r/2
  let b := t+r/2
  have inside : t ∈ Ioo a b := by dsimp [a,b]; constructor <;> linarith
  have within : Icc a b ⊆ ball t r := by
    intro y ⟨ha,hb⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [a,b] at ha hb
    constructor <;> linarith
  have eq : EqOn c (g ∘ θ) (Icc a b) := fun _ hy => (sub (within hy)).2
  have cθ := θc.mono (fun _ hy => (sub (within hy)).1.1)
  have iθ : InjOn θ (Icc a b) := fun x hx y hy e =>
    ci (sub (within hx)).1.2 (sub (within hy)).1.2 ((eq hx).trans ((congrArg g e).trans (eq hy).symm))
  rcases cθ.strictMonoOn_of_injOn_Icc' (inside.1.trans inside.2).le iθ with asc | desc
  · exact ⟨a,b,inside,θ,g,cθ,asc,sg,gReg,eq⟩
  · refine ⟨a,b,inside,fun y => -θ y,fun s => g (-s),cθ.neg,desc.neg,sg.comp contDiff_id.neg,?_,?_⟩
    · simpa only [deriv_comp_neg,neg_neg,neg_ne_zero] using gReg
    · intro x hx
      simpa only [comp_apply,neg_neg] using eq hx

/-- A topological embedded circle lying in the coordinate lines of smooth
local image charts has a smooth regular parametrization onto the same set. -/
theorem knot_of_local_curve_charts (b : C(Circle,R3)) (bi : Injective b)
    (charts : ∀ z : Circle, ∃ p : OpenPartialHomeomorph R3 (ℂ × ℝ), b z ∈ p.source ∧
      ContDiffOn ℝ ∞ p p.source ∧ ContDiffOn ℝ ∞ p.symm p.target ∧
      ∀ w : Circle, b w ∈ p.source → (p (b w)).1.re = 0 ∧ (p (b w)).2 = 0) :
    ∃ K : Knot, range K.curve = range b := by
  let c := b ∘ Circle.exp
  have loc (t : ℝ) : ∃ V ∈ 𝓝 t, InjOn c V := by
    obtain ⟨V,vo,tv,iv⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective t
    exact ⟨V,vo.mem_nhds tv,fun _ hx _ hy eq => iv hx hy (bi eq)⟩
  have good (t : ℝ) : RegularImageAt c t := by
    obtain ⟨p,src,sp,si,line⟩ := charts (Circle.exp t)
    exact chart_of_line (b.continuous.comp Circle.isCoveringMap_exp.continuous) (loc t) p
      src sp si (fun s => line (Circle.exp s))
  obtain ⟨K,img⟩ := smooth_knot_of_regular_image (Circle.periodic_exp.comp b)
    (fun _ hx _ hy eq => Circle.exp_injOn_Ico (by simp) hx hy (bi eq)) good loc
  exact ⟨K,img.trans (Circle.exp_surjective.range_comp b)⟩

/-- The bottom stage of a neat disk descent has a regular smooth knot as
its rim. The given disk parametrization is only continuous. Its target may
be an open physical region mapped injectively into three-space. -/
theorem smooth_knot_of_neat_rim {Y : Type*} [TopologicalSpace Y]
    (q : Y → R3) (qc : Continuous q) (qi : Injective q)
    (d : C(↥(closedBall (0:ℂ) 1),Y)) (di : Injective d) (ρ : R3 → ℝ)
    (rimZero : ∀ w, ρ (q (d w)) = 0 ↔ ‖w.val‖ = 1)
    (charts : ∀ w : ↥(closedBall (0:ℂ) 1), ‖w.val‖ = 1 →
      ∃ (O : Set Y) (p : OpenPartialHomeomorph R3 (ℂ × ℝ)),
        d w ∈ O ∧ q '' O = p.source ∧ ContDiffOn ℝ ∞ p p.source ∧ ContDiffOn ℝ ∞ p.symm p.target ∧
        ∀ x ∈ O, (x ∈ range d ↔ (p (q x)).2 = 0 ∧ (p (q x)).1.re ≤ 0) ∧
          (ρ (q x) = 0 ↔ (p (q x)).1.re = 0)) :
    ∃ K : Knot, range K.curve = range (fun z : Circle =>
      q (d ⟨z.val,sphere_subset_closedBall z.property⟩)) := by
  let rim (z : Circle) : ↥(closedBall (0:ℂ) 1) := ⟨z.val,sphere_subset_closedBall z.property⟩
  have rc : Continuous rim := continuous_subtype_val.subtype_mk _
  have ri : Injective rim := fun _ _ e => Subtype.ext (congrArg (fun y : ↥(closedBall (0:ℂ) 1) => y.val) e)
  let b : C(Circle,R3) := ⟨q ∘ d ∘ rim,qc.comp (d.continuous.comp rc)⟩
  apply knot_of_local_curve_charts b (qi.comp (di.comp ri))
  intro z
  obtain ⟨O,p,inO,src,sp,si,chart⟩ := charts (rim z) (Circle.norm_coe z)
  refine ⟨p,src ▸ mem_image_of_mem q inO,sp,si,fun w hw => ?_⟩
  have wo : d (rim w) ∈ O := qi.mem_set_image.mp (src.symm ▸ hw)
  exact ⟨(chart _ wo).2.mp ((rimZero _).mpr (Circle.norm_coe w)),
    ((chart _ wo).1.mp (mem_range_self (rim w))).1⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CurveLength
