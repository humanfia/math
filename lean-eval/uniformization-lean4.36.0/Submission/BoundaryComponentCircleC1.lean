import Submission.BoundaryComponentC1
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Topology

noncomputable section

def circleRelativeAngle (z w : Circle) : ℝ :=
  Complex.arg (((z⁻¹ * w : Circle) : ℂ))

theorem contDiffAt_arg_one : ContDiffAt ℝ 1 Complex.arg (1 : ℂ) := by
  have hlog : ContDiffAt ℝ 1 Complex.log (1 : ℂ) :=
    (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have him : ContDiffAt ℝ 1 (fun q : ℂ => q.im) (Complex.log 1) :=
    Complex.imCLM.contDiff.contDiffAt
  have h := him.comp (1 : ℂ) hlog
  convert h using 1
  funext q
  exact (Complex.log_im q).symm

theorem contMDiffAt_circleRelativeAngle (z : Circle) :
    ContMDiffAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ ℝ) 1 (circleRelativeAngle z) z := by
  let f : Circle → Circle := fun w => z⁻¹ * w
  have hf : ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1))) 1 f := by
    exact contMDiff_mul_left
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hcoe : ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ ℂ) 1
      (fun w : Circle => (w : ℂ)) := contMDiff_coe_sphere
  have hfc : ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ ℂ) 1
      (fun w : Circle => ((f w : Circle) : ℂ)) := hcoe.comp hf
  have hfz : ((f z : Circle) : ℂ) = 1 := by
    simp [f]
  have harg : ContMDiffAt (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ ℝ) 1 Complex.arg
      (((f z : Circle) : ℂ)) := by
    rw [hfz]
    exact contDiffAt_arg_one.contMDiffAt
  exact harg.comp z (hfc z)

theorem circle_exp_relativeAngle (z w : Circle) :
    Circle.exp (circleRelativeAngle z w) = z⁻¹ * w := by
  exact Circle.exp_arg (z⁻¹ * w)

noncomputable def circlePhase (z : Circle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) :
      Set.Ico (0 : ℝ) (0 + 1)).1

theorem circlePhase_mem_Ico (z : Circle) : circlePhase z ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [circlePhase, zero_add] using
    (AddCircle.equivIco (1 : ℝ) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)).2

theorem coe_circlePhase (z : Circle) :
    ((circlePhase z : ℝ) : AddCircle (1 : ℝ)) =
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z := by
  exact AddCircle.coe_equivIco

theorem circle_inverse_eq_phase_add_relative (z w : Circle) :
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w =
      ((circlePhase z + circleRelativeAngle z w / (2 * Real.pi) : ℝ) :
        AddCircle (1 : ℝ)) := by
  apply (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
  rw [(AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply]
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  have hz : Circle.exp (2 * Real.pi * circlePhase z) = z := by
    calc
      Circle.exp (2 * Real.pi * circlePhase z) =
          AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
            ((circlePhase z : ℝ) : AddCircle (1 : ℝ)) := by
              rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
              congr 1
              ring
      _ = z := by rw [coe_circlePhase, Homeomorph.apply_symm_apply]
  rw [show 2 * Real.pi / (1 : ℝ) *
      (circlePhase z + circleRelativeAngle z w / (2 * Real.pi)) =
      2 * Real.pi * circlePhase z + circleRelativeAngle z w by
        field_simp [Real.pi_ne_zero]]
  rw [Circle.exp_add, hz,
    show Circle.exp (circleRelativeAngle z w) = z⁻¹ * w from
      Circle.exp_arg (z⁻¹ * w)]
  simp

namespace SimpleClosedCurve

variable {M : Type*} [TopologicalSpace M] [T2Space M]

theorem toCircleHomeomorph_apply_of_phase_mem (gamma : SimpleClosedCurve M)
    (w : Circle) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hphase :
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w =
        (s : AddCircle (1 : ℝ))) :
    gamma.toCircleHomeomorph w = gamma.toFun s := by
  change gamma.toAddCircleHomeomorph
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w) = _
  rw [hphase]
  change gamma.toAddCircleMap (s : AddCircle (1 : ℝ)) = _
  exact AddCircle.liftIco_zero_coe_apply hs

end SimpleClosedCurve

namespace C1FlatPath

variable
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x : M}

/-- One-period lift near the seam, taking the final branch on nonpositive angles and the
initial branch on positive angles. -/
def seamLift (p : Path x x) (t : ℝ) : M :=
  if t ≤ 0 then p.extend (1 + t / (2 * Real.pi))
  else p.extend (t / (2 * Real.pi))

theorem contMDiff_seamLift {p : Path x x} (hp : C1FlatPath I p) :
    ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 (seamLift p) := by
  let l : ℝ → ℝ := fun t => 1 + t / (2 * Real.pi)
  let r : ℝ → ℝ := fun t => t / (2 * Real.pi)
  let f : ℝ → M := p.extend ∘ l
  let g : ℝ → M := p.extend ∘ r
  have hl : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) 1 l := by
    rw [contMDiff_iff_contDiff]
    dsimp only [l]
    fun_prop
  have hr : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) 1 r := by
    rw [contMDiff_iff_contDiff]
    dsimp only [r]
    fun_prop
  have hf : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 f :=
    hp.contMDiff_extend.comp hl
  have hg : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 g :=
    hp.contMDiff_extend.comp hr
  have hpCoord (t : ℝ) : ContDiffAt ℝ 1
      (extChartAt I (p.extend t) ∘ p.extend) t := by
    exact (((contMDiffAt_extChartAt (I := I) (x := p.extend t)).comp t
      (hp.contMDiff_extend t))).contDiffAt
  have hFZero : fderiv ℝ (extChartAt I (f 0) ∘ f) 0 = 0 := by
    rw [show (extChartAt I (f 0) ∘ f) =
        (extChartAt I (p.extend 1) ∘ p.extend) ∘ l by
      funext t
      simp only [Function.comp_apply, f, l, zero_div, add_zero]]
    rw [fderiv_comp 0 (by
        convert (hpCoord 1).differentiableAt_one using 1
        norm_num [l])
      ((hl 0).contDiffAt.differentiableAt_one)]
    rw [show l 0 = 1 by norm_num [l], hp.fderiv_one,
      ContinuousLinearMap.zero_comp]
  have hGZero : fderiv ℝ (extChartAt I (g 0) ∘ g) 0 = 0 := by
    rw [show (extChartAt I (g 0) ∘ g) =
        (extChartAt I (p.extend 0) ∘ p.extend) ∘ r by
      funext t
      simp only [Function.comp_apply, g, r, zero_div]]
    rw [fderiv_comp 0 (by
        convert (hpCoord 0).differentiableAt_one using 1
        norm_num [r])
      ((hr 0).contDiffAt.differentiableAt_one)]
    rw [show r 0 = 0 by norm_num [r], hp.fderiv_zero,
      ContinuousLinearMap.zero_comp]
  have hvalue : f 0 = g 0 := by
    simp [f, g, l, r]
  have hderiv :
      fderiv ℝ (extChartAt I (f 0) ∘ f) 0 =
        fderiv ℝ (extChartAt I (f 0) ∘ g) 0 := by
    rw [hFZero]
    rw [hvalue, hGZero]
  have hpiece := contMDiff_one_if_le hf hg hvalue hderiv
  exact hpiece.congr fun t => by
    rfl

end C1FlatPath

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

namespace BoundaryComponentType

variable (K : AmbientC1CompactSurface X)
  (c : ConnectedComponents (frontier K.carrier))

local instance boundaryChartedSpaceC1Scratch :
    ChartedSpace ℝ (frontier K.carrier) := K.chartedSpaceBoundaryC1

local instance boundaryComponentIsManifoldOneScratch :
    IsManifold (modelWithCornersSelf ℝ ℝ) 1 (K.BoundaryComponentType c) :=
  K.isManifold_one_boundaryComponentC1 c

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] in
/-- The frontier inclusion is C¹ for the atlas cut out by the stored ambient half-plane
charts. -/
theorem contMDiff_boundaryInclusion :
    ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℂ) 1
      (fun q : frontier K.carrier => q.1) := by
  let _ : IsManifold (modelWithCornersSelf ℝ ℝ) 1
      (frontier K.carrier) := K.isManifold_one_boundaryC1
  let _ : IsManifold (modelWithCornersSelf ℝ ℂ) 1 X :=
    complex_c1_manifold_is_real_c1
  intro p
  let e := K.boundaryC1Chart p
  let chart := K.boundaryRealC1Chart p
  let line : ℝ → ℝ × ℝ := fun t => (0, t)
  let localMap : frontier K.carrier → X := fun q =>
    e.toOpenPartialHomeomorph.symm (line (chart q))
  have hpChartSource : p ∈ chart.source := K.mem_boundaryRealC1Chart_source p
  have hchart : ContMDiffAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) 1 chart p :=
    (contMDiffOn_chart p hpChartSource).contMDiffAt
      (chart.open_source.mem_nhds hpChartSource)
  have hline : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) 1 line := by
    rw [contMDiff_iff_contDiff]
    dsimp only [line]
    fun_prop
  have hlineChart : ContMDiffAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) 1
      (line ∘ chart) p := (hline (chart p)).comp p hchart
  have hlineTarget : line (chart p) ∈ e.toOpenPartialHomeomorph.target := by
    change (0, K.boundaryRealC1Chart p p) ∈
      (K.boundaryC1Chart p).toOpenPartialHomeomorph.target
    exact (K.mem_boundaryRealC1Chart_target_iff p
      (K.boundaryRealC1Chart p p)).mp
        ((K.boundaryRealC1Chart p).map_source hpChartSource)
  have hinv : ContMDiffAt (modelWithCornersSelf ℝ (ℝ × ℝ))
      (modelWithCornersSelf ℝ ℂ) 1 e.toOpenPartialHomeomorph.symm
      (line (chart p)) :=
    (e.contMDiffOn_invFun (line (chart p)) hlineTarget).contMDiffAt
      (e.toOpenPartialHomeomorph.open_target.mem_nhds hlineTarget)
  have hlocal : ContMDiffAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℂ) 1 localMap p := by
    exact hinv.comp p hlineChart
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [chart.open_source.mem_nhds hpChartSource] with q hq
  have hqAmbient := (K.mem_boundaryRealC1Chart_source_iff p q).mp hq
  have hqLine : e.toOpenPartialHomeomorph q.1 ∈ coordinateBoundaryLine := by
    rw [← frontier_coordinateHalfPlane]
    exact ((K.boundaryC1Chart_isImage p).frontier.apply_mem_iff hqAmbient).mpr q.2
  have hsecond := K.boundaryRealC1Chart_apply p q hq
  change q.1 = e.toOpenPartialHomeomorph.symm (0, chart q)
  rw [show (0, chart q) = e.toOpenPartialHomeomorph q.1 by
    apply Prod.ext
    · exact hqLine.symm
    · exact hsecond]
  exact (e.toOpenPartialHomeomorph.left_inv hqAmbient).symm

omit [T2Space X] [ConnectedSpace X] [SecondCountableTopology X] in
/-- Inclusion of a selected component into the ambient realified surface is C¹. -/
theorem contMDiff_boundaryComponentInclusion :
    ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℂ) 1
      (K.boundaryComponentInclusion c) := by
  let _ : IsManifold (modelWithCornersSelf ℝ ℝ) 1
      (frontier K.carrier) := K.isManifold_one_boundaryC1
  have hsub : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℝ) 1
      (Subtype.val : K.BoundaryComponentType c → frontier K.carrier) :=
    contMDiff_subtype_val
  have hamb : ContMDiff (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ ℂ) 1
      (fun q : frontier K.carrier => q.1) := contMDiff_boundaryInclusion (K := K)
  exact (hamb.comp hsub).congr fun _ => rfl

/-- The cyclic edge traversal with its proved endpoint equality installed in the dependent
endpoint type. -/
noncomputable def boundaryComponentCycleLoop :
    Path (orientedArcEdgeCycleVertex K c (baseOrientedArcEdge K c) 0)
      (orientedArcEdgeCycleVertex K c (baseOrientedArcEdge K c) 0) :=
  (orientedArcEdgeCyclePath K c (baseOrientedArcEdge K c)).cast rfl
    (orientedArcEdgeCycleVertex_last_eq_zero K c
      (baseOrientedArcEdge K c)).symm

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem boundaryComponentCycleLoop_extend_eq :
    (boundaryComponentCycleLoop K c).extend =
      (orientedArcEdgeCyclePath K c (baseOrientedArcEdge K c)).extend := by
  exact Path.extend_cast _ _ _

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem c1FlatPath_boundaryComponentCycleLoop :
    C1FlatPath (modelWithCornersSelf ℝ ℝ)
      (boundaryComponentCycleLoop K c) := by
  exact (c1FlatPath_orientedArcEdgeCyclePath K c (baseOrientedArcEdge K c)).cast
    rfl (orientedArcEdgeCycleVertex_last_eq_zero K c
      (baseOrientedArcEdge K c)).symm

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem boundaryComponentSimpleClosedCurve_toFun_eq_loopExtend (t : ℝ) :
    (boundaryComponentSimpleClosedCurve K c).toFun t =
      (boundaryComponentCycleLoop K c).extend t := by
  rw [boundaryComponentCycleLoop_extend_eq]
  rfl

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
theorem boundaryComponentCircleHomeomorph_apply_of_phase_mem
    (w : Circle) (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (hphase :
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w =
        (s : AddCircle (1 : ℝ))) :
    boundaryComponentCircleHomeomorph K c w =
      (boundaryComponentCycleLoop K c).extend s := by
  rw [boundaryComponentCircleHomeomorph]
  rw [SimpleClosedCurve.toCircleHomeomorph_apply_of_phase_mem
    (boundaryComponentSimpleClosedCurve K c) w s hs hphase]
  exact boundaryComponentSimpleClosedCurve_toFun_eq_loopExtend K c s

omit [ConnectedSpace X] [SecondCountableTopology X] [IsManifold mℂ 1 X] in
/-- The explicit topological circle classification respects the order-one boundary atlas. -/
theorem contMDiff_boundaryComponentCircleHomeomorph :
    ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ ℝ) 1
      (boundaryComponentCircleHomeomorph K c) := by
  intro z
  let p := boundaryComponentCycleLoop K c
  have hp : C1FlatPath (modelWithCornersSelf ℝ ℝ) p :=
    c1FlatPath_boundaryComponentCycleLoop K c
  have hangle : ContMDiffAt
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ ℝ) 1 (circleRelativeAngle z) z :=
    contMDiffAt_circleRelativeAngle z
  have hangleSelf : circleRelativeAngle z z = 0 := by
    simp [circleRelativeAngle]
  by_cases hphaseZero : circlePhase z = 0
  · let seam : ℝ → K.BoundaryComponentType c := C1FlatPath.seamLift p
    have hseam : ContMDiff (modelWithCornersSelf ℝ ℝ)
        (modelWithCornersSelf ℝ ℝ) 1 seam :=
      hp.contMDiff_seamLift
    have hcomp : ContMDiffAt
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
        (modelWithCornersSelf ℝ ℝ) 1
        (seam ∘ circleRelativeAngle z) z :=
      (hseam (circleRelativeAngle z z)).comp z hangle
    apply hcomp.congr_of_eventuallyEq
    have hangleContinuous : ContinuousAt (circleRelativeAngle z) z :=
      hangle.continuousAt
    have hangleNear : ∀ᶠ w in nhds z,
        circleRelativeAngle z w ∈
          Set.Ioo (-(2 * Real.pi)) (2 * Real.pi) := by
      apply hangleContinuous
      apply isOpen_Ioo.mem_nhds
      rw [hangleSelf]
      constructor <;> nlinarith [Real.pi_pos]
    filter_upwards [hangleNear] with w hw
    let t := circleRelativeAngle z w
    have hdenom : 0 < 2 * Real.pi := by positivity
    have hbase :
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w =
          ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
      simpa only [hphaseZero, zero_add, t] using
        circle_inverse_eq_phase_add_relative z w
    by_cases ht : t ≤ 0
    · rcases lt_or_eq_of_le ht with htneg | htzero
      · have hratioLower : -1 < t / (2 * Real.pi) := by
          have h := (div_lt_div_iff_of_pos_right hdenom).2 hw.1
          simpa [hdenom.ne'] using h
        have hratioUpper : t / (2 * Real.pi) < 0 :=
          div_neg_of_neg_of_pos htneg hdenom
        have hs : 1 + t / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) 1 := by
          constructor <;> linarith
        have hadd :
            ((1 + t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) =
              ((t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
          rw [add_comm]
          exact AddCircle.coe_add_period (p := (1 : ℝ)) (t / (2 * Real.pi))
        have hphase :
            (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w =
              ((1 + t / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) :=
          hbase.trans hadd.symm
        rw [boundaryComponentCircleHomeomorph_apply_of_phase_mem K c w
          (1 + t / (2 * Real.pi)) hs hphase]
        simp only [Function.comp_apply, seam, C1FlatPath.seamLift, if_pos ht, t]
        rfl
      · have hangleW : circleRelativeAngle z w = 0 := by
          exact htzero
        rw [htzero] at hbase
        change boundaryComponentCircleHomeomorph K c w =
          seam (circleRelativeAngle z w)
        rw [hangleW]
        have hzeroMem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨le_rfl, zero_lt_one⟩
        have hphase :
            (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm w =
              ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          simpa using hbase
        rw [boundaryComponentCircleHomeomorph_apply_of_phase_mem K c w 0
          hzeroMem hphase]
        simp only [seam, C1FlatPath.seamLift, if_pos le_rfl,
          zero_div, add_zero]
        exact p.extend_zero.trans p.extend_one.symm
    · have htpos : 0 < t := lt_of_not_ge ht
      have hratioNonneg : 0 ≤ t / (2 * Real.pi) :=
        (div_pos htpos hdenom).le
      have hratioUpper : t / (2 * Real.pi) < 1 := by
        have h := (div_lt_div_iff_of_pos_right hdenom).2 hw.2
        simpa [hdenom.ne'] using h
      have hs : t / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨hratioNonneg, hratioUpper⟩
      rw [boundaryComponentCircleHomeomorph_apply_of_phase_mem K c w
        (t / (2 * Real.pi)) hs hbase]
      simp only [Function.comp_apply, seam, C1FlatPath.seamLift, if_neg ht, t]
      rfl
  · let s : Circle → ℝ := fun w =>
      circlePhase z + circleRelativeAngle z w / (2 * Real.pi)
    have hsmooth : ContMDiffAt
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
        (modelWithCornersSelf ℝ ℝ) 1 s z := by
      dsimp only [s]
      exact contMDiffAt_const.add (hangle.div_const (2 * Real.pi))
    have hsAt : s z ∈ Set.Ioo (0 : ℝ) 1 := by
      have hphase := circlePhase_mem_Ico z
      dsimp only [s]
      rw [hangleSelf, zero_div, add_zero]
      exact ⟨lt_of_le_of_ne hphase.1 (Ne.symm hphaseZero), hphase.2⟩
    have hsNear : ∀ᶠ w in nhds z, s w ∈ Set.Ioo (0 : ℝ) 1 := by
      exact hsmooth.continuousAt (isOpen_Ioo.mem_nhds hsAt)
    have hcomp : ContMDiffAt
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
        (modelWithCornersSelf ℝ ℝ) 1 (p.extend ∘ s) z :=
      (hp.contMDiff_extend (s z)).comp z hsmooth
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hsNear] with w hw
    exact boundaryComponentCircleHomeomorph_apply_of_phase_mem K c w (s w)
      ⟨hw.1.le, hw.2⟩ (by
        exact circle_inverse_eq_phase_add_relative z w)

omit [ConnectedSpace X] [SecondCountableTopology X] in
/-- The explicit circle parametrization is C¹ as an ambient map into the realification of the
Riemann surface. -/
theorem contMDiff_boundaryComponentCircleParametrization :
    ContMDiff
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
      (modelWithCornersSelf ℝ ℂ) 1
      (boundaryComponentCircleParametrization K c) := by
  exact ((contMDiff_boundaryComponentInclusion K c).comp
    (contMDiff_boundaryComponentCircleHomeomorph K c)).congr fun _ => rfl

/-- The reusable classification package for one compact C¹ frontier component. -/
structure BoundaryComponentCircleData where
  homeomorph : Circle ≃ₜ K.BoundaryComponentType c
  homeomorph_eq : homeomorph = boundaryComponentCircleHomeomorph K c
  contMDiff_homeomorph : ContMDiff
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
    (modelWithCornersSelf ℝ ℝ) 1 homeomorph
  contMDiff_ambient : ContMDiff
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 1)))
    (modelWithCornersSelf ℝ ℂ) 1
    (K.boundaryComponentInclusion c ∘ homeomorph)
  ambient_isEmbedding : IsEmbedding
    (K.boundaryComponentInclusion c ∘ homeomorph)

/-- Canonical circle data obtained from the finite cyclic boundary atlas. -/
noncomputable def boundaryComponentCircleData :
    BoundaryComponentCircleData K c where
  homeomorph := boundaryComponentCircleHomeomorph K c
  homeomorph_eq := rfl
  contMDiff_homeomorph := contMDiff_boundaryComponentCircleHomeomorph K c
  contMDiff_ambient := contMDiff_boundaryComponentCircleParametrization K c
  ambient_isEmbedding := boundaryComponentCircleParametrization_isEmbedding K c

end BoundaryComponentType

end AmbientC1CompactSurface

end

end Submission
