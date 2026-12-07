import Submission.Obl.Surgery__localizedTetrahedronTori.MarkedPairSlice
import Submission.Obl.Surgery__localizedTetrahedronTori.ControlledMarking
import Submission.Obl.Surgery__localizedTetrahedronTori.PairMapPolar

/-! Mark the full collision frame of each physical four-site map at
the distinguished fiber. The derivatives of the controls cancel in the
relative chord. The two residual stationary neighborhoods are disjoint at
the endpoint, so their pointwise product gives the actual frame. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.MarkedPairFrame

open PhysicalSurgerySystem PhysicalKernels PairChoice MarkedPairSlice
open Submission.Lib TetrahedronIntegral FramedTorusCharts Set Filter Topology
open scoped Manifold ContDiff
noncomputable section

variable {S : PhysicalSurgerySystem.System} (F : Selection S)

private def family (S : PhysicalSurgerySystem.System) (j enabled : Bool) (w : ℝ × ℝ) : E → E :=
  if enabled then member S j w else id

private theorem smooth_family (j enabled : Bool) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E ↦ family S j enabled z.1 z.2) := by
  cases enabled
  · exact contDiff_snd
  · exact smooth_member S j

private theorem single_eq (j enabled : Bool) (x y : E) :
    single F j enabled x y = family S j enabled (MarkedPairSlice.flags F j x y) x := by
  cases enabled <;> rfl

def field (j enabled : Bool) (x : E) : Mat :=
  fderiv ℝ (family S j enabled (MarkedPairSlice.flags F j x x)) x

private theorem normal_of_single {H : PairChart → E × E} (hH : ContDiff ℝ ∞ H)
    (j enabled : Bool) (x : E) (he : ∀ᶠ y in 𝓝 x, H (0,x,y) =
      (single F j enabled x y,single F j enabled y x)) :
    PairMapPolar.normal H (0,x) = field F j enabled x := by
  let f (z : (ℝ × ℝ) × E) := family S j enabled z.1 z.2
  let c (y : E) := MarkedPairSlice.flags F j x y
  apply PairMapPolar.normal_common hH 0 x (f := f) (c := c)
    ((smooth_family j enabled).differentiable (by simp) _)
    (((smooth_flags F j).comp (f := fun y : E ↦ (x,y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)
  filter_upwards [he] with y hy
  rw [hy,single_eq,single_eq,flags_swap F j x y]

theorem physical {j a b : Bool} {x : E} (hx : x ∉ large S (!j)) :
    PairMapPolar.normal (F.physicalPair a b) (0,x) = field F j (bit j a b) x := by
  apply normal_of_single F (F.smooth_physicalPair a b) j _ x
  have ho := (compact_enlarged S (site (!j)) (color (!j))).isClosed.isOpen_compl.mem_nhds hx
  filter_upwards [ho] with y hy
  change (F.output a b (0,x,y),F.output a b (0,y,x)) = _
  exact Prod.ext (MarkedPairSlice.output F j a b (x := x) (y := y) hx hy)
    (MarkedPairSlice.output F j a b (x := y) (y := x) hy hx)

private def localPair (j enabled : Bool) (z : PairChart) :=
  (single F j enabled z.2.1 z.2.2,single F j enabled z.2.2 z.2.1)

private theorem smooth_localPair (j enabled : Bool) : ContDiff ℝ ∞ (localPair F j enabled) := by
  let w (z : PairChart) := MarkedPairSlice.flags F j z.2.1 z.2.2
  have hw : ContDiff ℝ ∞ w := (smooth_flags F j).comp (f := Prod.snd) contDiff_snd
  have h₁ := (smooth_family (S := S) j enabled).comp
    (f := fun z : PairChart ↦ (w z,z.2.1)) (hw.prodMk (contDiff_fst.comp contDiff_snd))
  have h₂ := (smooth_family (S := S) j enabled).comp
    (f := fun z : PairChart ↦ (w z,z.2.2)) (hw.prodMk (contDiff_snd.comp contDiff_snd))
  convert h₁.prodMk h₂ using 1
  funext z
  simp only [localPair,single_eq,flags_swap F j z.2.1 z.2.2]
  rfl

theorem outside (j enabled : Bool) {x : E} (hx : x ∉ large S j) :
    field F j enabled x = ContinuousLinearMap.id ℝ E := by
  let H := localPair F j enabled
  have hs : ContDiff ℝ ∞ H := smooth_localPair F j enabled
  rw [← normal_of_single F hs j enabled x (Eventually.of_forall (fun _ ↦ rfl)),PairMapPolar.normal_slice hs]
  have h : (fun y : E ↦ PairMapPolar.gap H (0,x,y)) =ᶠ[𝓝 x] fun y ↦ y-x := by
    filter_upwards [(compact_enlarged S (site j) (color j)).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact congrArg₂ (·-·) (single_outside F j enabled hy x) (single_outside F j enabled hx y)
  rw [h.fderiv_eq]
  exact ((hasFDerivAt_id x).sub_const x).fderiv

def individual (j enabled : Bool) : Marking (field F j enabled) := by
  cases enabled
  · have h (x : E) : field F j false x = ContinuousLinearMap.id ℝ E := fderiv_id
    exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ E,contDiff_const,fun _ _ _ ↦ Function.bijective_id,
      fun _ ↦ rfl,fun x ↦ (h x).symm,0,zero_lt_one,fun _ _ _ _ ↦ rfl⟩
  · let e := chart S.stationary S.moving S.disk (site j)
    let c (x : E) := MarkedPairSlice.flags F j x x
    have hc : ContDiff ℝ ∞ c := (smooth_flags F j).comp (f := fun x : E ↦ (x,x)) (contDiff_id.prodMk contDiff_id)
    have hK (x) (h : x ∈ S.staticFamily.carrier) : ‖e x‖ ≤ 1/2 := by
      apply (S.collar (site j) x _).le
      cases j <;> exact h
    have m := ControlledMarking.relativeMarking S.staticFamily e (color j).bits c hc (by norm_num) hK
    have h₀ : ControlledMarking.placed S.staticFamily e false (1,(color j).bits) = reference S j :=
      ControlledMarking.placed_one S.staticFamily e false (color j).bits.1 (color j).bits.2
    have h₁ (w : ℝ × ℝ) : ControlledMarking.placed S.staticFamily e true (1,w) =
        staticAmbient S (site j) (w.1,w.2,0) :=
      ControlledMarking.placed_one S.staticFamily e true w.1 w.2
    have he (x : E) : (ControlledMarking.relative S.staticFamily e (color j).bits (1,c x) : E → E) =
        family S j true (c x) := by
      simp only [ControlledMarking.relative,h₀,h₁,Diffeomorph.coe_trans,family,ite_true]
      rfl
    change Marking (fun x ↦ fderiv ℝ (family S j true (c x)) x)
    simpa only [he] using m

/-- The marking is for the derivative of the actual chord at the
coincident pair in the jointly smooth switched coordinates. -/
def marking (a b : Bool) :
    Marking (fun x ↦ PairMapPolar.normal (F.physicalPair a b) (0,x)) := by
  have m := ControlledMarking.comp (individual F false a) (individual F true b)
  have he (x : E) : (field F false a x).comp (field F true b x) =
      PairMapPolar.normal (F.physicalPair a b) (0,x) := by
    by_cases hx : x ∈ large S false
    · have h := Set.disjoint_left.mp (apart S false) hx
      rw [outside F true b h,ContinuousLinearMap.comp_id]
      exact (physical F (j := false) h).symm
    · rw [outside F false a hx,ContinuousLinearMap.id_comp]
      exact (physical F (j := true) hx).symm
  simpa only [he] using m

end
end Submission.Obl.Surgery__localizedTetrahedronTori.MarkedPairFrame
