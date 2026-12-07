import Submission.Obl.Surgery__cutTorusClutchingPeriod.SpokeBasedForm

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

open Submission.Lib TetrahedronIntegral TetrahedronTorus DiskCoordinates PolarCoordinates
open Submission.Obl.Configuration__existsClutchingPropagator
open Submission.Obl.Configuration__tetrahedronSignedAreaFormula
open Set MeasureTheory TetrahedronDegree
open scoped ContDiff Manifold

noncomputable section

variable {T : CutTorus} (D : RadialCylinder T)

def Side.insert (i : Side) (z : ℝ × E × E) : PairChart := (i.base z.1,z.2)

def Side.coordinates (i : Side) (T : CutTorus) (b : Bool) (z : ℝ × E × E) : ℝ × E × E :=
  (i.clock b z.1,fiber T z.2.1,fiber T z.2.2)

def Side.motion (i : Side) (T : CutTorus) (z : ℝ × E) := T.clutch (i.clock false z.1) (fiber T z.2)

theorem Side.smooth_insert (i : Side) : ContDiff ℝ ∞ i.insert :=
  (i.smooth_base.comp contDiff_fst).prodMk contDiff_snd

theorem Side.smooth_coordinates (i : Side) (T : CutTorus) (b : Bool) : ContDiff ℝ ∞ (i.coordinates T b) := by
  have hf := (fiber T).contMDiff.contDiff
  exact ((i.smooth_clock b).comp contDiff_fst).prodMk
    ((hf.comp (contDiff_fst.comp contDiff_snd)).prodMk (hf.comp (contDiff_snd.comp contDiff_snd)))

theorem Side.motion_mark {i : Side} (hi : i ≠ .top) (T : CutTorus) : i.motion T = Prod.snd := by
  funext z
  cases i <;> first | contradiction | exact (T.clutch 0).apply_symm_apply _

theorem side_trace (i : Side) : SideTrace (basedForm D) i.base (i.motion T) := by
  intro z _ hd
  obtain ⟨b,hv⟩ := exists_valid (i.base z.1)
  let A := i.coordinates T b
  let F := rebasedPairs T ∘ i.insert
  let L := liftBase (Y := E × E) (panel b)
  let C (w : ℝ × E × E) := T.clutch w.1 w.2.2 - T.clutch w.1 w.2.1
  have dp := (smooth_pairMap (h := id) contDiff_id (fiberChange T)).differentiable (by simp)
  have ds := i.smooth_insert.differentiable (by simp)
  have dF : Differentiable ℝ F := dp.comp ds
  have dL := (smooth_liftBase (Y := E × E) (smooth_panel b)).differentiable (by simp)
  have dA := (i.smooth_coordinates T b).differentiable (by simp)
  have dC : Differentiable ℝ C := ((T.smooth_clutch.comp (contDiff_fst.prodMk
    (contDiff_snd.comp contDiff_snd))).sub (T.smooth_clutch.comp (contDiff_fst.prodMk
    (contDiff_fst.comp contDiff_snd)))).differentiable (by simp)
  have hkey : L ∘ F = sideInsert 1 ∘ A := by
    funext w
    exact Prod.ext (i.panel_side hv w.1) rfl
  change pull i.insert (interior (basedForm D)) z = _
  rw [pull_eq_at i.insert (based_interior D (z := i.insert z) hd),
    pull_compose _ (ds _) (dp _)]
  change pull F (interior (gluedForm D)) z = _
  rw [pull_eq_at F (glued_interior D (z := F z) hv ((fiber T).injective.ne hd))]
  refine (pull_commute (interior D.form) hkey (dF _) (dL _) (dA _)
    ((smooth_sideInsert 1).differentiable (by simp) _)).trans ?_
  have he : pull (sideInsert 1) (interior D.form) (A z) = pull C DiskAngular.normalizedAngular (A z) :=
    D.rim (A z) (i.clock_mem b _) ((fiber T).injective.ne hd)
  rw [pull_eq_at A he,pull_compose _ (dA _) (dC _)]
  congr 1
  funext w
  change T.clutch (i.clock b w.1) _ - T.clutch (i.clock b w.1) _ = _
  rw [i.clutch_clock T b]
  rfl

def chartForm : ExteriorChord.ChartForm (loop D) where
  displacement := displacement D
  form := basedForm D
  smooth := fun _ _ hr hu ↦ based_smooth D hr hu
  closed := fun _ _ hd ↦ based_closed D hd
  symmetric := fun _ _ hd ↦ based_symmetric D hd
  collision := fun _ _ hu ↦ based_collision D hu
  exterior := by
    obtain ⟨R,hR,h⟩ := based_exterior D
    exact ⟨R,hR,fun z _ ↦ h z⟩
  bottom := by
    have h := side_trace D .bottom
    rw [Side.motion_mark (by decide)] at h
    exact h
  top := side_trace D .top
  left := by
    have h := side_trace D .left
    rw [Side.motion_mark (by decide)] at h
    exact h
  right := by
    have h := side_trace D .right
    rw [Side.motion_mark (by decide)] at h
    exact h
  side_shift := fun _ _ hs ↦ side_shift D hs

theorem based_density {z : Total} (hz : z ∈ configurationInterior) : density (basedForm D) z =
    (fderiv ℝ (fiberChange T).onVertices z).det * density (gluedForm D) ((fiberChange T).onVertices z) := by
  let a := fiberChange T
  have df := a.smooth_onVertices.differentiable (by simp)
  have dp := (smooth_pairMap (h := id) contDiff_id a).differentiable (by simp)
  apply density_of_edge_pullbacks
  intro i
  let e := edgeProjection i
  have de : Differentiable ℝ e := by
    have h : ContDiff ℝ ∞ (edgeProjection i) := by
      unfold edgeProjection parameter vertex
      fun_prop
    exact h.differentiable (by simp)
  have he : rebasedPairs T ∘ e = e ∘ a.onVertices := by
    funext w
    simp [e,edgeProjection,rebasedPairs,pairMap,a,parameter_onVertices,vertex_onVertices]
  have hn : (e z).2.1 ≠ (e z).2.2 := hz.2.ne (by fin_cases i <;> decide)
  exact (pull_eq_at e (based_interior D hn)).trans
    (pull_commute (interior (gluedForm D)) he (de _) (dp _) (df _) (de _))

/-- The six-edge period on the square equals its value on the capped radial cylinder. -/
theorem chart_integral : (∫ z in configurations, density (chartForm D).form z) =
    ∫ z in configurations, density D.form z := by
  let a := fiberChange T
  obtain ⟨r,hr,hf⟩ := fiber_fixed T
  have hm := open_configurationInterior.measurableSet
  have him : a.onVertices '' configurationInterior = configurationInterior := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (a.onVertices_interior z).mpr hz
    · intro w hw
      obtain ⟨z,hz⟩ := a.configurationDiffeo.surjective w
      change a.onVertices z = w at hz
      exact ⟨z,(a.onVertices_interior z).mp (hz.symm ▸ hw),hz⟩
  refine Eq.trans ?_ (glued_integral D)
  rw [setIntegral_congr_set configurations_ae_interior,setIntegral_congr_set configurations_ae_interior]
  calc
    _ = ∫ z in configurationInterior, |(fderiv ℝ a.onVertices z).det| • density (gluedForm D) (a.onVertices z) := by
      apply setIntegral_congr_fun hm
      intro z hz
      change density (basedForm D) z = |(fderiv ℝ a.onVertices z).det| • _
      rw [abs_of_pos (a.det_onVertices_pos hr (fun _ _ ↦ hf) _),smul_eq_mul]
      exact based_density D hz
    _ = ∫ z in a.onVertices '' configurationInterior, density (gluedForm D) z :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume hm (fun z _ ↦
        (a.smooth_onVertices.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
        a.configurationDiffeo.injective.injOn _).symm
    _ = _ := by rw [him]

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke
