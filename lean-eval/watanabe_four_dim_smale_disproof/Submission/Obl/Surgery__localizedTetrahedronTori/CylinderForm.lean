import Submission.Obl.Surgery__localizedTetrahedronTori.CylinderPotential
import Submission.Obl.Surgery__localizedTetrahedronTori.AuxiliaryTorus

/-! The corrected polar propagator on the marked cylinder, with its
collision and escaping-pair traces and the full tangential clutch law. -/
namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCylinder

open PhysicalSurgerySystem PhysicalKernels PairMapPolar
open Submission.Lib TetrahedronIntegral FramedTorusCharts Set Filter Function Topology
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Obl.Configuration__existsClutchingPropagator (pull_add pull_eq_of_value)
open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

variable {S : System} (F : Selection S) (W : Weights S) (a b : Bool)

def form := patched (pair F a b) (extDeriv (potential F W a b))

private theorem vector_ne {z : PolarChart} (hu : z.2.2.2 ≠ 0) : vector (pair F a b) z ≠ 0 :=
  vector_nonzero (smooth_pair F a b) (fun _ _ ↦ rfl) (distinct F a b) (bijective_frame F a b ..).1 hu

theorem smooth_form {z : PolarChart} (hu : z.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ (form F W a b) z :=
  smooth_patched (smooth_pair F a b) _ (vector_ne F a b hu)
    (IntervalPrimitive.smooth_d (smooth_potential F W a b).contDiffAt)

theorem interior_form {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    interior (form F W a b) z = pull (gap (pair F a b)) DiskAngular.normalizedAngular z + extDeriv (potential F W a b) z :=
  interior_patched (smooth_pair F a b) (fun _ _ ↦ rfl) (distinct F a b) _ hn

theorem closed_form {z : PairChart} (hn : z.2.1 ≠ z.2.2) : extDeriv (interior (form F W a b)) z = 0 := by
  let H := pair F a b
  let A := potential F W a b
  have h : interior (form F W a b) =ᶠ[𝓝 z] interior (angular H) + extDeriv A := by
    filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).mem_nhds hn]
      with w hw
    rw [Pi.add_apply,interior_form F W a b hw,interior_angular (smooth_pair F a b) (fun _ _ ↦ rfl) (distinct F a b) hw]
  have hs : ContDiffAt ℝ ∞ (interior (angular H)) z :=
    smooth_pullAt (smooth_coordinates hn) (smooth_angular (smooth_pair F a b)
      (vector_ne F a b (show NormedSpace.normalize (z.2.2-z.2.1) ≠ 0 from
        (NormedSpace.normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hn.symm))))
  have hA := (smooth_potential F W a b).contDiffAt (x := z)
  rw [h.extDeriv_eq,extDeriv_add (hs.differentiableAt (by simp))
    ((IntervalPrimitive.smooth_d hA).differentiableAt (by simp)),
    closed (smooth_pair F a b) (fun _ _ ↦ rfl) (distinct F a b) hn,
    extDeriv_extDeriv_apply hA (by simp),add_zero]

private theorem d_zero {A : Selection.Potential} {z : PairChart} (h : A =ᶠ[𝓝 z] 0) : extDeriv A z = 0 := by
  rw [h.extDeriv_eq]
  simp [extDeriv,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

theorem collision_form {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (form F W a b) z = pull (fun w : PairChart ↦ frame F a b (w.1,w.2.1) w.2.2)
      DiskAngular.normalizedAngular z :=
  collision_patched (smooth_pair F a b) _ hu (bijective_frame F a b ..).1 (d_zero (potential_diagonal F W a b ..))

section Traces

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem trace {f : Y → PairChart} {y : Y} (hf : ContDiffAt ℝ ∞ f y) (hn : (f y).2.1 ≠ (f y).2.2) :
    pull f (interior (form F W a b)) y = pull (gap (pair F a b) ∘ f) DiskAngular.normalizedAngular y +
      extDeriv (Prism.pull f (potential F W a b)) y := by
  have hg := (smooth_gap (H := pair F a b) (smooth_pair F a b)).differentiable (by simp) (f y)
  have h := interior_form F W a b hn
  rw [pull_eq_of_value f (β := fun w ↦ pull (gap (pair F a b)) DiskAngular.normalizedAngular w +
    extDeriv (potential F W a b) w) h,pull_add,Prism.extDeriv_pull hf (smooth_potential F W a b).contDiffAt,
    chain (hf.differentiableAt (by simp)) hg]
  rfl

end Traces

theorem symmetric_form {z : PairChart} (hn : z.2.1 ≠ z.2.2) :
    pull PairMapPolar.swap (interior (form F W a b)) z = interior (form F W a b) z := by
  have hs : ContDiff ℝ ∞ PairMapPolar.swap := contDiff_fst.prodMk
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  have he : pull (gap (pair F a b) ∘ PairMapPolar.swap) DiskAngular.normalizedAngular z =
      pull (gap (pair F a b)) DiskAngular.normalizedAngular z := by
    rw [← chain (hs.differentiable (by simp) z)
      ((smooth_gap (H := pair F a b) (smooth_pair F a b)).differentiable (by simp) _),
      ← pull_eq_of_value PairMapPolar.swap (interior_angular (smooth_pair F a b) (fun _ _ ↦ rfl)
        (distinct F a b) (z := PairMapPolar.swap z) hn.symm),
      symmetric (smooth_pair F a b) (fun _ _ ↦ rfl) (distinct F a b) (exchange F a b) hn,
      interior_angular (smooth_pair F a b) (fun _ _ ↦ rfl) (distinct F a b) hn]
  rw [trace F W a b (f := PairMapPolar.swap) hs.contDiffAt hn.symm,symmetric_potential,he,interior_form F W a b hn]

theorem seam_form {z : ℝ × E × E} (hn : z.2.1 ≠ z.2.2) :
    pull right (interior (form F W a b)) z = pull (left S a b) (interior (form F W a b)) z := by
  rw [trace F W a b smooth_right.contDiffAt hn,
    trace F W a b (smooth_left a b).contDiffAt ((clutch S a b z.1).injective.ne hn),
    seam_potential]
  apply congrArg (· + _)
  apply map_germ
  apply Eventually.of_forall
  rintro ⟨t,x,y⟩
  exact congrArg (fun v : E × E ↦ v.2-v.1) (pair_seam F a b t x y)

theorem exterior_form : ∃ R > (1:ℝ), ∀ z : PairChart, z.2.1 ≠ z.2.2 → R < max ‖z.2.1‖ ‖z.2.2‖ →
    interior (form F W a b) z = pull (FramedTorusCharts.chord (far F a b)) DiskAngular.normalizedAngular z := by
  obtain ⟨R,hR,h⟩ := exterior F a b
  obtain ⟨r,hA⟩ := potential_bounded F W a b
  refine ⟨max R r,hR.trans_le (le_max_left ..),fun z hn hz ↦ ?_⟩
  rw [interior_form F W a b hn,d_zero (hA z ((le_max_right ..).trans_lt hz)),add_zero]
  apply map_germ
  have hc : Continuous (fun w : PairChart ↦ max ‖w.2.1‖ ‖w.2.2‖) :=
    (continuous_fst.comp continuous_snd).norm.max (continuous_snd.comp continuous_snd).norm
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds ((le_max_left ..).trans_lt hz)] with w hw
  exact congrArg (fun v : E × E ↦ v.2-v.1) (h w hw)

private theorem center_shift (z : PolarChart) :
    PairMapPolar.center (z+shift _) = PairMapPolar.center z + shift _ := by
  rw [shift_eq z,shift_eq (PairMapPolar.center z)]
  rfl

private theorem differential_shift {H : PairChart → E × E} (h : Periodic H (shift (E × E)))
    (z : PolarChart) (t : ℝ) : differential H (z+shift _,t) = differential H (z,t) := by
  have hg : (fun w ↦ gap H (w+shift _)) = gap H := by
    funext w
    simp only [gap,h w]
  let p := PairMapPolar.center z
  let v := (t*z.2.2.1) • PairMapPolar.axis z.2.2.2
  have hd : fderiv ℝ (gap H) ((p+v)+shift _) = fderiv ℝ (gap H) (p+v) := by
    rw [← fderiv_comp_add_right,hg]
  have ht : (z+shift _).2 = z.2 := by rw [shift_eq]
  simp only [differential,ht,center_shift]
  change fderiv ℝ (gap H) ((p+shift _)+v) (PairMapPolar.axis z.2.2.2) =
    fderiv ℝ (gap H) (p+v) (PairMapPolar.axis z.2.2.2)
  rw [add_right_comm p (shift _) v,hd]

private theorem vector_shift {H : PairChart → E × E} (h : Periodic H (shift (E × E))) :
    Periodic (vector H) (shift (E × ℝ × E)) := by
  intro z
  unfold vector
  apply intervalIntegral.integral_congr
  exact fun t _ ↦ differential_shift h z t

private theorem periodic_angular {H : PairChart → E × E} (hp : Periodic H (shift (E × E))) :
    Periodic (angular H) (shift (E × ℝ × E)) :=
  periodic_pull (f := NormedSpace.normalize ∘ vector H) (fun z ↦ congrArg NormedSpace.normalize (vector_shift hp z)) _

theorem periodic_form (s : ℝ) (x : E) (r : ℝ) (u : E) : Periodic (fun t ↦ form F W a b ((s,t),x,r,u)) 1 := by
  let A := potential F W a b
  have dA : Periodic (extDeriv A) (shift (E × E)) := by
    intro z
    have hp : (fun w ↦ A (w+shift _)) = A := funext (potential_shift F W a b)
    simp only [extDeriv,← fderiv_comp_add_right,hp]
  have e : (fun z : PolarChart ↦ down (z+shift _)) = fun z ↦ down z + shift _ := by
    funext z
    rcases z with ⟨⟨s',t'⟩,x',r',u'⟩
    simp only [shift_eq,down]
  have hD (z : PolarChart) : fderiv ℝ down (z+shift _) = fderiv ℝ down z := by
    rw [← fderiv_comp_add_right,e,fderiv_add_const]
  have h (z : PolarChart) : form F W a b (z+shift _) = form F W a b z := by
    unfold form patched
    rw [periodic_angular (pair_shift F a b) z]
    change _ + ((extDeriv A (down (z+shift _))).compContinuousLinearMap (fderiv ℝ down (z+shift _))) = _
    rw [hD,congrFun e z,dA (down z)]
    rfl
  intro t
  simpa only [shift_eq] using h ((s,t),x,r,u)

/-- The marked torus chart obtained from one of the four physical switch choices. -/
def chart : Chart where
  clutch := clutch S a b
  periodic_clutch := periodic_clutch a b
  smooth_clutch := smooth_clutch a b
  frame := frame F a b
  smooth_frame := smooth_frame F a b
  periodic_frame := periodic_frame F a b
  frame_bijective q _ := bijective_frame F a b q
  marking := marking F a b
  frame_seam := frame_seam F a b
  far := far F a b
  smooth_far := smooth_far F a b
  periodic_far := periodic_far F a b
  far_seam := far_seam F a b
  collar := by
    obtain ⟨r,hr,h⟩ := collar F a b
    exact ⟨r,hr,fun q _ ↦ h q⟩
  form := form F W a b
  periodic_form := periodic_form F W a b
  smooth _ _ _ hu := smooth_form F W a b (fun e ↦ by simp [e] at hu)
  closed _ _ hn := closed_form F W a b hn
  symmetric _ _ hn := symmetric_form F W a b hn
  collision _ _ hu := collision_form F W a b hu
  exterior := by
    obtain ⟨R,hR,h⟩ := exterior_form F W a b
    exact ⟨R,hR,fun z _ ↦ h z⟩
  seam _ hn := seam_form F W a b hn

theorem form_wrapped : form F W a b = F.wrappedForm W a b := rfl

/-- This marked chart has exactly the unwrapped square integral, including
all components involving one or both time variables. -/
theorem chart_period : (chart F W a b).period =
    ∫ z in configurations, density (F.installed W a b) z :=
  F.wrapped_period W a b

theorem chart_chamber (U : TetrahedronTorus.Regions) (π : Equiv.Perm (Fin 4)) :
    (∫ z in TetrahedronLocalization.chamber (Selection.wrappedRegions S a b U).piece π,
      density (chart F W a b).form z) =
      ∫ z in TetrahedronLocalization.chamber U.piece π, density (F.installed W a b) z :=
  F.wrapped_labelled W a b U π


end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalCylinder
