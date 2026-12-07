import Submission.Obl.Configuration__poweredAngularComparison.Extension

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev FaceCylinder (P : Type*) := (ℝ × P) × E

def liftShape (g : P → Shape) (m : P × E) : Model := (g m.1,m.2)
def liftCylinder (g : P → Shape) (z : FaceCylinder P) : Cylinder := ((z.1.1,g z.1.2),z.2)
def dropClock (z : FaceCylinder P) : P × E := (z.1.2,z.2)
def faceClock (z : FaceCylinder P) : ℝ := z.1.1
def addClock (a : ℝ) (m : P × E) : FaceCylinder P := ((a,m.1),m.2)

theorem smooth_liftShape {g : P → Shape} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (liftShape g) :=
  (hg.comp contDiff_fst).prodMk contDiff_snd
theorem smooth_liftCylinder {g : P → Shape} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (liftCylinder g) :=
  ((contDiff_fst.comp contDiff_fst).prodMk (hg.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd
theorem smooth_dropClock : ContDiff ℝ ∞ (dropClock (P := P)) := by unfold dropClock; fun_prop
theorem smooth_faceClock : ContDiff ℝ ∞ (faceClock (P := P)) := by unfold faceClock; fun_prop
theorem smooth_addClock (a : ℝ) : ContDiff ℝ ∞ (addClock (P := P) a) := by unfold addClock; fun_prop

/-- A collision or a parameter side in the model coordinates. Both endpoint
forms and both geometric directions are tested in tangential coordinates. -/
structure AngularFace (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] {p : SmoothLoop}
    (G : DirectionMap p) (w : Propagator p) where
  domain : Set P
  unique : UniqueDiffOn ℝ domain
  shape : P → Shape
  smooth : ContDiff ℝ ∞ shape
  admissible : ∀ y ∈ domain, valid (shape y)
  dir : P × E → E
  regular : ∀ m : P × E, m.1 ∈ domain → ContDiffAt ℝ ∞ dir m ∧ dir m ≠ 0
  angular : ∀ m : P × E, m.1 ∈ domain →
    pull (liftShape shape) (modelAngular G) m = pull dir (powerAngular G.degree) m
  propagator : ∀ m : P × E, m.1 ∈ domain →
    pull (liftShape shape) (modelPropagator w) m = pull dir normalizedAngular m
  local_values : ∀ m : P × E, m.1 ∈ domain →
    NormedSpace.normalize (localVector p (liftShape shape m)) = NormedSpace.normalize (dir m)
  exterior_values : (∀ y ∈ domain, (shape y).2.1 < 5) ∨ (∀ m : P × E, m.1 ∈ domain →
    NormedSpace.normalize (exteriorVector p (liftShape shape m)) = NormedSpace.normalize (dir m))

variable {p : SmoothLoop} {G : DirectionMap p} {w : Propagator p} (F : AngularFace P G w)

private theorem reference_face {z : FaceCylinder P} (hz : z.1.2 ∈ F.domain) :
    pull (liftCylinder F.shape) (reference G) z = directionForm G.degree faceClock (F.dir ∘ dropClock) z := by
  let f := liftCylinder F.shape
  let g := liftShape F.shape
  let c := F.dir ∘ dropClock
  let v := localVector p ∘ forgetTime ∘ f
  let e := exteriorVector p ∘ forgetTime ∘ f
  let s := midTime ∘ f
  let B := ((univ : Set ℝ) ×ˢ F.domain) ×ˢ (univ : Set E)
  have hB : z ∈ B := ⟨⟨trivial,hz⟩,trivial⟩
  have hU := ((uniqueDiffOn_univ.prod F.unique).prod uniqueDiffOn_univ) z hB
  have hf := (smooth_liftCylinder F.smooth).contDiffAt (x := z)
  have hg := smooth_liftShape F.smooth
  have ha := F.admissible _ hz
  have hd := F.regular (dropClock z) hz
  have hc : ContDiffAt ℝ ∞ c z := hd.1.comp z smooth_dropClock.contDiffAt
  have hv := localVector_valid p (z := forgetTime (f z)) ha
  have hsv : ContDiffAt ℝ ∞ v z := hv.1.comp z (smooth_forgetTime.contDiffAt.comp z hf)
  have hs : ContDiffAt ℝ ∞ s z := smooth_midTime.contDiffAt.comp z hf
  have hl : (NormedSpace.normalize ∘ v) =ᶠ[𝓝[B] z] (NormedSpace.normalize ∘ c) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact F.local_values (dropClock y) hy.1.2
  have hloc (t : FaceCylinder P → ℝ) (ht : ContDiffAt ℝ ∞ t z) :
      directionForm G.degree t v z = directionForm G.degree t c z :=
    directionForm_congr _ hB hU ht ht hsv hc hv.2 hd.2 Filter.EventuallyEq.rfl hl
  have hchange : changeOfAngle G.degree faceClock s v e z = timeDifference G.degree faceClock (fun _ ↦ 0) c z := by
    rcases F.exterior_values with hshort | hfar
    · have h : s =ᶠ[𝓝 z] faceClock := (midTime_short (z := f z) (hshort _ hz)).comp_tendsto hf.continuousAt
      rw [changeOfAngle_short _ _ _ h]
      simp only [timeDifference,Pi.sub_apply,hloc faceClock smooth_faceClock.contDiffAt,hloc (fun _ ↦ 0) contDiffAt_const]
    · have he : (NormedSpace.normalize ∘ e) =ᶠ[𝓝[B] z] (NormedSpace.normalize ∘ c) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hfar (dropClock y) hy.1.2
      have hn : e z ≠ 0 := by
        intro hn
        have h : NormedSpace.normalize (e z) = NormedSpace.normalize (c z) := he.self_of_nhdsWithin hB
        rw [hn,normalize_zero_eq_zero] at h
        exact hd.2 ((normalize_eq_zero_iff _).mp h.symm)
      have hse : ContDiffAt ℝ ∞ e z :=
        (exteriorVector_smooth p (z := forgetTime (f z)) ha.2.2).comp z (smooth_forgetTime.contDiffAt.comp z hf)
      have hE (t : FaceCylinder P → ℝ) (ht : ContDiffAt ℝ ∞ t z) :
          directionForm G.degree t e z = directionForm G.degree t c z :=
        directionForm_congr _ hB hU ht ht hse hc hn hd.2 Filter.EventuallyEq.rfl he
      simp only [changeOfAngle,timeDifference,Pi.add_apply,Pi.sub_apply,hloc s hs,hloc (fun _ ↦ 0) contDiffAt_const,
        hE s hs,hE faceClock smooth_faceClock.contDiffAt]
      abel
  have hraw : pull (forgetTime ∘ f) (modelAngular G) z = directionForm G.degree (fun _ ↦ 0) c z := by
    change pull (g ∘ dropClock) (modelAngular G) z = _
    rw [← pull_compose _ (smooth_dropClock.differentiable (by simp) z) (hg.differentiable (by simp) _)]
    change (pull g (modelAngular G) (dropClock z)).compContinuousLinearMap _ = _
    rw [show pull g (modelAngular G) (dropClock z) = _ from F.angular _ hz]
    exact (pull_compose _ (smooth_dropClock.differentiable (by simp) _) (hd.1.differentiableAt (by simp))).trans
      (directionForm_start G.degree_even hc hd.2).symm
  rw [pull_reference G (f := f) (hf.differentiableAt (by simp)) ha, hraw,
    show changeOfAngle G.degree (modelClock ∘ f) _ _ _ z = _ from hchange]
  simp only [timeDifference,Pi.sub_apply]
  abel

theorem endpointDifference_face {m : P × E} (hm : m.1 ∈ F.domain) :
    pull (liftShape F.shape) (endpointDifference G w) m = 0 := by
  let g := liftShape F.shape
  let f := liftCylinder F.shape
  have hg := (smooth_liftShape F.smooth).differentiable (by simp)
  have hf := (smooth_liftCylinder F.smooth).differentiable (by simp)
  have ht := (smooth_addClock 1 (P := P)).differentiable (by simp)
  have he : pull g (pull (modelTime 1) (reference G)) m = (G.degree : ℝ) • pull F.dir normalizedAngular m := by
    rw [pull_compose _ (hg m) ((smooth_modelTime 1).differentiable (by simp) _),
      show modelTime 1 ∘ g = f ∘ addClock 1 from rfl,← pull_compose _ (ht m) (hf _)]
    change (pull f (reference G) (addClock 1 m)).compContinuousLinearMap _ = _
    rw [reference_face F (z := addClock 1 m) hm]
    change pull (addClock 1) (directionForm G.degree faceClock (F.dir ∘ dropClock)) m = _
    obtain ⟨hs,hn⟩ := F.regular m hm
    rw [pull_directionForm (v := F.dir ∘ dropClock) _ (ht m) smooth_faceClock.contDiffAt
      (hs.comp (addClock 1 m) smooth_dropClock.contDiffAt) hn]
    exact directionForm_finish G.degree hs hn
  change pull g (fun z ↦ (G.degree : ℝ) • modelPropagator w z - pull (modelTime 1) (reference G) z) m = 0
  rw [pull_sub,pull_smul,he,show pull g (modelPropagator w) m = _ from F.propagator m hm,sub_self]

theorem cylinderForm_face {z : FaceCylinder P} (hz : z.1.2 ∈ F.domain) :
    pull (liftCylinder F.shape) (cylinderForm G w) z = directionForm G.degree faceClock (F.dir ∘ dropClock) z := by
  let f := liftCylinder F.shape
  have hf := (smooth_liftCylinder F.smooth).differentiable (by simp)
  have hc : pull f (endCorrection (correctionRadius G w) (radius_nonneg G w) (endpointDifference G w)) z = 0 := by
    apply endCorrection_zero_trace _ (hf z)
    · intro b
      exact (endpointDifference_regular G w (m := ((f z).1.2,b)) (F.admissible _ hz)).1
    · intro b hb
      let j (y : FaceCylinder P) := (y.1.2,b y)
      have hj : DifferentiableAt ℝ j z := (differentiableAt_snd.comp z differentiableAt_fst).prodMk hb
      change pull (liftShape F.shape ∘ j) _ z = 0
      rw [← pull_compose _ hj ((smooth_liftShape F.smooth).differentiable (by simp) _)]
      change (pull (liftShape F.shape) _ (j z)).compContinuousLinearMap _ = 0
      rw [endpointDifference_face F (m := j z) hz]
      ext1; rfl
  change pull f (fun y ↦ reference G y + _) z = _
  rw [pull_add,hc,add_zero]
  exact reference_face F hz

end
end Submission.Obl.Configuration__poweredAngularComparison
