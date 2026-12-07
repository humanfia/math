import Submission.Obl.Configuration__poweredAngularComparison.Sides
import Submission.Obl.Configuration__existsClutchingPropagator

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter Topology NormedSpace
open scoped ContDiff

noncomputable section

def modelSwap (m : Model) : Model := ((m.1.1,m.1.2.1,-m.1.2.2),(modelPair m).2.2)
def withClock (a : ℝ) (m : Model) : Cylinder := ((a,m.1),m.2)
def cylinderSwap (z : Cylinder) : Cylinder := withClock (modelClock z) (modelSwap (forgetTime z))

theorem smooth_modelSwap {m : Model} (hu : m.1.2.2 ≠ 0) : ContDiffAt ℝ ∞ modelSwap m := by
  have h : ContDiff ℝ ∞ (fun m : Model ↦ (m.1.1,m.1.2.1,-m.1.2.2)) := by fun_prop
  exact h.contDiffAt.prodMk (smooth_modelPair hu).snd.snd

theorem smooth_cylinderSwap {z : Cylinder} (hu : z.1.2.2.2 ≠ 0) : ContDiffAt ℝ ∞ cylinderSwap z := by
  have h : ContDiff ℝ ∞ (fun v : ℝ × Model ↦ withClock v.1 v.2) := by unfold withClock; fun_prop
  exact h.contDiffAt.comp (f := fun y ↦ (modelClock y,modelSwap (forgetTime y))) z
    (smooth_modelClock.contDiffAt.prodMk ((smooth_modelSwap (m := forgetTime z) hu).comp z smooth_forgetTime.contDiffAt))

theorem valid_modelSwap {m : Model} (hm : valid m.1) : valid (modelSwap m).1 :=
  ⟨hm.1,hm.2.1,neg_ne_zero.mpr hm.2.2⟩

theorem modelPair_swap : modelPair ∘ modelSwap = exchange ∘ modelPair := by
  funext m
  simp [modelPair,modelSwap,exchange,normalize_neg]

theorem modelSwap_twice : modelSwap ∘ modelSwap = id := by
  funext m
  simp [modelSwap,modelPair,normalize_neg]

theorem cylinderSwap_twice : cylinderSwap ∘ cylinderSwap = id := by
  funext z
  change withClock (modelClock z) ((modelSwap ∘ modelSwap) (forgetTime z)) = z
  rw [modelSwap_twice]
  rfl

variable {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p)

def symmetricForm (z : Cylinder) := (1/2 : ℝ) •
  (cylinderForm G w z + pull cylinderSwap (cylinderForm G w) z)

private theorem half_double {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) :
    (1/2 : ℝ) • (v+v) = v := by rw [← two_smul ℝ v,smul_smul]; norm_num

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pull_symmetricForm {f : X → Cylinder} {x : X} (hf : DifferentiableAt ℝ f x)
    (hu : (f x).1.2.2.2 ≠ 0) :
    pull f (symmetricForm G w) x = (1/2 : ℝ) •
      (pull f (cylinderForm G w) x + pull (cylinderSwap ∘ f) (cylinderForm G w) x) := by
  unfold symmetricForm
  rw [pull_smul,pull_add,pull_compose _ hf ((smooth_cylinderSwap hu).differentiableAt (by simp))]

theorem symmetricForm_regular {z : Cylinder} (hz : valid z.1.2) :
    ContDiffAt ℝ ∞ (symmetricForm G w) z ∧ extDeriv (symmetricForm G w) z = 0 := by
  have h := cylinderForm_regular G w (z := z) hz
  have k := cylinderForm_regular G w (z := cylinderSwap z) (valid_modelSwap (m := forgetTime z) hz)
  have hf := smooth_cylinderSwap (z := z) hz.2.2
  have hk := smoothAt_pull k.1 hf
  have hdk := closed_pull hf k.1 k.2
  refine ⟨(h.1.add hk).const_smul _,?_⟩
  change extDeriv ((1/2 : ℝ) • (cylinderForm G w + pull cylinderSwap (cylinderForm G w))) z = 0
  rw [extDeriv_smul,extDeriv_add
    (h.1.differentiableAt (by simp)) (hk.differentiableAt (by simp)),h.2,hdk,add_zero,smul_zero]

theorem symmetricForm_swap {z : Cylinder} (hz : valid z.1.2) :
    pull cylinderSwap (symmetricForm G w) z = symmetricForm G w z := by
  rw [pull_symmetricForm G w ((smooth_cylinderSwap hz.2.2).differentiableAt (by simp))
    (neg_ne_zero.mpr hz.2.2),cylinderSwap_twice,pull_id,add_comm]
  rfl

private theorem swap_endForm (η : ThreeForm PolarChart) {m : Model} (hm : valid m.1) (hr : 0 < m.1.2.1)
    (h : pull exchange (interior η) (modelPair m) = interior η (modelPair m)) :
    pull modelSwap (pull modelPolar η) m = pull modelPolar η m := by
  have hf := (smooth_modelSwap hm.2.2).differentiableAt (by simp)
  have hg := (smooth_modelPair hm.2.2).differentiableAt (by simp)
  rw [pull_eq_of_value modelSwap (modelPolar_interior η (z := modelSwap m) (neg_ne_zero.mpr hm.2.2) hr),
    pull_compose _ hf ((smooth_modelPair (z := modelSwap m) (neg_ne_zero.mpr hm.2.2)).differentiableAt (by simp)),
    modelPair_swap,← pull_compose _ hg (smooth_exchange.differentiable (by simp) _),
    pull_eq_of_value modelPair h,modelPolar_interior η hm.2.2 hr]

private theorem symmetric_end {m : Model} (hm : valid m.1) (a : ℝ) (η : ThreeForm Model)
    (he : ∀ n : Model, valid n.1 → pull (modelTime a) (cylinderForm G w) n = η n)
    (hs : pull modelSwap η m = η m) : pull (modelTime a) (symmetricForm G w) m = η m := by
  rw [pull_symmetricForm G w ((smooth_modelTime a).differentiable (by simp) _) hm.2.2,
    he _ hm,show cylinderSwap ∘ modelTime a = modelTime a ∘ modelSwap from rfl,
    ← pull_compose _ ((smooth_modelSwap hm.2.2).differentiableAt (by simp)) ((smooth_modelTime a).differentiable (by simp) _),
    pull_eq_of_value modelSwap (he _ (valid_modelSwap hm)),hs,half_double]

theorem symmetricForm_start {m : Model} (hm : valid m.1) (hr : 0 < m.1.2.1) :
    pull (modelTime 0) (symmetricForm G w) m = modelAngular G m :=
  symmetric_end G w hm _ _ (fun _ h ↦ cylinderForm_start G w h)
    (swap_endForm _ hm hr (symmetric_angularPullback G hm.1 (modelPair_distinct hm.2.2 hr)))

theorem symmetricForm_finish {m : Model} (hm : valid m.1) (hr : 0 < m.1.2.1) :
    pull (modelTime 1) (symmetricForm G w) m = (G.degree : ℝ) • modelPropagator w m := by
  apply symmetric_end G w hm 1 (fun n ↦ (G.degree : ℝ) • modelPropagator w n)
    (fun _ h ↦ cylinderForm_finish G w h)
  rw [pull_smul]
  exact congrArg ((G.degree : ℝ) • ·) (swap_endForm w.form hm hr (w.symmetric _ hm.1 (modelPair_distinct hm.2.2 hr)))

theorem pairBound_swap (m : Model) : pairBound (modelSwap m) = pairBound m := by
  change max ‖((modelPair ∘ modelSwap) m).2.1‖ ‖((modelPair ∘ modelSwap) m).2.2‖ = _
  rw [modelPair_swap,max_comm]
  rfl

theorem exteriorVector_swap (p : SmoothLoop) (m : Model) : exteriorVector p (modelSwap m) = -exteriorVector p m := by
  change exteriorDifference p ((modelPair ∘ modelSwap) m) = _
  rw [modelPair_swap]
  exact (neg_sub _ _).symm

theorem symmetricForm_exterior : ∃ R > (20 : ℝ), ∀ z : Cylinder, valid z.1.2 → 0 < z.1.2.2.1 →
    R < pairBound (forgetTime z) →
    symmetricForm G w z = directionForm G.degree modelClock (exteriorVector p ∘ forgetTime) z := by
  obtain ⟨R,hR,H⟩ := cylinderForm_exterior G w
  refine ⟨R,hR,?_⟩
  intro z hz hr hfar
  have hs := valid_modelSwap (m := forgetTime z) hz
  have he : R < pairBound (forgetTime (cylinderSwap z)) := (pairBound_swap (forgetTime z)) ▸ hfar
  have hk := (exteriorVector_smooth p (z := forgetTime (cylinderSwap z)) hs.2.2).comp (cylinderSwap z)
    smooth_forgetTime.contDiffAt
  have hn := exteriorVector_ne p (m := forgetTime (cylinderSwap z)) hs hr (hR.trans he)
  rw [symmetricForm,H _ hz hr hfar,pull_eq_of_value cylinderSwap (H _ hs hr he),
    pull_directionForm _ ((smooth_cylinderSwap hz.2.2).differentiableAt (by simp)) smooth_modelClock.contDiffAt hk hn,
    show (exteriorVector p ∘ forgetTime) ∘ cylinderSwap = (fun y ↦ -(exteriorVector p ∘ forgetTime) y) from
      funext fun y ↦ exteriorVector_swap p (forgetTime y),show modelClock ∘ cylinderSwap = modelClock from rfl,
    directionForm_neg,half_double]

end
end Submission.Obl.Configuration__poweredAngularComparison
