import Submission.Lib.TetrahedronTorus
import Submission.Obl.Configuration__existsClutchingPropagator

/-! A normalized cut torus with identity clutch. Away from collisions one may
flatten its angular form on separated pairs and add a symmetric pullback of a
constant three-form. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib TetrahedronIntegral TetrahedronTorus NormedSpace Metric Filter Set
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff Topology Manifold

noncomputable section

abbrev Triple := Fin 3 → ℝ

def axis : E := EuclideanSpace.single 0 1

theorem axis_first : axis 0 = 1 := by simp [axis]

def outerBump : ContDiffBump (0 : E) := ⟨100, 101, by norm_num, by norm_num⟩

/-- The mask can only suppress a chord's transverse components when the
first coordinates of its endpoints differ. -/
def pairMask (z : PairChart) : ℝ :=
  outerBump z.2.1 * outerBump z.2.2 *
    Real.smoothTransition ((z.2.2 0 - z.2.1 0)^2 - 1)

theorem smooth_pairMask : ContDiff ℝ ∞ pairMask := by
  unfold pairMask
  have hb := outerBump.contDiff (n := ⊤)
  have ht := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

theorem pairMask_swap (z : PairChart) : pairMask (exchange z) = pairMask z := by
  simp only [pairMask, exchange, Prod.swap, mul_comm (outerBump z.2.2) (outerBump z.2.1),
    show (z.2.1 0 - z.2.2 0)^2 = (z.2.2 0 - z.2.1 0)^2 by ring]

theorem pairMask_zero_of_first {z : PairChart} (h : z.2.2 0 = z.2.1 0) : pairMask z = 0 := by
  simp [pairMask, h, Real.smoothTransition.zero_of_nonpos]

theorem pairMask_zero_far {z : PairChart} (hz : 101 < max ‖z.2.1‖ ‖z.2.2‖) : pairMask z = 0 := by
  rcases lt_max_iff.mp hz with h | h
  · simp [pairMask, outerBump.zero_of_le_dist (by simpa [outerBump] using h.le : outerBump.rOut ≤ dist z.2.1 0)]
  · simp [pairMask, outerBump.zero_of_le_dist (by simpa [outerBump] using h.le : outerBump.rOut ≤ dist z.2.2 0)]

def tilt (c : ℝ) (u : E) : E := u + c • (u 0 • axis - u)

theorem tilt_first (c : ℝ) (u : E) : tilt c u 0 = u 0 := by
  simp [tilt, axis_first, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

theorem tilt_neg (c : ℝ) (u : E) : tilt c (-u) = -tilt c u := by
  simp only [tilt, PiLp.neg_apply, neg_smul, smul_sub, smul_neg]
  abel

theorem tilt_zero (u : E) : tilt 0 u = u := by simp [tilt]

theorem tilt_one (u : E) : tilt 1 u = u 0 • axis := by simp [tilt]

def polarDirection (a : ℝ) (z : PolarChart) : E :=
  tilt (a * pairMask (polarPair z)) z.2.2.2

theorem smooth_polarDirection (a : ℝ) : ContDiff ℝ ∞ (polarDirection a) := by
  unfold polarDirection tilt
  have hm := smooth_pairMask.comp smooth_polarPair
  fun_prop

theorem polarDirection_ne (a : ℝ) {z : PolarChart} (hu : z.2.2.2 ≠ 0) :
    polarDirection a z ≠ 0 := by
  intro h
  have h₀ := congrArg (fun v : E ↦ v 0) h
  change tilt _ _ 0 = 0 at h₀
  rw [tilt_first] at h₀
  have hmask : pairMask (polarPair z) = 0 := pairMask_zero_of_first (by
    simp [polarPair, PiLp.add_apply, PiLp.smul_apply, h₀])
  simp [polarDirection, hmask, tilt_zero, hu] at h

def chord (z : PairChart) : E := z.2.2 - z.2.1

theorem smooth_chord : ContDiff ℝ ∞ chord := by unfold chord; fun_prop

def pairDirection (a : ℝ) (z : PairChart) : E :=
  tilt (a * pairMask z) (normalize (chord z))

theorem polarDirection_pairPolar (a : ℝ) : polarDirection a ∘ pairPolar = pairDirection a := by
  funext z
  simp only [Function.comp_apply, polarDirection, pairDirection,
    show polarPair (pairPolar z) = z from congrFun polarPair_pairPolar z]
  rfl

theorem smoothAt_pairDirection (a : ℝ) {z : PairChart} (h : z.2.1 ≠ z.2.2) :
    ContDiffAt ℝ ∞ (pairDirection a) z := by
  rw [← polarDirection_pairPolar]
  exact (smooth_polarDirection a).contDiffAt.comp z (smoothAt_pairPolar h)

theorem pairDirection_ne (a : ℝ) {z : PairChart} (h : z.2.1 ≠ z.2.2) :
    pairDirection a z ≠ 0 := by
  rw [← polarDirection_pairPolar]
  apply polarDirection_ne
  exact (normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr h.symm)

theorem pairDirection_exchange (a : ℝ) :
    pairDirection a ∘ exchange = fun z ↦ -pairDirection a z := by
  funext z
  simp only [Function.comp_apply, pairDirection, pairMask_swap]
  rw [show chord (exchange z) = -chord z from (neg_sub ..).symm, normalize_neg, tilt_neg]

/-- Additional edge coordinates are periodic in both base variables, and
vanish on the diagonal and at spatial infinity. -/
structure PairCoordinates where
  toFun : PairChart → Triple
  smooth : ContDiff ℝ ∞ toFun
  exchange_eq : toFun ∘ exchange = toFun
  first_period : ∀ s t x y, toFun ((s+1,t),x,y) = toFun ((s,t),x,y)
  second_period : ∀ s t x y, toFun ((s,t+1),x,y) = toFun ((s,t),x,y)
  diagonal : ∀ q x, toFun (q,x,x) = 0
  far : ∀ z, 101 < max ‖z.2.1‖ ‖z.2.2‖ → toFun z = 0

variable (a : ℝ) (F : PairCoordinates) (β : Triple [⋀^Fin 3]→L[ℝ] ℝ)

def auxiliaryForm (z : PolarChart) :=
  pull (polarDirection a) DiskAngular.normalizedAngular z +
    pull (F.toFun ∘ polarPair) (fun _ ↦ β) z

def auxiliaryInterior (z : PairChart) :=
  pull (pairDirection a) DiskAngular.normalizedAngular z + pull F.toFun (fun _ ↦ β) z

theorem auxiliaryForm_interior {z : PairChart} (h : z.2.1 ≠ z.2.2) :
    interior (auxiliaryForm a F β) z = auxiliaryInterior a F β z := by
  change pull pairPolar _ z = _
  unfold auxiliaryForm
  rw [pull_add, pull_compose _ ((smoothAt_pairPolar h).differentiableAt (by simp))
    ((smooth_polarDirection a).differentiable (by simp) _), polarDirection_pairPolar,
    pull_compose _ ((smoothAt_pairPolar h).differentiableAt (by simp))
      ((F.smooth.comp smooth_polarPair).differentiable (by simp) _),
    Function.comp_assoc, polarPair_pairPolar, Function.comp_id]
  rfl

theorem auxiliaryForm_smooth {z : PolarChart} (hu : z.2.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (auxiliaryForm a F β) z :=
  (smoothAt_pull (smooth_normalizedAngular (polarDirection_ne a hu))
    (smooth_polarDirection a).contDiffAt).add
    (smoothAt_pull contDiffAt_const (F.smooth.comp smooth_polarPair).contDiffAt)

theorem auxiliaryForm_closed {z : PairChart} (h : z.2.1 ≠ z.2.2) :
    extDeriv (interior (auxiliaryForm a F β)) z = 0 := by
  have he : interior (auxiliaryForm a F β) =ᶠ[𝓝 z] auxiliaryInterior a F β := by
    filter_upwards [(isOpen_ne_fun (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).mem_nhds h] with y hy using auxiliaryForm_interior a F β hy
  rw [he.extDeriv_eq]
  have hs := smoothAt_pairDirection a h
  have hn := pairDirection_ne a h
  unfold auxiliaryInterior
  rw [extDeriv_fun_add ((smoothAt_pull (smooth_normalizedAngular hn) hs).differentiableAt (by simp))
    ((smoothAt_pull (η := fun _ ↦ β) contDiffAt_const F.smooth.contDiffAt).differentiableAt (by simp)),
    closed_pull hs (smooth_normalizedAngular hn) (DiskAngular.extDeriv_normalizedAngular hn),
    closed_pull F.smooth.contDiffAt contDiffAt_const (by simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]), add_zero]

theorem auxiliaryForm_exchange {z : PairChart} (h : z.2.1 ≠ z.2.2) :
    pull exchange (interior (auxiliaryForm a F β)) z = interior (auxiliaryForm a F β) z := by
  rw [pull_eq_of_value exchange (auxiliaryForm_interior a F β (z := exchange z) h.symm),
    auxiliaryForm_interior a F β h]
  unfold auxiliaryInterior
  rw [pull_add, pull_compose _ (smooth_exchange.differentiable (by simp) _)
    ((smoothAt_pairDirection a (z := exchange z) h.symm).differentiableAt (by simp)),
    pairDirection_exchange, pull_angular_neg ((smoothAt_pairDirection a h).differentiableAt (by simp))
      (pairDirection_ne a h), pull_compose _ (smooth_exchange.differentiable (by simp) _)
      (F.smooth.differentiable (by simp) _), F.exchange_eq]

section Pull
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem pull_eventuallyEq {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) (η : ThreeForm Y) :
    pull f η x = pull g η x := by simp only [pull, h.self_of_nhds, h.fderiv_eq]

theorem pull_constant (y : Y) (η : ThreeForm Y) (x : X) : pull (fun _ : X ↦ y) η x = 0 := by
  ext vs
  simp [pull]

theorem periodic_pull {f : X → Y} {v : X} (h : Function.Periodic f v) (η : ThreeForm Y) :
    Function.Periodic (pull f η) v := by
  intro x
  simp only [pull, h x, ← fderiv_comp_add_right, funext h]

theorem pull_normalized {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    pull (NormedSpace.normalize ∘ f) DiskAngular.normalizedAngular x = pull f DiskAngular.normalizedAngular x := by
  rw [pull_angular_direction (((smooth_normalize hn).differentiableAt (by simp)).comp _ hf)
    ((normalize_eq_zero_iff _).not.mpr hn), pull_angular_direction hf hn]
  simp [Function.comp_def, normalize_normalize]

end Pull

private def boundary (z : PairChart) : PolarChart := (z.1,z.2.1,0,normalize z.2.2)

theorem auxiliaryForm_collision {z : PairChart} (hu : z.2.2 ≠ 0) :
    pull boundary (auxiliaryForm a F β) z =
      pull (fun w : PairChart ↦ w.2.2) DiskAngular.normalizedAngular z := by
  have hf : DifferentiableAt ℝ boundary z :=
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
      (contDiffAt_const.prodMk ((smooth_normalize hu).comp (f := fun w : PairChart ↦ w.2.2) z (contDiffAt_snd.comp _ contDiffAt_snd)))) :
        ContDiffAt ℝ ∞ boundary z).differentiableAt (by simp)
  have hv : polarDirection a ∘ boundary = NormedSpace.normalize ∘ (fun w : PairChart ↦ w.2.2) := by
    funext w
    simp [polarDirection, boundary, polarPair, pairMask, tilt_zero, Real.smoothTransition.zero_of_nonpos]
  have hF : (F.toFun ∘ polarPair) ∘ boundary = fun _ ↦ 0 := by
    funext w
    simp [polarPair, boundary, F.diagonal]
  unfold auxiliaryForm
  rw [pull_add, pull_compose _ hf ((smooth_polarDirection a).differentiable (by simp) _),
    hv, pull_normalized (f := fun w : PairChart ↦ w.2.2) (differentiableAt_snd.comp _ differentiableAt_snd) hu,
    pull_compose _ hf ((F.smooth.comp smooth_polarPair).differentiable (by simp) _),
    hF, pull_constant, add_zero]

theorem auxiliaryForm_far {z : PairChart} (hn : z.2.1 ≠ z.2.2)
    (hR : 101 < max ‖z.2.1‖ ‖z.2.2‖) :
    interior (auxiliaryForm a F β) z = pull chord DiskAngular.normalizedAngular z := by
  have hnear : ∀ᶠ w : PairChart in 𝓝 z, 101 < max ‖w.2.1‖ ‖w.2.2‖ :=
    ((continuous_fst.comp continuous_snd).norm.max
      (continuous_snd.comp continuous_snd).norm).continuousAt.eventually_const_lt hR
  have hd : pairDirection a =ᶠ[𝓝 z] NormedSpace.normalize ∘ chord := hnear.mono (fun _ h ↦ by
    simp [pairDirection, pairMask_zero_far h, tilt_zero])
  rw [auxiliaryForm_interior a F β hn, auxiliaryInterior, pull_eventuallyEq hd,
    pull_normalized (smooth_chord.differentiable (by simp) _) (sub_ne_zero.mpr hn.symm),
    pull_eventuallyEq (hnear.mono (fun w h ↦ F.far w h) : F.toFun =ᶠ[𝓝 z] fun _ ↦ 0),
    pull_constant, add_zero]

def auxiliaryTorus : CutTorus where
  clutch _ := Diffeomorph.refl _ _ _
  periodic_clutch _ := rfl
  smooth_clutch := contDiff_snd
  frame _ := ContinuousLinearMap.id ℝ E
  smooth_frame := contDiff_const
  periodic_frame _ _ _ := rfl
  frame_bijective _ _ _ := Function.bijective_id
  marked _ := rfl
  frame_seam _ _ := by change _ = (ContinuousLinearMap.id ℝ E).comp (fderiv ℝ id _); rw [fderiv_id]; rfl
  collar := ⟨0, zero_lt_one, fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
  form := auxiliaryForm a F β
  periodic_form s x r u := by
    let v : PolarChart := ((0,1),0,0,0)
    have hd : Function.Periodic (polarDirection a) v := by
      intro z
      simp [v, polarDirection, pairMask, polarPair, Prod.fst_add, Prod.snd_add]
    have hF : Function.Periodic (F.toFun ∘ polarPair) v := by
      rintro ⟨⟨s,t⟩,x,r,u⟩
      simpa [v, polarPair, Function.comp_def] using
        F.second_period s t x (x + r • u)
    intro t
    have h := (periodic_pull hd DiskAngular.normalizedAngular).add (periodic_pull hF (fun _ ↦ β))
    simpa [v, auxiliaryForm, Pi.add_apply] using h ((s,t),x,r,u)
  smooth z _ _ hu := auxiliaryForm_smooth a F β (by intro h; simp [h] at hu)
  closed _ _ := auxiliaryForm_closed a F β
  symmetric _ _ := auxiliaryForm_exchange a F β
  collision _ _ := auxiliaryForm_collision a F β
  exterior := by
    refine ⟨101, by norm_num, fun z _ hn hR ↦ (auxiliaryForm_far a F β hn hR).trans ?_⟩
    have he : exteriorChord (fun _ ↦ Diffeomorph.refl _ _ _) = chord := by
      funext w
      simp [exteriorChord, chord]
    rw [he]
  seam := by
    intro z hn
    let side (b : ℝ) (w : ℝ × E × E) : PairChart := ((b,w.1),w.2)
    have hs (b : ℝ) : DifferentiableAt ℝ (side b) z := by unfold side; fun_prop
    have h (b : ℝ) : pull (side b) (interior (auxiliaryForm a F β)) z =
        pull (pairDirection a ∘ side b) DiskAngular.normalizedAngular z +
        pull (F.toFun ∘ side b) (fun _ ↦ β) z := by
      rw [pull_eq_of_value (side b) (auxiliaryForm_interior a F β (z := side b z) hn)]
      unfold auxiliaryInterior
      rw [pull_add, pull_compose _ (hs b)
        ((smoothAt_pairDirection a (z := side b z) hn).differentiableAt (by simp)),
        pull_compose _ (hs b) (F.smooth.differentiable (by simp) _)]
    change pull (side 1) _ z = pull (side 0) _ z
    rw [h, h, show F.toFun ∘ side 1 = F.toFun ∘ side 0 from
      funext fun w ↦ by simpa [side, Function.comp_def] using F.first_period 0 w.1 w.2.1 w.2.2]
    rfl

end

end Submission.Obl.Surgery__localizedTetrahedronTori
