import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CollisionPullback
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularRank

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, MixedAngular.lean. -/

/-!
# Pulling back a time-dependent angular form

Both signs of a ray carry the same time component. Their average commutes
with pullback and with positive rescaling of the direction. At a zero
direction any differentiable normalized evaluation is locally constant in
its sphere coordinates, so its three-form also vanishes.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MixedAngular

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.AngularPairBoundary
open Submission.Lib.DiskGraphForms
open NormedSpace Set Filter Topology
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def signedRay (a : X → ℝ) (v : X → E) (x : X) : ℝ × E := (a x,normalize (v x))

private theorem smoothAt_ray {a : X → ℝ} {v : X → E} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) :
    ContDiffAt ℝ ∞ (signedRay a v) x :=
  ha.prodMk ((((contDiffAt_norm ℝ hn).comp x hv).inv (norm_ne_zero_iff.mpr hn)).smul hv)

private theorem pull_ray_zero (K : ThreeForm (ℝ × E)) {a : X → ℝ} {v : X → E} {x : X}
    (hz : v x = 0) : pull (signedRay a v) K x = 0 := by
  let f := signedRay a v
  by_cases hf : DifferentiableAt ℝ f x
  · have hsmall : ∀ᶠ y in 𝓝 x, ‖(f y).2‖ < 1 :=
      hf.snd.continuousAt.norm.eventually_lt_const (by simp [f,signedRay,hz])
    let zeroRay (t : ℝ) : ℝ × E := (t,0)
    have he : f =ᶠ[𝓝 x] zeroRay ∘ a := by
      filter_upwards [hsmall] with y hy
      have hn : v y = 0 := by
        by_contra h
        change ‖normalize (v y)‖ < 1 at hy
        rw [norm_normalize_eq_one_iff.mpr h] at hy
        exact hy.false
      simp [f,signedRay,zeroRay,hn]
    rw [pull_congr_nhds K he]
    exact pullback_through_lower_dimension hf.fst (differentiableAt_id.prodMk (differentiableAt_const _))
      (by simp : Module.finrank ℝ ℝ < Fintype.card (Fin 3)) _
  · change (K (f x)).compContinuousLinearMap (fderiv ℝ f x) = 0
    rw [fderiv_zero_of_not_differentiableAt hf]
    ext w
    simp

theorem at_zero (K : ThreeForm (ℝ × E)) {a : X → ℝ} {v : X → E} {x : X}
    (hz : v x = 0) : angular K a v x = 0 := by
  change (1 / 2 : ℝ) • (pull (signedRay a v) K x + pull (signedRay a (fun y ↦ -v y)) K x) = 0
  rw [pull_ray_zero K hz,pull_ray_zero K (a := a) (v := fun y ↦ -v y) (x := x) (by simp [hz]),add_zero,smul_zero]

theorem smoothAt (K : ThreeForm (ℝ × E)) {a : X → ℝ} {v : X → E} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0)
    (hK : ∀ d : E, ‖d‖ = 1 → ContDiffAt ℝ ∞ K (a x,d)) : ContDiffAt ℝ ∞ (angular K a v) x := by
  have hf (d : X → E) (hd : ContDiffAt ℝ ∞ d x) (hne : d x ≠ 0) :
      ContDiffAt ℝ ∞ (pull (signedRay a d) K) x :=
    smoothAt_pull (smoothAt_ray ha hd hne) (hK _ (norm_normalize_eq_one_iff.mpr hne))
  exact contDiffAt_const.smul ((hf v hv hn).add (hf (fun y ↦ -v y) hv.neg (neg_ne_zero.mpr hn)))

theorem pull_angular (K : ThreeForm (ℝ × E)) {g : X → Y} {a : Y → ℝ} {v : Y → E} {x : X}
    (hg : DifferentiableAt ℝ g x) (ha : DifferentiableAt ℝ a (g x))
    (hv : DifferentiableAt ℝ v (g x)) :
    pull g (angular K a v) x = angular K (a ∘ g) (v ∘ g) x := by
  by_cases hn : v (g x) = 0
  · change (angular K a v (g x)).compContinuousLinearMap _ = _
    rw [at_zero K hn,at_zero K (a := a ∘ g) (v := v ∘ g) hn]
    rfl
  · exact AngularRank.pull_angular K hg ha hv hn

theorem congr_germ (K : ThreeForm (ℝ × E)) {a b : X → ℝ} {u v : X → E} {x : X}
    (ha : a =ᶠ[𝓝 x] b) (hv : u =ᶠ[𝓝 x] v) : angular K a u x = angular K b v x := by
  unfold angular
  have h₁ := pull_congr_nhds K (ha.prodMk (hv.fun_comp normalize))
  have h₂ := pull_congr_nhds K (ha.prodMk (hv.fun_comp (fun y : E ↦ normalize (-y))))
  exact congrArg (fun B : X [⋀^Fin 3]→L[ℝ] ℝ ↦ (1 / 2 : ℝ) • B) (congrArg₂ (· + ·) h₁ h₂)

theorem pos_smul (K : ThreeForm (ℝ × E)) (a : X → ℝ) (v : X → E) {r : X → ℝ} {x : X}
    (hr : ContinuousAt r x) (hp : 0 < r x) :
    angular K a (fun y ↦ r y • v y) x = angular K a v x := by
  have h₁ : signedRay a (fun y ↦ r y • v y) =ᶠ[𝓝 x] signedRay a v := by
    filter_upwards [hr.eventually_const_lt hp] with y hy
    simp [signedRay,normalize_smul_of_pos hy]
  have h₂ : signedRay a (fun y ↦ -(r y • v y)) =ᶠ[𝓝 x] signedRay a (fun y ↦ -v y) := by
    filter_upwards [hr.eventually_const_lt hp] with y hy
    simp [signedRay,← smul_neg,normalize_smul_of_pos hy]
  exact congrArg (fun B : X [⋀^Fin 3]→L[ℝ] ℝ ↦ (1 / 2 : ℝ) • B)
    (congrArg₂ (· + ·) (pull_congr_nhds K h₁) (pull_congr_nhds K h₂))

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MixedAngular
