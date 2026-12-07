import Submission.Obl.Configuration__poweredAngularComparison.AngularCylinder

/-!
# Evaluation of the cylinder on an unoriented direction

Evaluating on both signs of the normalized direction gives an antipodally
invariant closed form, including in its mixed parameter components.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral TetrahedronDegree DiskAngular
open Submission.Obl.Configuration__existsClutchingPropagator
open NormedSpace Filter Topology Set
open scoped ContDiff

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def directionArguments (a : X → ℝ) (v : X → E) (x : X) : ℝ × E :=
  (a x, NormedSpace.normalize (v x))

def directionForm (d : ℕ) (a : X → ℝ) (v : X → E) : ThreeForm X := fun x ↦
  (1/2 : ℝ) • (pull (directionArguments a v) (angularCylinder d) x +
    pull (directionArguments a (fun y ↦ -v y)) (angularCylinder d) x)

private theorem smooth_arguments {a : X → ℝ} {v : X → E} {x : X} (ha : ContDiffAt ℝ ∞ a x)
    (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) : ContDiffAt ℝ ∞ (directionArguments a v) x :=
  ha.prodMk ((smooth_normalize hn).comp x hv)

theorem directionForm_regular (d : ℕ) {a : X → ℝ} {v : X → E} {x : X} (ha : ContDiffAt ℝ ∞ a x)
    (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) :
    ContDiffAt ℝ ∞ (directionForm d a v) x ∧ extDeriv (directionForm d a v) x = 0 := by
  have raw {u : X → E} (h : ContDiffAt ℝ ∞ u x) (hu : u x ≠ 0) :
      ContDiffAt ℝ ∞ (pull (directionArguments a u) (angularCylinder d)) x ∧
      extDeriv (pull (directionArguments a u) (angularCylinder d)) x = 0 := by
    have := smooth_arguments ha h hu
    obtain ⟨hs,hc⟩ := angularCylinder_regular d (z := directionArguments a u x) ((normalize_eq_zero_iff _).not.mpr hu)
    exact ⟨smoothAt_pull hs this,closed_pull this hs hc⟩
  obtain ⟨hs,hc⟩ := raw hv hn
  obtain ⟨ht,hd⟩ := raw (u := fun y ↦ -v y) hv.neg (neg_ne_zero.mpr hn)
  refine ⟨(contDiffAt_const (c := (1/2 : ℝ))).smul (hs.add ht),?_⟩
  refine (extDeriv_fun_smul (1/2 : ℝ) (fun y ↦ pull (directionArguments a v) (angularCylinder d) y +
    pull (directionArguments a (fun y ↦ -v y)) (angularCylinder d) y) (x := x)).trans ?_
  rw [extDeriv_fun_add (hs.differentiableAt (by simp))
    (ht.differentiableAt (by simp)),hc,hd,add_zero,smul_zero]

theorem directionForm_neg (d : ℕ) (a : X → ℝ) (v : X → E) :
    directionForm d a (fun y ↦ -v y) = directionForm d a v := by
  funext x
  simp only [directionForm, neg_neg, add_comm]

theorem pull_directionForm (d : ℕ) {f : Y → X} {a : X → ℝ} {v : X → E} {y : Y}
    (hf : DifferentiableAt ℝ f y) (ha : ContDiffAt ℝ ∞ a (f y)) (hv : ContDiffAt ℝ ∞ v (f y))
    (hn : v (f y) ≠ 0) :
    pull f (directionForm d a v) y = directionForm d (a ∘ f) (v ∘ f) y := by
  unfold directionForm
  rw [pull_smul,pull_add,pull_compose _ hf ((smooth_arguments ha hv hn).differentiableAt (by simp)),
    pull_compose _ hf ((smooth_arguments ha (v := fun x ↦ -v x) hv.neg
      (neg_ne_zero.mpr hn)).differentiableAt (by simp))]
  rfl

theorem directionForm_congr (d : ℕ) {a b : X → ℝ} {u v : X → E} {x : X} {S : Set X}
    (hx : x ∈ S) (hU : UniqueDiffWithinAt ℝ S x)
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (hn : u x ≠ 0) (hm : v x ≠ 0)
    (ht : a =ᶠ[𝓝[S] x] b) (he : (NormedSpace.normalize ∘ u) =ᶠ[𝓝[S] x] (NormedSpace.normalize ∘ v)) :
    directionForm d a u x = directionForm d b v x := by
  have raw {r s : X → E} (hr : ContDiffAt ℝ ∞ r x) (hs : ContDiffAt ℝ ∞ s x)
      (h₁ : r x ≠ 0) (h₂ : s x ≠ 0) (H : (NormedSpace.normalize ∘ r) =ᶠ[𝓝[S] x] (NormedSpace.normalize ∘ s)) :
      pull (directionArguments a r) (angularCylinder d) x =
        pull (directionArguments b s) (angularCylinder d) x := by
    apply pull_eq_within hx hU ((smooth_arguments ha hr h₁).differentiableAt (by simp))
      ((smooth_arguments hb hs h₂).differentiableAt (by simp))
    filter_upwards [ht,H] with y h h'
    exact Prod.ext h h'
  have hneg : (NormedSpace.normalize ∘ fun y ↦ -u y) =ᶠ[𝓝[S] x] (NormedSpace.normalize ∘ fun y ↦ -v y) := by
    filter_upwards [he] with y h
    simpa only [Function.comp_apply,normalize_neg] using congrArg Neg.neg h
  rw [directionForm,directionForm,raw hu hv hn hm he,raw (r := fun y ↦ -u y) (s := fun y ↦ -v y)
    hu.neg hv.neg (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hm) hneg]

/-- Equality on an open neighborhood does not require either argument to be smooth. -/
theorem directionForm_times_eq (d : ℕ) {a b : X → ℝ} (v : X → E) {x : X} (he : a =ᶠ[𝓝 x] b) :
    directionForm d a v x = directionForm d b v x := by
  have hh (u : X → E) : directionArguments a u =ᶠ[𝓝 x] directionArguments b u := by
    filter_upwards [he] with y hy
    exact Prod.ext hy rfl
  simp only [directionForm,pull,(hh v).self_of_nhds,(hh v).fderiv_eq,
    (hh (fun y ↦ -v y)).self_of_nhds,(hh (fun y ↦ -v y)).fderiv_eq]

private theorem power_of_normalize (d : ℕ) (x : E) :
    poweredDirection d (NormedSpace.normalize x) = poweredDirection d x := by simp only [poweredDirection_eq, normalize_normalize]

private theorem power_of_neg_normalize {d : ℕ} (hd : Even d) (x : E) :
    poweredDirection d (NormedSpace.normalize (-x)) = poweredDirection d x := by
  rw [power_of_normalize]
  simp only [poweredDirection_eq, normalize_neg, map_neg, hd.neg_pow]

theorem directionForm_start {d : ℕ} (hd : Even d) {v : X → E} {x : X} (hv : ContDiffAt ℝ ∞ v x)
    (hn : v x ≠ 0) : directionForm d (fun _ ↦ 0) v x = pull v (powerAngular d) x := by
  have raw {u : X → E} (hu : ContDiffAt ℝ ∞ u x) (hm : u x ≠ 0) :
      pull (directionArguments (fun _ ↦ 0) u) (angularCylinder d) x =
        pull (poweredDirection d ∘ (NormedSpace.normalize ∘ u)) normalizedAngular x := by
    have hd' := ((smooth_normalize hm).comp x hu).differentiableAt (by simp)
    have h₀ : NormedSpace.normalize (u x) ≠ 0 := (normalize_eq_zero_iff _).not.mpr hm
    change pull (Prod.mk (0 : ℝ) ∘ (NormedSpace.normalize ∘ u)) _ x = _
    rw [← pull_compose (g := Prod.mk (0 : ℝ)) _ hd' ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)]
    change (pull (Prod.mk 0) (angularCylinder d) (NormedSpace.normalize (u x))).compContinuousLinearMap _ = _
    rw [angularCylinder_start d h₀]
    exact pull_compose _ hd' ((smoothAt_poweredDirection d h₀).differentiableAt (by simp))
  have h₁ : poweredDirection d ∘ (NormedSpace.normalize ∘ v) = poweredDirection d ∘ v :=
    funext fun y ↦ power_of_normalize d (v y)
  have h₂ : poweredDirection d ∘ (NormedSpace.normalize ∘ fun y ↦ -v y) = poweredDirection d ∘ v :=
    funext fun y ↦ power_of_neg_normalize hd (v y)
  rw [directionForm, raw hv hn, raw (u := fun y ↦ -v y) hv.neg (neg_ne_zero.mpr hn), h₁,h₂,
    powerAngular, pull_compose _ (hv.differentiableAt (by simp)) ((smoothAt_poweredDirection d hn).differentiableAt (by simp))]
  module

theorem directionForm_finish (d : ℕ) {v : X → E} {x : X} (hv : ContDiffAt ℝ ∞ v x)
    (hn : v x ≠ 0) : directionForm d (fun _ ↦ 1) v x = (d : ℝ) • pull v normalizedAngular x := by
  have raw {u : X → E} (hu : ContDiffAt ℝ ∞ u x) (hm : u x ≠ 0) :
      pull (directionArguments (fun _ ↦ 1) u) (angularCylinder d) x = (d : ℝ) • pull u normalizedAngular x := by
    have hd' := ((smooth_normalize hm).comp x hu).differentiableAt (by simp)
    have h₀ : NormedSpace.normalize (u x) ≠ 0 := (normalize_eq_zero_iff _).not.mpr hm
    change pull (Prod.mk (1 : ℝ) ∘ (NormedSpace.normalize ∘ u)) _ x = _
    rw [← pull_compose (g := Prod.mk (1 : ℝ)) _ hd' ((differentiableAt_const (1 : ℝ)).prodMk differentiableAt_id)]
    change (pull (Prod.mk 1) (angularCylinder d) (NormedSpace.normalize (u x))).compContinuousLinearMap _ = _
    rw [angularCylinder_finish d h₀]
    change (d : ℝ) • pull (NormedSpace.normalize ∘ u) normalizedAngular x = _
    apply congrArg ((d : ℝ) • ·)
    apply pull_angular_of_direction (S := univ) trivial uniqueDiffWithinAt_univ hd'
      (hu.differentiableAt (by simp)) h₀ hm
    intro y _
    exact normalize_normalize _
  rw [directionForm,raw hv hn,raw (u := fun y ↦ -v y) hv.neg (neg_ne_zero.mpr hn),
    pull_angular_neg (hv.differentiableAt (by simp)) hn]
  module

end
end Submission.Obl.Configuration__poweredAngularComparison
