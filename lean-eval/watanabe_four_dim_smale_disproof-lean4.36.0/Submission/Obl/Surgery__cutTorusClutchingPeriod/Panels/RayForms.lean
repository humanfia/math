import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.FamilyDirections

/- Adapted from this LOT tree, o003, x0014 at dbe9e41, RayForms.lean. -/

/-!
# Differential forms on unoriented rays

Pull back through normalization after averaging over the two signs. This
construction works in every degree. On any domain with unique derivatives
the result of a pullback depends only on the normalized direction.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open scoped ContDiff

noncomputable section

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}

theorem pull_value {x : X} (f : X → Y) {b c : Prism.Form Y k} (h : b (f x) = c (f x)) :
    Prism.pull f b x = Prism.pull f c x := congrArg (fun v ↦ ContinuousAlternatingMap.compContinuousLinearMap v (fderiv ℝ f x)) h

theorem pull_add (f : X → Y) (b c : Prism.Form Y k) :
    Prism.pull f (b+c) = Prism.pull f b + Prism.pull f c := by ext x v; rfl

theorem pull_sub (f : X → Y) (b c : Prism.Form Y k) :
    Prism.pull f (b-c) = Prism.pull f b - Prism.pull f c := by ext x v; rfl

theorem pull_weight (f : X → Y) (s : Y → ℝ) (b : Prism.Form Y k) (x : X) :
    Prism.pull f (fun y ↦ s y • b y) x = s (f x) • Prism.pull f b x := by ext1; rfl

theorem pull_scalar (f : X → Y) (s : ℝ) (b : Prism.Form Y k) :
    Prism.pull f (s • b) = s • Prism.pull f b := by ext x v; rfl

theorem pull_identity (b : Prism.Form X k) : Prism.pull id b = b := by
  funext x
  unfold Prism.pull
  rw [fderiv_id]
  rfl

theorem pull_eqOn (b : Prism.Form Y k) {f g : X → Y} {S : Set X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S) (he : EqOn f g S) :
    Prism.pull f b x = Prism.pull g b x := by
  have hd : fderiv ℝ f x = fderiv ℝ g x := by
    rw [← hf.fderivWithin hs,← hg.fderivWithin hs, fderivWithin_congr' he hx]
  simp only [Prism.pull,he hx,hd]

def reflected (x : E) := -x

theorem smooth_reflected : ContDiff ℝ ∞ reflected := contDiff_id.neg

def evenPart (b : Prism.Form E k) : Prism.Form E k := (1/2:ℝ) • (b + Prism.pull reflected b)

def canonical (b : Prism.Form E k) : Prism.Form E k := Prism.pull NormedSpace.normalize (evenPart b)

def ray (b : Prism.Form E k) (f : X → E) : Prism.Form X k := Prism.pull f (canonical b)

theorem even_reflection (b : Prism.Form E k) : Prism.pull reflected (evenPart b) = evenPart b := by
  rw [evenPart,pull_scalar,pull_add]
  have he : Prism.pull reflected (Prism.pull reflected b) = b := by
    funext x
    rw [Prism.pull_comp b (smooth_reflected.differentiable (by simp) _) (smooth_reflected.differentiable (by simp) _),
      show reflected ∘ reflected = id by funext y; simp [reflected],pull_identity]
  rw [he,add_comm]

theorem regular_even {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (evenPart b) x :=
  contDiffAt_const.smul ((hb x hx).add (Prism.smooth_pull smooth_reflected.contDiffAt (hb _ (neg_ne_zero.mpr hx))))

theorem regular_canonical {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (canonical b) x :=
  Prism.smooth_pull (AngularPullback.smooth_normalize hx) (regular_even hb ((normalize_eq_zero_iff _).not.mpr hx))

theorem regular_ray {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {f : X → E} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) : ContDiffAt ℝ ∞ (ray b f) x :=
  Prism.smooth_pull hf (regular_canonical hb hn)

theorem ray_comp (b : Prism.Form E k) {f : X → Y} {g : Y → E} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) : Prism.pull f (ray b g) x = ray b (g ∘ f) x :=
  Prism.pull_comp _ hf hg

theorem ray_eqOn (b : Prism.Form E k) {f g : X → E} {S : Set X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : f x ≠ 0) (hm : g x ≠ 0)
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (he : EqOn (NormedSpace.normalize ∘ f) (NormedSpace.normalize ∘ g) S) :
    ray b f x = ray b g x := by
  have hf' := (AngularPullback.smooth_normalize hn).differentiableAt (by simp)
  have hg' := (AngularPullback.smooth_normalize hm).differentiableAt (by simp)
  unfold ray canonical
  rw [Prism.pull_comp _ hf hf',Prism.pull_comp _ hg hg']
  exact pull_eqOn _ (hf'.comp x hf) (hg'.comp x hg) hs hx he

theorem ray_neg (b : Prism.Form E k) {f : X → E} {x : X} (hf : DifferentiableAt ℝ f x) (hn : f x ≠ 0) :
    ray b (fun z ↦ -f z) x = ray b f x := by
  let g (z : X) := -f z
  have h₁ := (AngularPullback.smooth_normalize (neg_ne_zero.mpr hn)).differentiableAt (by simp)
  have h₂ := (AngularPullback.smooth_normalize hn).differentiableAt (by simp)
  change Prism.pull g (Prism.pull NormedSpace.normalize (evenPart b)) x =
    Prism.pull f (Prism.pull NormedSpace.normalize (evenPart b)) x
  rw [Prism.pull_comp (f := g) _ hf.neg h₁,Prism.pull_comp _ hf h₂,
    show NormedSpace.normalize ∘ g = reflected ∘ (NormedSpace.normalize ∘ f) from funext fun y ↦ normalize_neg (f y),
    ← Prism.pull_comp _ (h₂.comp x hf) (smooth_reflected.differentiable (by simp) _),even_reflection]

theorem d_even {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {x : E} (hx : x ≠ 0) :
    extDeriv (evenPart b) x = evenPart (extDeriv b) x := by
  rw [evenPart,extDeriv_smul,extDeriv_add ((hb _ hx).differentiableAt (by simp))
    ((Prism.smooth_pull smooth_reflected.contDiffAt (hb _ (neg_ne_zero.mpr hx))).differentiableAt (by simp)),
    Prism.extDeriv_pull smooth_reflected.contDiffAt (hb _ (neg_ne_zero.mpr hx))]
  rfl

theorem d_ray {b : Prism.Form E k} (hb : ∀ x ≠ 0, ContDiffAt ℝ ∞ b x) {f : X → E} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hn : f x ≠ 0) : extDeriv (ray b f) x = ray (extDeriv b) f x := by
  rw [ray,Prism.extDeriv_pull hf (regular_canonical hb hn)]
  apply pull_value
  have hu := (normalize_eq_zero_iff _).not.mpr hn
  change extDeriv (Prism.pull NormedSpace.normalize (evenPart b)) (f x) = _
  rw [Prism.extDeriv_pull (AngularPullback.smooth_normalize hn) (regular_even hb hu)]
  exact pull_value _ (d_even hb hu)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.RayForms
