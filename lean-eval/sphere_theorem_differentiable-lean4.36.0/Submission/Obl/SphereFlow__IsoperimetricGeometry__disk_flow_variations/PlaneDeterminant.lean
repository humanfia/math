import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlaneTrace

open Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

def planeDet (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

lemma planeDet_add_left (u v w : ℝ × ℝ) : planeDet (u + v) w = planeDet u w + planeDet v w := by
  simp only [planeDet, Prod.fst_add, Prod.snd_add]
  ring

lemma planeDet_sub_left (u v w : ℝ × ℝ) : planeDet (u - v) w = planeDet u w - planeDet v w := by
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub]
  ring

lemma planeDet_smul_left (a : ℝ) (v w : ℝ × ℝ) : planeDet (a • v) w = a * planeDet v w := by
  simp only [planeDet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma planeDet_trace (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (v w : ℝ × ℝ) :
    planeDet (A v) w + planeDet v (A w) = planeTrace A * planeDet v w := by
  rw [plane_clm_apply A v, plane_clm_apply A w]
  simp only [planeDet, planeTrace_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem hasDerivAt_planeDet {f g : ℝ → ℝ × ℝ} {x : ℝ} {f₁ g₁ : ℝ × ℝ}
    (hf : HasDerivAt f f₁ x) (hg : HasDerivAt g g₁ x) :
    HasDerivAt (fun y => planeDet (f y) (g y))
      (planeDet f₁ (g x) + planeDet (f x) g₁) x := by
  have hf₁ : HasDerivAt (fun y => (f y).1) f₁.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hf
  have hf₂ : HasDerivAt (fun y => (f y).2) f₁.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hf
  have hg₁ : HasDerivAt (fun y => (g y).1) g₁.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hg
  have hg₂ : HasDerivAt (fun y => (g y).2) g₁.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hg
  have h := (hf₁.mul hg₂).sub (hf₂.mul hg₁)
  apply h.congr_deriv
  simp only [planeDet]
  ring

theorem hasDerivAt_deriv_planeDet {f g : ℝ → ℝ × ℝ} {x : ℝ} {f₁ f₂ g₁ g₂ : ℝ × ℝ}
    (hfn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hgn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hf : HasDerivAt f f₁ x) (hg : HasDerivAt g g₁ x)
    (hf₂ : HasDerivAt (deriv f) f₂ x) (hg₂ : HasDerivAt (deriv g) g₂ x) :
    HasDerivAt (deriv (fun y => planeDet (f y) (g y)))
      (planeDet f₂ (g x) + 2 * planeDet f₁ g₁ + planeDet (f x) g₂) x := by
  have he : deriv (fun y => planeDet (f y) (g y)) =ᶠ[𝓝 x]
      (fun y => planeDet (deriv f y) (g y) + planeDet (f y) (deriv g y)) := by
    filter_upwards [hfn, hgn] with y hfy hgy
    exact (hasDerivAt_planeDet hfy.hasDerivAt hgy.hasDerivAt).deriv
  have hd := (hasDerivAt_planeDet hf₂ hg).add (hasDerivAt_planeDet hf hg₂)
  have hd' := hd.congr_of_eventuallyEq he
  rw [hf.deriv, hg.deriv] at hd'
  convert hd' using 1 <;> ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
