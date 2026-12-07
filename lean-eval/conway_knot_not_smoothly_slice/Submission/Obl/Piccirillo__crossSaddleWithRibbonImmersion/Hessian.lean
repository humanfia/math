import Submission.Lib.RibbonSurface

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Function Filter Set
open scoped ContDiff Topology

/-- At a centered chart the second derivatives of the coordinate functions
drop out, so the Hessian is the pullback of the signed diagonal form. -/
theorem signed_chart_hessian {h : Plane → ℝ} {p : Plane} {φ : Plane → Plane}
    {s : ℝ} (hs : ContDiff ℝ ∞ h) (smooth : ContDiffAt ℝ ∞ φ p) (center : φ p = 0)
    (form : ∀ᶠ x in 𝓝 p, h x = h p - (φ x).1^2 + s*(φ x).2^2) (v w : Plane) :
    fderiv ℝ (fderiv ℝ h) p v w =
      -2 * (fderiv ℝ φ p v).1 * (fderiv ℝ φ p w).1 +
      2*s * (fderiv ℝ φ p v).2 * (fderiv ℝ φ p w).2 := by
  let a := Prod.fst ∘ φ
  let b := Prod.snd ∘ φ
  have sa : ContDiffAt ℝ ∞ a p := smooth.fst
  have sb : ContDiffAt ℝ ∞ b p := smooth.snd
  have e : h =ᶠ[𝓝 p] fun x => h p - (a x)^2 + s*(b x)^2 := form
  have e₁ : (fun x => fderiv ℝ h x w) =ᶠ[𝓝 p] fun x =>
      -(2*a x * fderiv ℝ a x w) + s*(2*b x * fderiv ℝ b x w) := by
    filter_upwards [e.eventuallyEq_nhds,(sa.of_le (show 1 ≤ ∞ by decide)).eventually (by decide),
      (sb.of_le (show 1 ≤ ∞ by decide)).eventually (by decide)] with x ex sax sbx
    have d := ((((sax.differentiableAt (by decide)).hasFDerivAt.pow 2).const_sub (h p)).add
      (((sbx.differentiableAt (by decide)).hasFDerivAt.pow 2).const_mul s)).congr_of_eventuallyEq ex
    rw [d.fderiv]
    simp
  have smoothEval {f : Plane → ℝ} (sf : ContDiffAt ℝ ∞ f p) :
      DifferentiableAt ℝ (fun x => fderiv ℝ f x w) p :=
    ((sf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by decide)
  have da := (sa.differentiableAt (by decide)).hasFDerivAt
  have db := (sb.differentiableAt (by decide)).hasFDerivAt
  have dEval := ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by decide) p).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) w p)
  have prodA := ((da.const_mul 2).mul (smoothEval sa).hasFDerivAt).neg
  have prodB := ((db.const_mul 2).mul (smoothEval sb).hasFDerivAt).const_mul s
  have eq := congrArg (fun L : Plane →L[ℝ] ℝ => L v)
    (dEval.unique ((prodA.add prodB).congr_of_eventuallyEq e₁))
  have df := (smooth.differentiableAt (by decide)).hasFDerivAt
  have dv (u : Plane) : fderiv ℝ a p u = (fderiv ℝ φ p u).1 := congrArg (fun l : Plane →L[ℝ] ℝ => l u) df.fst.fderiv
  have dw (u : Plane) : fderiv ℝ b p u = (fderiv ℝ φ p u).2 := congrArg (fun l : Plane →L[ℝ] ℝ => l u) df.snd.fderiv
  have a0 : a p = 0 := congrArg Prod.fst center
  have b0 : b p = 0 := congrArg Prod.snd center
  simp [a0,b0,dv,dw] at eq
  linarith

/-- Both a negative and a positive direction occur, and the Hessian has
trivial kernel. This allows replacement of the original chart germ by
coordinates smooth throughout an open set. -/
theorem saddle_hessian {h : Plane → ℝ} {p : Plane} {φ : Plane → Plane}
    (hs : ContDiff ℝ ∞ h) (smooth : ContDiffAt ℝ ∞ φ p) (center : φ p = 0)
    (rank : Bijective (fderiv ℝ φ p))
    (form : ∀ᶠ x in 𝓝 p, h x = h p - (φ x).1^2 + (φ x).2^2) :
    Injective (fderiv ℝ (fderiv ℝ h) p) ∧
    (∃ v : Plane, fderiv ℝ (fderiv ℝ h) p v v < 0) ∧
    (∃ w : Plane, 0 < fderiv ℝ (fderiv ℝ h) p w w) := by
  have eval := signed_chart_hessian (s := 1) hs smooth center (by simpa only [one_mul] using form)
  obtain ⟨v,hv⟩ := rank.2 (1,0)
  obtain ⟨w,hw⟩ := rank.2 (0,1)
  refine ⟨?_,⟨v,?_⟩,⟨w,?_⟩⟩
  · intro x y eq
    have ex := congrArg (fun L : Plane →L[ℝ] ℝ => L v) eq
    have ey := congrArg (fun L : Plane →L[ℝ] ℝ => L w) eq
    apply rank.1
    apply Prod.ext
    · simpa [eval,hv] using ex
    · simpa [eval,hw] using ey
  · rw [eval,hv]
    norm_num
  · rw [eval,hw]
    norm_num

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
