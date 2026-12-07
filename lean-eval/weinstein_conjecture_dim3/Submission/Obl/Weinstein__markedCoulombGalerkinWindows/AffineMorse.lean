-- Adapted from this LOT tree, o070/x0171 at deb4397, AffineMorse.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, AffineMorse.lean.
import Mathlib

/-! Affine perturbations on an open chart, with auxiliary parameters retained. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace AffineMorse

open Function MeasureTheory Module Set Filter
open scoped Topology ContDiff

variable {A X S : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ X] in
/-- The second derivative of a function and of an affine tilt have the same
linear part. Smoothness is needed only near the point of evaluation. -/
theorem hessian_add_linear (f : X → ℝ) (l : X →L[ℝ] ℝ) {x : X}
    (hf : ContDiffAt ℝ ∞ f x) :
    fderiv ℝ (fderiv ℝ (fun y => f y + l y)) x = fderiv ℝ (fderiv ℝ f) x := by
  have heq : fderiv ℝ (fun y => f y + l y) =ᶠ[𝓝 x] (fun y => fderiv ℝ f y + l) := by
    filter_upwards [(hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy
    exact (hy.differentiableAt (by simp) |>.hasFDerivAt.add l.hasFDerivAt).fderiv
  rw [heq.fderiv_eq]
  exact (fderiv_add_const (c := l))

/-- In split coordinates `(a,l)`, perturb the function on each fiber by the
linear functional `l`. For almost every parameter the fiber Hessian is
injective at each critical point in the open chart. Keeping the coordinate
equivalence explicit allows several different charts to use one Haar measure. -/
theorem ae_morse [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [μ.IsAddHaarMeasure]
    (split : S ≃L[ℝ] A × (X →L[ℝ] ℝ)) {U : Set (A × X)} (hU : IsOpen U)
    (f : A → X → ℝ) (hf : ContDiffOn ℝ ∞ (uncurry f) U) :
    ∀ᵐ s ∂μ, ∀ x, ((split s).1, x) ∈ U →
      fderiv ℝ (fun y => f (split s).1 y + (split s).2 y) x = 0 →
      Injective (fderiv ℝ (fderiv ℝ (fun y => f (split s).1 y + (split s).2 y)) x) := by
  let dualEquiv := (LinearMap.toContinuousLinearMap :
    (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (X →L[ℝ] ℝ))
  let e : X ≃L[ℝ] (X →L[ℝ] ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (Subspace.dual_finrank_eq.symm.trans dualEquiv.finrank_eq)
  let chart : S ≃L[ℝ] A × X := split.trans ((ContinuousLinearEquiv.refl ℝ A).prodCongr e.symm)
  let G (v : A × X) := fderiv ℝ (f v.1) v.2
  let p (v : A × X) := split.symm (v.1, -G v)
  let bad := {v : A × X | v ∈ U ∧ ¬Injective (fderiv ℝ (fderiv ℝ (f v.1)) v.2)}
  have Gdiff (v : A × X) (hv : v ∈ U) : DifferentiableAt ℝ G v := by
    have hs := hf.contDiffAt (hU.mem_nhds hv)
    have hp : ContDiffAt ℝ ∞ (fun w : (A × X) × X => f w.1.1 w.2) (v,v.2) :=
      hs.comp (v,v.2) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    exact (hp.fderiv (f := fun w : A × X => f w.1) contDiffAt_snd (m := 1) (by simp)
      ).differentiableAt (by simp)
  have pdiff (v : A × X) (hv : v ∈ U) : DifferentiableAt ℝ p v :=
    split.symm.differentiableAt.comp v (differentiableAt_fst.prodMk (Gdiff v hv).neg)
  have null : μ ((p ∘ chart) '' (chart ⁻¹' bad)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ (p ∘ chart))
    · intro s hs
      exact ((pdiff _ hs.1).comp s chart.differentiableAt).hasFDerivAt.hasFDerivWithinAt
    intro s hs
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    have hi := LinearMap.ker_eq_bot.mp hk
    have hinj : Injective (fderiv ℝ p (chart s)) := by
      intro v w hvw
      apply chart.symm.injective
      apply hi
      simpa [fderiv_comp s (pdiff _ hs.1) chart.differentiableAt, chart.fderiv] using hvw
    apply hs.2
    let v := chart s
    have hslice : HasFDerivAt (fun y => p (v.1, y))
        ((fderiv ℝ p v).comp (ContinuousLinearMap.inr ℝ A X)) v.2 :=
      (pdiff v hs.1).hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)
    have hG := (Gdiff v hs.1).comp v.2 (hasFDerivAt_prodMk_right v.1 v.2).differentiableAt
    have hslice' : HasFDerivAt (fun y => p (v.1, y))
        (split.symm.toContinuousLinearMap.comp
          ((0 : X →L[ℝ] A).prod (-fderiv ℝ (fderiv ℝ (f v.1)) v.2))) v.2 :=
      split.symm.hasFDerivAt.comp v.2 ((hasFDerivAt_const v.1 v.2).prodMk hG.hasFDerivAt.fun_neg)
    intro u w huw
    have hD := congrArg (fun L : X →L[ℝ] S => L u) (hslice.unique hslice')
    have hD' := congrArg (fun L : X →L[ℝ] S => L w) (hslice.unique hslice')
    refine congrArg Prod.snd (@hinj (0, u) (0, w) ?_)
    exact hD.trans <| (show split.symm (0, -(fderiv ℝ (fderiv ℝ (f v.1)) v.2 u)) =
      split.symm (0, -(fderiv ℝ (fderiv ℝ (f v.1)) v.2 w)) by rw [huw]).trans hD'.symm
  have havoid : ∀ᵐ s ∂μ, s ∉ (p ∘ chart) '' (chart ⁻¹' bad) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using null
  filter_upwards [havoid] with s hs
  intro x hx hc
  let v : A × X := ((split s).1,x)
  have hfx : ContDiffAt ℝ ∞ (f (split s).1) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  rw [hessian_add_linear _ _ hfx]
  by_contra hn
  have hcrit := (hfx.differentiableAt (by simp)).hasFDerivAt.add (split s).2.hasFDerivAt
  have hsum := hcrit.fderiv.symm.trans hc
  have hps : p v = s := by
    apply split.injective
    rw [show p v = split.symm (v.1, -G v) from rfl, split.apply_symm_apply]
    exact Prod.ext rfl (neg_eq_of_add_eq_zero_right hsum)
  exact hs ⟨chart.symm v, by simpa [bad] using And.intro hx hn, by simpa [Function.comp_def] using hps⟩

end AffineMorse
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
