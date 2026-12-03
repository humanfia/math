import Submission.Lib.EntropyRemainder.WeakDivergence

/-! Integration by parts for Lipschitz observables against C1 densities. -/

open Set MeasureTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.LipschitzDensityIBP

open Submission.Lib.EntropyRemainder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Rademacher integration by parts with a compactly supported C1 weight. -/
theorem compact_ibp {f g : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g) (v : E) :
    (∫ x, fderiv ℝ f x v * g x) = -(∫ x, f x * fderiv ℝ g x v) := by
  obtain ⟨D,hgLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgK hg one_ne_zero
  calc
    _ = ∫ x, lineDeriv ℝ f x v * g x := by
      apply integral_congr_ae
      filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
      rw [hx.lineDeriv_eq_fderiv]
    _ = ∫ x, lineDeriv ℝ g x (-v) * f x := hf.integral_lineDeriv_mul_eq hgLip hgK v
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [(hg.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg]
        ring

/-- Integrability of the weighted derivative follows from the Lipschitz bound. -/
theorem integrable_density_fderiv {f ρ : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hρ : Integrable ρ volume) (v : E) : Integrable (fun x => ρ x * fderiv ℝ f x v) volume := by
  apply hρ.mul_bdd (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  have hn : ‖fderiv ℝ f x‖ ≤ (K:ℝ) :=
    norm_fderiv_le_of_lip' ℝ K.property (Eventually.of_forall fun y => hf.norm_sub_le y x)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg v))

/-- Integration by parts against a C1 density, under exactly the integrability
needed for the main and boundary terms. The observable need only be Lipschitz. -/
theorem density_ibp {f ρ : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hρ : ContDiff ℝ 1 ρ) (hρi : Integrable ρ volume)
    (hfρ : Integrable (fun x => f x*ρ x) volume) (v : E)
    (hfdρ : Integrable (fun x => f x*fderiv ℝ ρ x v) volume) :
    (∫ x, ρ x*fderiv ℝ f x v) = -(∫ x, f x*fderiv ℝ ρ x v) := by
  have hlefti := integrable_density_fderiv hf hρi v
  have he (n : ℕ) :
      (∫ x, (ρ x*fderiv ℝ f x v)*smoothCutoff n x) =
        -((∫ x, (f x*fderiv ℝ ρ x v)*smoothCutoff n x) +
          (∫ x, (f x*ρ x)*fderiv ℝ (smoothCutoff n) x v)) := by
    let g : E → ℝ := fun x => ρ x*smoothCutoff n x
    have hg : ContDiff ℝ 1 g := hρ.mul (smoothCutoff_contDiff n)
    have hgK : HasCompactSupport g := (smoothCutoff_hasCompactSupport n).mul_left
    have hd (x : E) : fderiv ℝ g x v =
        fderiv ℝ ρ x v*smoothCutoff n x + ρ x*fderiv ℝ (smoothCutoff n) x v := by
      dsimp only [g]
      erw [fderiv_mul (hρ.differentiable one_ne_zero x)
        ((smoothCutoff_contDiff n (k := 1)).differentiable one_ne_zero x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    calc
      _ = ∫ x, fderiv ℝ f x v*g x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by dsimp only [g]; ring
      _ = -(∫ x, f x*fderiv ℝ g x v) := compact_ibp hf hg hgK v
      _ = _ := by
        congr 1
        simp_rw [hd, mul_add, ← mul_assoc]
        exact integral_add (integrable_mul_smoothCutoff hfdρ n)
          (integrable_mul_fderiv_smoothCutoff hfρ n v)
  have hl := integral_mul_smoothCutoff_tendsto hlefti
  have hr := ((integral_mul_smoothCutoff_tendsto hfdρ).add
    (integral_mul_fderiv_smoothCutoff_tendsto hfρ v)).neg
  simp only [add_zero] at hr
  have heq := funext he
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

set_option synthInstance.maxHeartbeats 200000 in
/-- The score form of integration by parts for a smooth log density and a
Lipschitz observable. -/
theorem potential_ibp {f V : E → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hV : ContDiff ℝ 1 V) (hρi : Integrable (fun x => Real.exp (-V x)) volume)
    (hfρ : Integrable (fun x => f x*Real.exp (-V x)) volume) (v : E)
    (hscore : Integrable (fun x => Real.exp (-V x)*f x*fderiv ℝ V x v) volume) :
    (∫ x, Real.exp (-V x)*fderiv ℝ f x v) =
      ∫ x, Real.exp (-V x)*f x*fderiv ℝ V x v := by
  have hρ : ContDiff ℝ 1 (fun x => Real.exp (-V x)) := hV.neg.exp
  have hd (x : E) : fderiv ℝ (fun x => Real.exp (-V x)) x v =
      -(Real.exp (-V x)*fderiv ℝ V x v) := by
    have hh : HasFDerivAt (fun x => Real.exp (-V x))
        (Real.exp (-V x) • -fderiv ℝ V x) x := by
      simpa only [Pi.neg_apply] using
        ((hV.differentiable one_ne_zero x).hasFDerivAt.neg.exp)
    rw [hh.fderiv]
    simp only [smul_apply, neg_apply, smul_eq_mul, mul_neg]
  have hi : Integrable (fun x => f x*fderiv ℝ (fun x => Real.exp (-V x)) x v) volume := by
    simp_rw [hd]
    have hh := hscore.neg
    change Integrable (fun x => -(Real.exp (-V x)*f x*fderiv ℝ V x v)) volume at hh
    convert hh using 1
    funext x
    ring
  have hh := density_ibp hf hρ hρi hfρ v hi
  simp_rw [hd, mul_neg, ← mul_assoc] at hh
  rw [integral_neg, neg_neg] at hh
  simpa only [mul_comm (f _) (Real.exp _)] using hh

end Submission.Obl.Root.LipschitzDensityIBP
