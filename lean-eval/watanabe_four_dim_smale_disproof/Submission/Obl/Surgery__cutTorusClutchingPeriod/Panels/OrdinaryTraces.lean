import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MixedAngular
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.LocalAngularData
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ExteriorPositions

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, OrdinaryTraces.lean. -/

/-! # Ordinary normalized angular traces as a fixed mixed angular form -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Submission.Lib.DiskGraphForms
open Set NormedSpace
open scoped ContDiff

noncomputable section

def constantAngular : ThreeForm (ℝ × E) := pull Prod.snd directionVolume

theorem smoothAt_constantAngular (x : ℝ × E) : ContDiffAt ℝ ∞ constantAngular x :=
  smoothAt_pull contDiffAt_snd ((contDiffAt_const (c := (2 * Real.pi ^ 2)⁻¹)).smul Submission.Lib.DiskAngular.fourVolume.curryLeft.contDiff.contDiffAt)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem constantAngular_ray {t : X → ℝ} {v : X → E} {x : X}
    (ht : DifferentiableAt ℝ t x) (hv : DifferentiableAt ℝ v x) (hn : v x ≠ 0) :
    pull (fun y ↦ (t y,normalize (v y))) constantAngular x = pull v Submission.Lib.DiskAngular.normalizedAngular x := by
  have h := ((AngularPullback.smooth_normalize hn).differentiableAt (by simp)).comp x hv
  exact (pull_comp_at directionVolume (ht.prodMk h) differentiableAt_snd).trans (AngularPullback.pull_angular_eq hv hn).symm

theorem angular_constantAngular {t : X → ℝ} {v : X → E} {x : X} (ht : DifferentiableAt ℝ t x)
    (hv : DifferentiableAt ℝ v x) : angular constantAngular t v x = pull v Submission.Lib.DiskAngular.normalizedAngular x := by
  by_cases hn : v x = 0
  · rw [MixedAngular.at_zero constantAngular hn]
    ext w
    simp [pull,Submission.Lib.DiskAngular.normalizedAngular,Submission.Lib.DiskAngular.angular,hn]
  · unfold angular
    simp only [Pi.smul_apply,Pi.add_apply]
    rw [constantAngular_ray ht hv hn,constantAngular_ray (v := fun y ↦ -v y) ht hv.neg (neg_ne_zero.mpr hn),AngularPullback.pull_angular_neg hn]
    rw [← two_smul ℝ,smul_smul]
    norm_num

theorem ExteriorPosition.exterior_of_ordinary {V : ExteriorPosition} {A : ThreeForm (ℝ × PolarChart)} {r : ℝ}
    (he : ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
      r < max ‖z.2.2.1‖ ‖z.2.2.2‖ → pairForm A z = pull V.chord Submission.Lib.DiskAngular.normalizedAngular z) :
    V.Exterior A constantAngular r := fun z ht hb hd hr ↦
  (he z ht hb hd hr).trans (angular_constantAngular differentiableAt_fst (V.smooth_chord.differentiable (by simp) _)).symm

theorem side_of_ordinary {A : ThreeForm (ℝ × PolarChart)} {side : ℝ → Base} {g : ℝ × E → E}
    (hg : ContDiff ℝ ∞ g) (h : SideTrace A side (g ∘ Prod.snd)) : Side A constantAngular side g := by
  intro z ht hb hd
  have hg₁ : ContDiff ℝ ∞ (fun y : ℝ × ℝ × E × E ↦ g (y.2.1,y.2.2.1)) := hg.comp (by fun_prop)
  have hg₂ : ContDiff ℝ ∞ (fun y : ℝ × ℝ × E × E ↦ g (y.2.1,y.2.2.2)) := hg.comp (by fun_prop)
  exact (h z ht hb hd).trans (angular_constantAngular differentiableAt_fst ((hg₂.sub hg₁).differentiable (by simp) _)).symm

theorem LocalAngularTraces.ofOrdinary {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hs : PairFormSymmetric A) (hcol : ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.2 ≠ 0 →
      pull (fun y : ℝ × PairChart ↦ (y.1,y.2.1,y.2.2.1,0,normalize y.2.2.2)) A z =
      pull (fun y : ℝ × PairChart ↦ p.frame (y.2.1,y.2.2.1) y.2.2.2) Submission.Lib.DiskAngular.normalizedAngular z)
    (h₁ : SideTrace A (fun t ↦ (0,t)) (fun z ↦ z.2.2))
    (h₂ : SideTrace A (fun t ↦ (1,t)) (fun z ↦ p.motion z.2))
    (h₃ : SideTrace A (fun t ↦ (t,0)) (fun z ↦ z.2.2))
    (h₄ : SideTrace A (fun t ↦ (t,1)) (fun z ↦ z.2.2)) : LocalAngularTraces p A constantAngular where
  smooth := hA
  symmetric := hs
  smooth_angular := fun _ _ _ _ ↦ smoothAt_constantAngular _
  collision z ht hb hd := by
    have hf := (p.smooth_frame.comp (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ × PairChart ↦ (y.2.1,y.2.2.1)))).clm_apply
      (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ × PairChart ↦ y.2.2.2))
    exact (hcol z ht hb hd).trans (angular_constantAngular differentiableAt_fst (hf.differentiable (by simp) _)).symm
  side i := by
    fin_cases i
    · exact side_of_ordinary contDiff_snd h₁
    · exact side_of_ordinary p.smooth_motion h₂
    · exact side_of_ordinary contDiff_snd h₃
    · exact side_of_ordinary contDiff_snd h₄

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
