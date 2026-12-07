import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.Obl.Configuration__existsClutchingPropagator.Geometry
import Submission.Lib.ClutchingCylinder

/- Adapted from this LOT tree, o020, x0089 at 7a6c56e, ExteriorChord.lean. -/

/-!
# Changing the endpoint displacement used for the exterior chord

The interpolation of the two endpoint maps need only be nonzero at large
separation. All displacements are bounded, so one cutoff in the chord length
suffices for every base point and every interpolation time.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord

open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__existsClutchingPropagator
open Function Filter Set NormedSpace
open scoped ContDiff Topology unitInterval

noncomputable section

structure Displacement where
  shift : Base × E → E
  smooth : ContDiff ℝ ∞ shift
  bound : ℝ
  bounded : ∀ q ∈ square, ∀ x, ‖shift (q,x)‖ ≤ bound
  radius : ℝ
  supported : ∀ q ∈ square, ∀ x : E, radius < ‖x‖ → shift (q,x) = 0

theorem Displacement.bound_nonneg (D : Displacement) : 0 ≤ D.bound :=
  (norm_nonneg _).trans (D.bounded (0,0) (by norm_num [square]) 0)

def frozen (p : SmoothLoop) : Displacement where
  shift z := z.1.1 • (p.motion (z.1.2,z.2) - z.2)
  smooth := (contDiff_fst.comp contDiff_fst).smul
    ((p.smooth_motion.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd)
  bound := 2
  bounded q hq x := by
    rw [norm_smul,Real.norm_of_nonneg hq.1.1]
    exact (mul_le_mul_of_nonneg_left (motion_bound p ⟨q.2,hq.2⟩ x) hq.1.1).trans (by linarith [hq.1.2])
  radius := 1
  supported q hq x hx := by
    obtain ⟨r,hr,h⟩ := p.collar
    rw [(h q hq x (hr.trans hx)).1,sub_self,smul_zero]

abbrev PairFamily := ℝ × PairChart
abbrev PolarFamily := ℝ × PolarChart

def chord (D : Displacement) (z : PairChart) : E :=
  (z.2.2 + D.shift (z.1,z.2.2)) - (z.2.1 + D.shift (z.1,z.2.1))

theorem chord_frozen (p : SmoothLoop) : chord (frozen p) = exteriorDifference p := rfl

theorem smooth_chord (D : Displacement) : ContDiff ℝ ∞ (chord D) := by
  have hx := D.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd) :
    ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1,z.2.1)))
  have hy := D.smooth.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd) :
    ContDiff ℝ ∞ (fun z : PairChart ↦ (z.1,z.2.2)))
  exact ((contDiff_snd.comp contDiff_snd).add hy).sub ((contDiff_fst.comp contDiff_snd).add hx)

def baseVector (D : Displacement) (z : PairFamily) : E := chord D z.2

def blend (D G : Displacement) (b : ℝ) (z : PairChart) : E :=
  chord D z + b • (chord G z - chord D z)

theorem smooth_blend (D G : Displacement) : ContDiff ℝ ∞ (fun z : PairFamily ↦ blend D G z.1 z.2) :=
  ((smooth_chord D).comp contDiff_snd).add
    (contDiff_fst.smul (((smooth_chord G).comp contDiff_snd).sub ((smooth_chord D).comp contDiff_snd)))

def threshold (D G : Displacement) : ℝ := 6 * max D.bound G.bound + 1

theorem threshold_pos (D G : Displacement) : 0 < threshold D G := by
  dsimp [threshold]
  linarith [D.bound_nonneg,le_max_left D.bound G.bound]

def weight (D G : Displacement) (ρ : ℝ) : ℝ :=
  Real.smoothTransition (ρ-threshold D G-1)

theorem smooth_weight (D G : Displacement) : ContDiff ℝ ∞ (weight D G) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)

theorem weight_zero {D G : Displacement} {ρ : ℝ} (h : ρ ≤ threshold D G + 1) : weight D G ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem weight_one {D G : Displacement} {ρ : ℝ} (h : threshold D G + 2 ≤ ρ) : weight D G ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem blend_ne_zero (D G : Displacement) {z : PairChart} (hq : z.1 ∈ square) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (h : threshold D G < ‖z.2.2-z.2.1‖) : blend D G b z ≠ 0 := by
  let M := max D.bound G.bound
  let err (F : Displacement) := F.shift (z.1,z.2.2) - F.shift (z.1,z.2.1)
  have herr (F : Displacement) (hF : F.bound ≤ M) : ‖err F‖ ≤ 2*M :=
    (norm_sub_le _ _).trans (by linarith [F.bounded _ hq z.2.1,F.bounded _ hq z.2.2])
  have hD := herr D (le_max_left ..)
  have hG := herr G (le_max_right ..)
  have hw : ‖b • (err G - err D)‖ ≤ 4*M := by
    rw [norm_smul,Real.norm_of_nonneg hb.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans
      ((norm_sub_le _ _).trans (by linarith))
  have hv : blend D G b z = (z.2.2-z.2.1) + (err D + b • (err G-err D)) := by
    dsimp [blend,chord,err]
    module
  intro hn
  have he : z.2.2-z.2.1 = -(err D + b • (err G-err D)) := eq_neg_of_add_eq_zero_left (hv.symm.trans hn)
  rw [he,norm_neg] at h
  have H := norm_add_le (err D) (b • (err G-err D))
  change 6*M+1 < _ at h
  linarith

def radius (z : PairChart) : ℝ := ‖z.2.2-z.2.1‖

def pairVector (D G : Displacement) (z : PairFamily) : E :=
  blend D G (z.1 * weight D G (radius z.2)) z.2

def toPair (z : PolarChart) : PairChart := (z.1,z.2.1,z.2.1 + z.2.2.1 • z.2.2.2)

theorem smooth_toPair : ContDiff ℝ ∞ toPair := by unfold toPair; fun_prop

def polarVector (D G : Displacement) (z : PolarFamily) : E :=
  blend D G (z.1 * weight D G z.2.2.2.1) (toPair z.2)

def polarBase (D : Displacement) (z : PolarFamily) : E := chord D (toPair z.2)

theorem smooth_polarVector (D G : Displacement) : ContDiff ℝ ∞ (polarVector D G) := by
  apply (smooth_blend D G).comp
    ((contDiff_fst.mul ((smooth_weight D G).comp ?_)).prodMk (smooth_toPair.comp contDiff_snd))
  fun_prop

theorem smooth_polarBase (D : Displacement) : ContDiff ℝ ∞ (polarBase D) :=
  (smooth_chord D).comp (smooth_toPair.comp contDiff_snd)

theorem smooth_pairVector (D G : Displacement) {z : PairFamily} (hz : z.2.2.1 ≠ z.2.2.2) :
    ContDiffAt ℝ ∞ (pairVector D G) z := by
  have hd : ContDiff ℝ ∞ (fun y : PairFamily ↦ y.2.2.2-y.2.2.1) := by fun_prop
  exact (smooth_blend D G).contDiffAt.comp z
    ((contDiffAt_fst.mul ((smooth_weight D G).contDiffAt.comp z (hd.contDiffAt.norm ℝ
      (sub_ne_zero.mpr hz.symm)))).prodMk contDiffAt_snd)

theorem toPair_pairPolar (z : PairChart) : toPair (pairPolar z) = z := by
  simp [toPair,pairPolar,norm_smul_normalize]

theorem polarVector_short (D G : Displacement) {z : PolarFamily}
    (hz : z.2.2.2.1 < threshold D G + 1) :
    polarVector D G =ᶠ[𝓝 z] polarBase D := by
  have hc : Continuous (fun z : PolarFamily ↦ z.2.2.2.1) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt_const hz] with w hw
  simp [polarVector,polarBase,blend,weight_zero hw.le]

theorem pairVector_short (D G : Displacement) {z : PairFamily}
    (hz : radius z.2 < threshold D G + 1) :
    pairVector D G =ᶠ[𝓝 z] baseVector D := by
  have hc : Continuous (fun z : PairFamily ↦ radius z.2) := by unfold radius; fun_prop
  filter_upwards [hc.continuousAt.eventually_lt_const hz] with w hw
  simp [pairVector,baseVector,blend,weight_zero hw.le]

theorem bweight_mem (D G : Displacement) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ρ : ℝ) :
    a * weight D G ρ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) ha.2).trans (Real.smoothTransition.le_one _)⟩

theorem polarVector_long (D G : Displacement) {z : PolarFamily} (ha : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hu : ‖z.2.2.2.2‖ = 1) (hr : threshold D G < z.2.2.2.1) :
    polarVector D G z ≠ 0 ∧ polarBase D z ≠ 0 := by
  have hρ : threshold D G < ‖(toPair z.2).2.2-(toPair z.2).2.1‖ := by
    simpa [toPair,norm_smul,hu,Real.norm_of_nonneg ((threshold_pos D G).trans hr).le] using hr
  refine ⟨blend_ne_zero D G (z := toPair z.2) hq (bweight_mem _ _ ha _) hρ,?_⟩
  have hh := blend_ne_zero D G (z := toPair z.2) hq (left_mem_Icc.mpr zero_le_one) hρ
  simpa [blend,polarBase] using hh

theorem pairVector_long (D G : Displacement) {z : PairFamily} (ha : z.1 ∈ Icc (0 : ℝ) 1)
    (hq : z.2.1 ∈ square) (hr : threshold D G < radius z.2) :
    pairVector D G z ≠ 0 ∧ baseVector D z ≠ 0 := by
  refine ⟨blend_ne_zero D G hq (bweight_mem _ _ ha _) hr,?_⟩
  simpa [baseVector,blend] using
    (blend_ne_zero D G hq (left_mem_Icc.mpr zero_le_one) hr)

def swap (z : PairFamily) : PairFamily := (z.1,z.2.1,z.2.2.swap)

theorem smooth_swap : ContDiff ℝ ∞ swap :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))

theorem pairVector_swap (D G : Displacement) :
    pairVector D G ∘ swap = fun z ↦ -(pairVector D G z) := by
  funext z
  simp only [Function.comp_apply,pairVector,swap,radius,Prod.swap,blend,chord,← norm_neg (z.2.2.1-z.2.2.2),neg_sub]
  module

theorem baseVector_swap (D : Displacement) : baseVector D ∘ swap = fun z ↦ -(baseVector D z) := by
  funext z
  simp [Function.comp_apply,baseVector,swap,chord]

def farRadius (D G : Displacement) (R : ℝ) : ℝ :=
  max R (max D.radius G.radius) + threshold D G + 3

theorem farRadius_gt (D G : Displacement) (R : ℝ) : R < farRadius D G R := by
  unfold farRadius
  linarith [le_max_left R (max D.radius G.radius),threshold_pos D G]

theorem pairVector_far (D G : Displacement) (R : ℝ) {z : PairFamily} (hq : z.2.1 ∈ square)
    (hz : farRadius D G R < max ‖z.2.2.1‖ ‖z.2.2.2‖) : pairVector D G z = blend D G z.1 z.2 := by
  by_cases h : threshold D G + 2 ≤ radius z.2
  · simp [pairVector,weight_one h]
  let x := z.2.2.1
  let y := z.2.2.2
  have ht : ‖x‖ ≤ ‖y‖ + ‖y-x‖ := by simpa [norm_sub_rev x y] using norm_sub_le y (y-x)
  have hu : ‖y‖ ≤ ‖x‖ + ‖y-x‖ := by simpa using norm_add_le x (y-x)
  have hc : max D.radius G.radius < ‖x‖ ∧ max D.radius G.radius < ‖y‖ := by
    change ¬ _ ≤ ‖y-x‖ at h
    change max R (max D.radius G.radius) + threshold D G + 3 < max ‖x‖ ‖y‖ at hz
    rcases lt_max_iff.mp hz with hy | hy <;> constructor <;>
      linarith [le_max_right R (max D.radius G.radius)]
  have he : chord G z.2 = chord D z.2 := by
    change y + G.shift (z.2.1,y) - (x + G.shift (z.2.1,x)) = y + D.shift (z.2.1,y) - (x + D.shift (z.2.1,x))
    simp [G.supported _ hq _ ((le_max_right ..).trans_lt hc.1),
      G.supported _ hq _ ((le_max_right ..).trans_lt hc.2),D.supported _ hq _ ((le_max_left ..).trans_lt hc.1),
      D.supported _ hq _ ((le_max_left ..).trans_lt hc.2)]
  simp [pairVector,blend,he]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem pull_eq_nearWithin (A : ThreeForm Y) {f g : X → Y} {S : Set X} {z : X}
    (hz : z ∈ S) (hu : UniqueDiffWithinAt ℝ S z) (he : f =ᶠ[𝓝[S] z] g)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) : pull f A z = pull g A z := by
  have hp := he.self_of_nhdsWithin hz
  have hd := he.fderivWithin_eq (𝕜 := ℝ) hp
  rw [hf.fderivWithin hu,hg.fderivWithin hu] at hd
  simp only [pull,hp,hd]

theorem pull_pairVector_far (D G : Displacement) (R : ℝ) {z : PairFamily} (hq : z.2.1 ∈ square)
    (hn : z.2.2.1 ≠ z.2.2.2) (hz : farRadius D G R < max ‖z.2.2.1‖ ‖z.2.2.2‖) :
    pull (pairVector D G) DiskAngular.normalizedAngular z =
      pull (fun w : PairFamily ↦ blend D G w.1 w.2) DiskAngular.normalizedAngular z := by
  let S : Set PairFamily := univ ×ˢ (square ×ˢ univ)
  have hs : z ∈ S := ⟨trivial,hq,trivial⟩
  apply pull_eq_nearWithin _ hs
    ((uniqueDiffOn_univ.prod (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)).prod
      uniqueDiffOn_univ)) z hs) _ ((smooth_pairVector D G hn).differentiableAt (by simp))
    ((smooth_blend D G).differentiable (by simp) _)
  have hc : Continuous (fun w : PairFamily ↦ max ‖w.2.2.1‖ ‖w.2.2.2‖) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt hz)] with w hw hf
  exact pairVector_far D G R hw.2.1 hf

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod.ExteriorChord
