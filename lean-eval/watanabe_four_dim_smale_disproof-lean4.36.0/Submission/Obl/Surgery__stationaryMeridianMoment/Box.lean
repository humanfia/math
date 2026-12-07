import Submission.Obl.Surgery__stationaryMeridianMoment.ProductForm
import Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes.Faces

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Box

open Submission.Lib.SurgeryVertex
open Submission.Lib.CubicalGraphStokes
open Submission.Obl.Configuration__tetrahedronIntegralProduct.WeightedStokes
  (hasFDerivAt_insert face_pullback)
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.Prism
open MeridianForm MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {n : ℕ}

def face (i : Fin (n+1)) (t : ℝ) (x : Local n) : Local (n+1) := i.insertNth t x

def slice (H : Local (n+1) → Target) (i : Fin (n+1)) (t : ℝ) := H ∘ face i t

def value (f : Local 4 → Target) (x : Local 4) := pull f form x coordinateFrame

def integral (a b : Local 4) (f : Local 4 → Target) := ∫ x in Icc a b, value f x

theorem smooth_face (i : Fin (n+1)) (c : ℝ) : ContDiff ℝ ∞ (face i c) := by
  apply contDiff_pi.mpr
  intro j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simpa only [face,Fin.insertNth_apply_same] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Local n ↦ c))
  · simp only [face, Fin.insertNth_apply_succAbove]
    fun_prop

theorem on_face (H : Local 5 → Target) (hH : ContDiff ℝ ∞ H) (i : Fin 5) (c : ℝ) (x : Local 4) :
    pull H form (face i c x) (i.removeNth coordinateFrame) = value (slice H i c) x := by
  rw [← face_pullback i c x (A := pull H form (face i c x))]
  change pull (face i c) (pull H form) x coordinateFrame = _
  rw [pull_comp (f := face i c) form (hasFDerivAt_insert i c x).differentiableAt (hH.differentiable (by simp) _)]
  rfl

theorem face_integral (a b : Local 5) (H : Local 5 → Target) (hH : ContDiff ℝ ∞ H)
    (i : Fin 5) (c : ℝ) :
    faceIntegral a b (pull H form) i c =
      integral (i.removeNth a) (i.removeNth b) (slice H i c) := by
  apply setIntegral_congr_fun measurableSet_Icc
  exact fun x _ ↦ on_face H hH i c x

/-- Integrals on the two ends of a prism agree when each pair of lateral
faces contributes equally to its oriented boundary. -/
theorem transport {a b : Local 5} (hab : a ≤ b) (H : Local 5 → Target) (hH : ContDiff ℝ ∞ H)
    (closed : ∀ x ∈ Icc a b, extDeriv (pull H form) x = 0)
    (sides : ∀ i : Fin 4, integral (i.succ.removeNth a) (i.succ.removeNth b)
      (slice H i.succ (b i.succ)) = integral (i.succ.removeNth a) (i.succ.removeNth b)
      (slice H i.succ (a i.succ))) :
    integral ((0 : Fin 5).removeNth a) ((0 : Fin 5).removeNth b) (slice H 0 (b 0)) =
    integral ((0 : Fin 5).removeNth a) ((0 : Fin 5).removeNth b) (slice H 0 (a 0)) := by
  have hs (x : Local 5) := smooth_pull (hH.contDiffAt (x := x)) smooth_form.contDiffAt
  have h := box_stokes_closed a b hab (pull H form)
    (fun x _ ↦ (hs x).continuousAt.continuousWithinAt) (fun x hx ↦
      ⟨(hs x).differentiableAt (by simp), closed x ⟨fun j ↦ (hx j trivial).1.le,
        fun j ↦ (hx j trivial).2.le⟩⟩)
  simp only [face_integral a b H hH, Fin.sum_univ_succ, sides, sub_self, mul_zero,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul] at h
  exact sub_eq_zero.mp h

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem zero_through {k : ℕ} (a : Form Target k) {f : X → Target} {x : X}
    {g : X → Y} {h : Y → Target} (hd : Module.finrank ℝ Y < k)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x))
    (he : f =ᶠ[𝓝 x] h ∘ g) : pull f a x = 0 := by
  have hz : pull h a (g x) = 0 := vanish_of_dim hd _
  have hx : pull f a x = pull (h ∘ g) a x := by
    unfold pull
    rw [he.eq_of_nhds, he.fderiv_eq]
  rw [hx, ← pull_comp a hg hh]
  exact pull_eq_zero hz

theorem closed_through {f : X → Target} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    {g : X → Y} {h : Y → Target} (hd : Module.finrank ℝ Y < 5)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (g x))
    (he : f =ᶠ[𝓝 x] h ∘ g) : extDeriv (pull f form) x = 0 := by
  rw [extDeriv_pull hf smooth_form.contDiffAt]
  exact zero_through _ hd hg hh he

theorem value_zero {f : Local 4 → Target} {x : Local 4} {g : Local 4 → Y} {h : Y → Target}
    (hd : Module.finrank ℝ Y < 4) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h (g x)) (he : f =ᶠ[𝓝 x] h ∘ g) : value f x = 0 := by
  rw [value, zero_through form hd hg hh he]
  rfl

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Box
