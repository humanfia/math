import Submission.Obl.Clifford__prescribedLocalStep.Test

/-! # Uniform exclusion on compact families of profiles

The two small parameters are the amplitude e and the ratio d of the
total shift to the amplitude. The remaining real parameters, the scale
ratio l/e² and the path parameter θ, range over the closed unit square. -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordJacobi (Point Q space point_ne)
open Submission.Lib.CliffordGauge (InBall StrictBall JetBounds)
open Submission.Obl.Clifford__continueProfile
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep

variable {H V : Profile} {f : Scalar} {t : ℝ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {A : B → Profile} {x : B} {q : B → Point}

open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected DetectsAtZero Clear Allowed samples)

variable [CompleteSpace B] {K W : Set B}

def square : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem uniform_detection (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (hd : DetectsAtZero f t H) (ha : Smooth A) (hk : IsCompact K) (hw : IsCompact W)
    (hv : ∀ a ∈ W, Variation (A a) ∧ Moves H (A a)) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ square ×ˢ K ×ˢ W,
      Detected f t H (z.1.1*y.1^2) (z.1.2*(y.1*y.2)) (1-z.1.2)
        (H + y.1 • A z.2.1) (A z.2.2) := by
  apply uniform ((isCompact_Icc.prod isCompact_Icc).prod (hk.prod hw))
  rintro ⟨⟨r,θ⟩,a,w⟩ ⟨_,_,hw'⟩
  let P := (ℝ × ℝ) × (ℝ × ℝ) × B × B
  let x : P := ((0,0),(r,θ),a,w)
  let D (z : P × ℝ) := (H + z.1.1.1 • A z.1.2.2.1) + z.2 • A z.1.2.2.2
  let l (z : P × ℝ) := z.1.2.1.1*z.1.1.1^2 + z.2^2
  let u (z : P × ℝ) := z.1.2.1.2*(z.1.1.1*z.1.1.2)
  let b (z : P × ℝ) := 1 - z.1.2.1.2
  have cD : Smooth D := by
    have cv := (ha.reparam (f := fun z : P × ℝ => z.1.2.2.1) (by unfold P; fun_prop)).smul
      (f := fun z => z.1.1.1) (by unfold P; fun_prop)
    have cw := (ha.reparam (f := fun z : P × ℝ => z.1.2.2.2) (by unfold P; fun_prop)).smul
      contDiff_snd
    exact ((smooth_const hh).add cv).add cw
  have e := (test_path (x := x) (c := 1) (r := 1-θ) (l := l) (u := u) (b := b)
    hf hh he hd cD (by unfold l; unfold P; fun_prop) (by unfold u; unfold P; fun_prop) (by unfold b; unfold P; fun_prop)
    (hv _ hw').1 (hv _ hw').2 (by simp [D,x]) (by simp [l,u,b,x])).1
  exact e

theorem uniform_exclusion (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (hd : DetectsAtZero f t H) (ha : Smooth A) (hw : IsCompact W)
    (hv : ∀ a ∈ W, Variation (A a) ∧ Moves H (A a)) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (0,0), ∀ z ∈ square ×ˢ W,
      OnPath f t H (z.1.1*y.1^2) (z.1.2*(y.1*y.2)) (1-z.1.2)
        (H + y.1 • A z.2) → y.1 = 0 := by
  apply uniform ((isCompact_Icc.prod isCompact_Icc).prod hw)
  rintro ⟨⟨r,θ⟩,w⟩ ⟨_,hw'⟩
  let P := ℝ × (ℝ × ℝ) × B
  let x : P := (0,(r,θ),w)
  let D (z : P × ℝ) := H + z.2 • A z.1.2.2
  let l (z : P × ℝ) := z.1.2.1.1*z.2^2
  let u (z : P × ℝ) := z.1.2.1.2*(z.2*z.1.1)
  let b (z : P × ℝ) := 1 - z.1.2.1.2
  have cD : Smooth D := (smooth_const hh).add
    ((ha.reparam (f := fun z : P × ℝ => z.1.2.2) (by unfold P; fun_prop)).smul contDiff_snd)
  have e := (test_path (x := x) (c := r) (r := 1-θ) (l := l) (u := u) (b := b)
    hf hh he hd cD (by unfold l; unfold P; fun_prop) (by unfold u; unfold P; fun_prop) (by unfold b; unfold P; fun_prop)
    (hv _ hw').1 (hv _ hw').2 (fun _ => rfl) (by simp [l,u,b,x])).2
  let perm (z : (ℝ × ℝ) × (ℝ × ℝ) × B) : P × ℝ := ((z.1.2,z.2),z.1.1)
  have ht : Tendsto perm (𝓝 ((0,0),(r,θ),w)) (𝓝 (x,0)) :=
    (show Continuous perm by unfold perm; unfold P; fun_prop).continuousAt
  filter_upwards [ht.eventually e] with z hz h
  refine hz ?_ h
  simpa only [l,u,b,D,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_smul,add_zero]
    using on_zero he (1-(perm z).1.2.1.2)

end Submission.Obl.Clifford__prescribedLocalStep
