import Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugeModes
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ScalarRow
import Submission.Obl.Weinstein__perturbedRampUpperLimit.SpatialPath

/-! # The time-dependent real gauge angle and its extended connection -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugePath

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open VariationHilbert HessianGradient SpectralBands MeasureTheory Set UniformSpace
open scoped Manifold ContDiff Interval RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

local notation "A" => operator g hu 0 0

variable (b : DiscreteSpectral.Resolution (operator g hu 0 0))

omit [I.Boundaryless] [T2Space M] in
private theorem synthesis (s : Finset b.Index) (f : b.Index → ℝ) (L : Domain g →ₗ[ℝ] Domain g) (x : M) :
    field g (L (ModeSum.sum b s f)) x = ∑ i ∈ s, f i • field g (L (b.vector i)) x := by
  simp [ModeSum.sum,map_sum,Finset.sum_apply,Pi.smul_apply]

omit [I.Boundaryless] [T2Space M] in
private theorem smooth_synthesis (s : Finset b.Index) {f : b.Index → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (L : Domain g →ₗ[ℝ] Domain g) :
    TimePath.Smooth I (fun p : ℝ × M => field g (L (ModeSum.sum b s (fun i => f i p.1))) p.2) := by
  simp_rw [synthesis]
  exact ContMDiff.sum (fun i _ => ((hf i).contMDiff.comp contMDiff_fst).smul
    ((field_smooth g (L (b.vector i))).comp contMDiff_snd))

omit [I.Boundaryless] [T2Space M] in
private theorem deriv_synthesis (s : Finset b.Index) {f d : b.Index → ℝ → ℝ}
    (hf : ∀ i t, HasDerivAt (f i) (d i t) t) (L : Domain g →ₗ[ℝ] Domain g) (t : ℝ) (x : M) :
    HasDerivAt (fun r => field g (L (ModeSum.sum b s (fun i => f i r))) x)
      (field g (L (ModeSum.sum b s (fun i => d i t))) x) t := by
  simp_rw [synthesis]
  exact HasDerivAt.fun_sum (fun i _ => (hf i t).smul_const (field g (L (b.vector i)) x))

variable {b} {X : ℝ → Domain g} {l r : ℝ} (C : GaugeModes.Correction b X l r)

def angle (p : ℝ × M) := (field g (C.angle p.1) p.2).2.2
def scalar (p : ℝ × M) := (field g (C.velocity p.1) p.2).2.2

omit [I.Boundaryless] [T2Space M] in
theorem smooth_angle : TimePath.Smooth I (angle g hu C) :=
  gaugePart.contDiff.contMDiff.comp (smooth_synthesis g hu b C.modes C.smoothχ LinearMap.id)

omit [I.Boundaryless] [T2Space M] in
theorem smooth_scalar : TimePath.Smooth I (scalar g hu C) :=
  gaugePart.contDiff.contMDiff.comp (smooth_synthesis g hu b C.modes C.smoothz LinearMap.id)

omit [I.Boundaryless] [T2Space M] in
theorem d_angle (t : ℝ) (x : M) : HasDerivAt (fun s => angle g hu C (s,x)) (scalar g hu C (t,x)) t :=
  gaugePart.hasFDerivAt.comp_hasDerivAt t (deriv_synthesis g hu b C.modes C.dχ LinearMap.id t x)

omit [I.Boundaryless] [T2Space M] in
theorem d_scalar (t : ℝ) (x : M) :
    HasDerivAt (fun s => scalar g hu C (s,x)) (field g (C.acceleration t) x).2.2 t :=
  gaugePart.hasFDerivAt.comp_hasDerivAt t (deriv_synthesis g hu b C.modes
    (fun i r => ((C.smoothz i).differentiable (by simp) r).hasDerivAt) LinearMap.id t x)

/-- The form row is translated by the spatial gradient of the scalar
angle. Its time component is the time derivative of the angle. -/
def shifted (t : ℝ) : Domain g := X t - A (ScalarRow.project g (C.angle t)) + ScalarRow.project g (C.velocity t)

omit [I.Boundaryless] [T2Space M] in
theorem shifted_value (t : ℝ) (x : M) : field g (shifted g hu C t) x =
    ((fun j => (field g (X t) x).1 j + g.frame.deriv j (fun y => angle g hu C (t,y)) x),
      (field g (X t) x).2.1,(field g (X t) x).2.2+scalar g hu C (t,x)) := by
  simp only [shifted,map_add,map_sub,Pi.add_apply,Pi.sub_apply,ScalarRow.action_value,ScalarRow.value]
  refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)
  · change (field g (X t) x).1 j - (-g.frame.deriv j (fun y => angle g hu C (t,y)) x) + (0 : ℝ) = _
    rw [add_zero,sub_neg_eq_add]
  · change _ - 0 + 0 = _
    abel
  · change _ - 0 + _ = _
    rw [sub_zero]
    rfl

omit [I.Boundaryless] [T2Space M] in
theorem smooth_shifted (hX : TimePath.Smooth I (fun p : ℝ × M => field g (X p.1) p.2)) :
    TimePath.Smooth I (fun p : ℝ × M => field g (shifted g hu C p.1) p.2) := by
  exact (hX.sub (smooth_synthesis g hu b C.modes C.smoothχ ((A).comp (ScalarRow.project g)))).add
    (smooth_synthesis g hu b C.modes C.smoothz (ScalarRow.project g))

/-- The scalar equation after gauge change has only a spectral truncation error. -/
theorem scalar_equation (t : ℝ) (x : M) :
    TimePath.dt (scalar g hu C) (t,x) + (field g (A (shifted g hu C t)) x).2.2 =
      (field g (A (X t) - ModeSum.sum b C.modes (ModeSum.coeff b (A (X t)))) x).2.2 := by
  have hc := congrArg (fun v => (field g v x).2.2) (C.equation (operator_symmetric g hu 0 0) t)
  rw [map_sub,map_neg] at hc
  change (field g (C.acceleration t) x).2.2 - (field g (A (A (C.angle t))) x).2.2 = -_ at hc
  rw [show TimePath.dt (scalar g hu C) (t,x) = _ from (d_scalar g hu C t x).deriv]
  simp only [shifted,map_add,map_sub,Pi.add_apply,Pi.sub_apply]
  rw [ScalarRow.action_value]
  have sqrow : (field g (A (A (C.angle t))) x).2.2 =
      (field g (A (A (ScalarRow.project g (C.angle t)))) x).2.2 := scalar_row_square g hu (C.angle t) x
  rw [sqrow] at hc
  change _ + ((field g (A (X t)) x).2.2 -
    (field g (A (A (ScalarRow.project g (C.angle t)))) x).2.2 + 0) = _-_
  linarith only [hc]

theorem norm_shifted_sq {G : ℝ} (hG : 0 ≤ G) (hb : ∀ i, |(b.value i)⁻¹| ≤ G) (t : ℝ) :
    ‖shifted g hu C t‖^2 ≤ 12 * ‖X t‖^2 +
      3*G^2*(‖C.acceleration t‖^2+‖A (C.velocity t)‖^2) := by
  have hA := (ScalarRow.norm_action_project g hu (C.angle t)).trans (C.norm_action_angle hG hb t)
  have hz := (ScalarRow.norm_project g (C.velocity t)).trans (C.norm_velocity hG hb t)
  have h : ‖shifted g hu C t‖ ≤ (2*‖X t‖ + G*‖C.acceleration t‖) + G*‖A (C.velocity t)‖ := by
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le ..) le_rfl).trans
    linarith only [hA,hz]
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [e,sq_nonneg (2*‖X t‖-G*‖C.acceleration t‖),
    sq_nonneg (2*‖X t‖-G*‖A (C.velocity t)‖),sq_nonneg (G*‖C.acceleration t‖-G*‖A (C.velocity t)‖)]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugePath
