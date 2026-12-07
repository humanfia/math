import Submission.Obl.Weinstein__perturbedRampUpperLimit.GaugePath
import Submission.Obl.Weinstein__hessianSpectralWindows.WeakChart

/-! # A smooth approximate Lorenz gauge with an integral bound on every inner slab -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.Lorenz

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert HessianGradient SpectralBands MeasureTheory Set UniformSpace
open scoped Manifold ContDiff Interval RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A real-valued gauge angle together with its smooth time derivative. -/
structure Angle (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  θ : ℝ × M → ℝ
  z : ℝ × M → ℝ
  hθ : TimePath.Smooth I θ
  hz : TimePath.Smooth I z
  derivative : ∀ t x, HasDerivAt (fun s => θ (s,x)) (z (t,x)) t

def Angle.translate (Q : Angle I M) (f : Frame I M) (B : ℝ × M → Fin 3 → ℝ) (p : ℝ × M) (j : Fin 3) :=
  B p j + f.deriv j (fun y => Q.θ (p.1,y)) p.2

def Angle.residual (Q : Angle I M) (f : Frame I M) (B : ℝ × M → Fin 3 → ℝ) (p : ℝ × M) :=
  TimePath.dt Q.z p + f.divergence (fun y => Q.translate f B (p.1,y)) p.2

omit [FiniteDimensional ℝ E] in
theorem Angle.smooth_translate (Q : Angle I M) (f : Frame I M) {B : ℝ × M → Fin 3 → ℝ}
    (hB : TimePath.Smooth I B) : TimePath.Smooth I (Q.translate f B) :=
  contMDiff_pi_module_iff.mpr fun j => ((contMDiff_pi_module_iff.mp hB) j).add (TimePath.smooth_space_deriv f Q.hθ j)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def mass (B : ℝ × M → Fin 3 → ℝ) (t : ℝ) := ∫ x, ∑ j, (B (t,x) j)^2 ∂g.vol

def Angle.mass (Q : Angle I M) (B : ℝ × M → Fin 3 → ℝ) (t : ℝ) :=
  ∫ x, (∑ j, (Q.translate g.frame B (t,x) j)^2) + (Q.z (t,x))^2 ∂g.vol

private def variation (B : ℝ × M → Fin 3 → ℝ) (p : ℝ × M) : Variation := (B p,0,0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem smooth_variation {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) :
    TimePath.Smooth I (variation B) := hB.prodMk_space contMDiff_const

omit [T2Space M] [I.Boundaryless] in
private theorem scalar_mass_le (v : Domain g) : (∫ x, (field g v x).2.2^2 ∂g.vol) ≤ ‖v‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (ScalarRow.norm_project g v) 2
  rw [norm_sq_eq g (ScalarRow.project g v)] at h
  simpa only [ScalarRow.value,fiberPair_self,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero,show (0:Spinor).1 = 0 from rfl,show (0:Spinor).2 = 0 from rfl,norm_zero,zero_add] using h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem variation_dt {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) (t : ℝ) (x : M) :
    TimePath.dt (variation B) (t,x) = (TimePath.dt B (t,x),0,0) := by
  exact ((TimePath.hasDerivAt_slice hB t x).prodMk (hasDerivAt_const t ((0:Spinor),(0:ℝ)))).deriv

omit [T2Space M] [I.Boundaryless] in
private theorem norm_variation {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) (t : ℝ) :
    ‖TimePath.sectionAt g (smooth_variation hB) t‖^2 = mass g B t := by
  rw [norm_sq_eq]
  change (∫ x, fiberPair (B (t,x),0,0) (B (t,x),0,0) ∂g.vol) = _
  simp [mass,fiberPair_self]

omit [T2Space M] [I.Boundaryless] in
private theorem norm_dt_variation {B : ℝ × M → Fin 3 → ℝ} (hB : TimePath.Smooth I B) (t : ℝ) :
    ‖TimePath.sectionAt g (TimePath.smooth_dt (smooth_variation hB)) t‖^2 = mass g (TimePath.dt B) t := by
  rw [norm_sq_eq]
  change (∫ x, fiberPair (TimePath.dt (variation B) (t,x)) (TimePath.dt (variation B) (t,x)) ∂g.vol) = _
  simp only [variation_dt hB,fiberPair_self,show (0:Spinor).1 = 0 from rfl,show (0:Spinor).2 = 0 from rfl,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  rfl

/-- For a smooth connection on a finite time interval and every positive
tolerance, a smooth real gauge makes the scalar equation uniformly small in
spatial L². On each inner interval its mass is controlled by the local mass of
the connection and the total kinetic energy on the outer interval. -/
theorem exists_angle : ∃ C ≥ (0:ℝ), ∀ {B : ℝ × M → Fin 3 → ℝ}, TimePath.Smooth I B →
    ∀ {l r ε : ℝ}, l < r → 0 < ε → ∃ Q : Angle I M,
      (∀ t ∈ Icc l r, (∫ x, (Q.residual g.frame B (t,x))^2 ∂g.vol) ≤ ε^2) ∧
      ∀ {l' r' : ℝ}, l ≤ l' → l' ≤ r' → r' ≤ r →
        (∫ t in l'..r', Q.mass g B t) ≤ 12 * (∫ t in l'..r', mass g B t) +
          C * ∫ t in l..r, mass g (TimePath.dt B) t := by
  let u : Configuration I M := ⟨a,frameExterior g.frame a,0⟩
  have hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor := contMDiff_const
  let A := operator g hu 0 0
  obtain ⟨b⟩ := hessian_resolution_of_weak_eigen g hu 0 0 (fun e W h => weakEigen_smooth_rep g 0 u 0 e hu h)
  obtain ⟨G,hG,hb⟩ := ModeSum.inverse_bound b
  refine ⟨3*G^2,by positivity,?_⟩
  intro B hB l r ε hlr hε
  let F := variation B
  have hF : TimePath.Smooth I F := smooth_variation hB
  let X := TimePath.sectionAt g hF
  let D := TimePath.sectionAt g (TimePath.smooth_dt hF)
  obtain ⟨C,hC⟩ := GaugeModes.exists_correction b (TimePath.smooth_L2 g hF)
    (TimePath.smooth_action_L2 g hu hF).continuous hlr hε
  let Q : Angle I M := ⟨GaugePath.angle g hu C,GaugePath.scalar g hu C,
    GaugePath.smooth_angle g hu C,GaugePath.smooth_scalar g hu C,GaugePath.d_angle g hu C⟩
  let U := GaugePath.shifted g hu C
  have hU (t x) : field g (U t) x = (Q.translate g.frame B (t,x),0,Q.z (t,x)) := by
    rw [show field g (U t) x = _ from GaugePath.shifted_value g hu C t x]
    exact Prod.ext rfl (Prod.ext rfl (zero_add _))
  have normU (t) : ‖U t‖^2 = Q.mass g B t := by
    rw [norm_sq_eq]
    simp only [hU,fiberPair_self,show (0:Spinor).1 = 0 from rfl,show (0:Spinor).2 = 0 from rfl,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    rfl
  refine ⟨Q,?_,?_⟩
  · intro t ht
    let R := A (X t) - ModeSum.sum b C.modes (ModeSum.coeff b (A (X t)))
    have eqR (x) : Q.residual g.frame B (t,x) = (field g R x).2.2 := by
      have eq := GaugePath.scalar_equation g hu C t x
      change TimePath.dt Q.z (t,x) + (field g (A (U t)) x).2.2 = (field g R x).2.2 at eq
      simpa only [A,operator_field,hessian_at_zero,hU,Angle.residual] using eq
    simp_rw [eqR]
    exact (scalar_mass_le g R).trans (pow_le_pow_left₀ (norm_nonneg _) (hC t ht) 2)
  · intro l' r' hleft hle hright
    let e (t : ℝ) := ‖C.acceleration t‖^2 + ‖A (C.velocity t)‖^2
    have he : Continuous e := by
      let L (i : b.Index) (t : ℝ) := (deriv (C.z i) t)^2 + (b.value i*C.z i t)^2
      have hL (i) : Continuous (L i) :=
        (((C.smoothz i).continuous_deriv (by simp)).pow 2).add ((continuous_const.mul (C.smoothz i).continuous).pow 2)
      apply (continuous_finsetSum C.modes (fun i _ => hL i)).congr
      intro t
      change _ = ‖ModeSum.sum b C.modes (fun i => deriv (C.z i) t)‖^2 +
        ‖A (ModeSum.sum b C.modes (fun i => C.z i t))‖^2
      rw [ModeSum.action_sum,ModeSum.norm_sq_sum,ModeSum.norm_sq_sum,← Finset.sum_add_distrib]
    have he' : (∫ t in l'..r', e t) ≤ ∫ t in l..r, ‖D t‖^2 :=
      (intervalIntegral.integral_mono_interval hleft hle hright (Filter.Eventually.of_forall fun t =>
        add_nonneg (sq_nonneg _) (sq_nonneg _)) (he.intervalIntegrable l r)).trans (C.energy_le hlr.le
          (TimePath.smooth_L2 g (TimePath.smooth_dt hF)).continuous (TimePath.hasDerivAt_L2 g hF))
    have hX : Continuous (fun t => ‖X t‖^2) :=
      ((TimePath.smooth_L2 g hF).continuous.norm.pow 2).congr (fun _ => by simp [X])
    have hUS := GaugePath.smooth_shifted g hu C hF
    have hUn : Continuous (fun t => ‖U t‖^2) :=
      ((TimePath.smooth_L2 g hUS).continuous.norm.pow 2).congr (fun _ => by simp [U]; rfl)
    have upper : (∫ t in l'..r', ‖U t‖^2) ≤ ∫ t in l'..r', 12*‖X t‖^2+3*G^2*e t := by
      apply intervalIntegral.integral_mono_on (f := fun t => ‖U t‖^2)
        (g := fun t => 12*‖X t‖^2+3*G^2*e t) hle (hUn.intervalIntegrable l' r')
        (((continuous_const.mul hX).add (continuous_const.mul he)).intervalIntegrable l' r')
      exact fun t _ => GaugePath.norm_shifted_sq g hu C (zero_le_one.trans hG) hb t
    rw [intervalIntegral.integral_add (f := fun t => 12*‖X t‖^2) (g := fun t => 3*G^2*e t)
      ((continuous_const.mul hX).intervalIntegrable l' r') ((continuous_const.mul he).intervalIntegrable l' r'),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at upper
    have last : (∫ t in l'..r', ‖U t‖^2) ≤ 12*(∫ t in l'..r', ‖X t‖^2) + 3*G^2*∫ t in l..r, ‖D t‖^2 :=
      upper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (show 0 ≤ 3*G^2 by positivity)))
    have hx (t) : ‖X t‖^2 = mass g B t := norm_variation g hB t
    have hd (t) : ‖D t‖^2 = mass g (TimePath.dt B) t := norm_dt_variation g hB t
    simpa only [normU,hx,hd] using last

end Submission.Obl.Weinstein__perturbedRampUpperLimit.Lorenz
