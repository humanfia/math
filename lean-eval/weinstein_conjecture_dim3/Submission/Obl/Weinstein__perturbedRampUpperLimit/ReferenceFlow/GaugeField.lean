-- Adapted from this LOT tree, o058/x0145 at c32e000, GaugeField.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.AbelianConfinement
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.PhysicalSource

/-! # Unitary normalization of the full field in a local time slab -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open MeasureTheory Set UniformSpace
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [I.Boundaryless] in
/-- The spinor row, rotated by a smooth spatial phase, as a field with
vanishing connection and scalar rows. -/
def spinPhase {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (v : Domain g) : Domain g :=
  ofSmooth g (v := fun x => (0,q x • (field g v x).2.1,0))
    (contMDiff_const.prodMk_space ((((ContinuousLinearMap.lsmul ℝ ℂ).contDiff.contMDiff.comp hq).clm_apply
      ((ContinuousLinearMap.fst ℝ Spinor ℝ).contDiff.contMDiff.comp
        ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp
          (field_smooth g v)))).prodMk_space contMDiff_const))

omit [T2Space M] [I.Boundaryless] in
theorem spinPhase_norm_sq {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q)
    (unit : ∀ x, ‖q x‖ = 1) (v : Domain g) :
    ‖spinPhase g hq v‖^2 = ∫ x, realPair (field g v x).2.1 (field g v x).2.1 ∂g.vol := by
  rw [norm_sq_eq]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [SpectralBands.fiberPair_self,Submission.Lib.SpinorFrame.realPair_self_eq_sq_norms]
  change (∑ j : Fin 3, (0:ℝ)^2) +
    (‖q x * (field g v x).2.1.1‖^2+‖q x*(field g v x).2.1.2‖^2) + (0:ℝ)^2 = _
  simp [unit]

omit [T2Space M] [I.Boundaryless] in
theorem spinPhase_norm_le {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (unit : ∀ x, ‖q x‖ = 1)
    (v : Domain g) {S : ℝ} (spin : ∀ x, realPair (field g v x).2.1 (field g v x).2.1 ≤ S) :
    ‖spinPhase g hq v‖ ≤ Real.sqrt (S*g.vol.real univ) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  apply Real.le_sqrt_of_sq_le
  rw [spinPhase_norm_sq g hq unit]
  have hs := (ContinuousLinearMap.fst ℝ Spinor ℝ).continuous.comp
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)).continuous.comp (field_smooth g v).continuous)
  have hc : Continuous (fun x => realPair (field g v x).2.1 (field g v x).2.1) := by
    simp_rw [Submission.Lib.SpinorFrame.realPair_self_eq_sq_norms]
    exact (hs.fst.norm.pow 2).add (hs.snd.norm.pow 2)
  have hb := integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (μ := g.vol) S) spin
  simpa only [integral_const,smul_eq_mul,mul_comm _ S] using hb

/-- Smooth unitary phase implementing a harmonic period and a constant
translation of the temporal gauge coordinate. -/
def slabPhase (q : M → ℂ) (k s : ℝ) (x : M) : ℂ :=
  Complex.exp (((k*s : ℝ):ℂ)*Complex.I)*q x

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] [IsManifold I ∞ M] [MeasurableSpace M] in
theorem slabPhase_smooth {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (k s : ℝ) :
    ContMDiff I 𝓘(ℝ,ℂ) ∞ (slabPhase q k s) :=
  (((ContinuousLinearMap.mul ℝ ℂ) _).contDiff.contMDiff).comp hq

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem slabPhase_norm {q : M → ℂ} (unit : ∀ x, q x * star (q x) = 1) (k s : ℝ) (x : M) :
    ‖slabPhase q k s x‖ = 1 := by
  have hu := congrArg norm (unit x)
  rw [norm_mul,norm_star,norm_one] at hu
  have hq : ‖q x‖ = 1 := by nlinarith only [hu,norm_nonneg (q x)]
  rw [slabPhase,norm_mul,Complex.norm_exp_ofReal_mul_I,hq,one_mul]

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- On each unit slab one genuine spatial period, together with one real
scalar translation, bounds the full configuration in physical L². The
time-dependent scalar phase is included in the normalized spinor. -/
theorem normalized_field_bound (B S : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ (u f : ℝ → Domain g),
      (∀ v t, HasDerivAt (fun s => inner ℝ v (u s)) (inner ℝ v (-referenceHessian g (u t)+f t)) t) →
      (∀ t, ‖abelianPart g (f t)‖ ≤ B) →
      (∃ D, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ D) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      ∀ t, ∃ (p : periodLattice g) (k : ℝ) (q : M → ℂ)
        (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q), (∀ x, q x * star (q x) = 1) ∧
        (∀ j x, g.frame.deriv j q x = Complex.I*(p.val.val x j:ℂ)*q x) ∧
        ∀ s, |s-t| ≤ 1 →
          ‖abelianPart g (u s)-harmonicDomain g p.val-constantScalar g k+
            spinPhase g (slabPhase_smooth hq k s) (u s)‖ ≤ C := by
  obtain ⟨T,hT,center⟩ := abelian_local_gauge g B hB
  refine ⟨T+Real.sqrt (S*g.vol.real univ),by positivity,?_⟩
  intro u f ode bound pre spin t
  obtain ⟨p,k,near⟩ := center u f ode bound pre t
  obtain ⟨q,hq,unit,dq⟩ := p.property
  refine ⟨p,k,q,hq,unit,dq,fun s hs => ?_⟩
  exact (norm_add_le ..).trans (add_le_add (near s hs)
    (spinPhase_norm_le g (slabPhase_smooth hq k s) (slabPhase_norm unit k s) (u s) (spin s)))

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
