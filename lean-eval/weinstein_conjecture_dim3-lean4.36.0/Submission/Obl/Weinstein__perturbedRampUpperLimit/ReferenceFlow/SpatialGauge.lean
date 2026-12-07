-- Adapted from this LOT tree, o058/x0146 at fb4a70a, SpatialGauge.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.AbelianConfinement
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TemporalGauge

/-! # Normalizing a spatial slice with only an integrated curvature bound -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialGauge

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (circlePhase circlePhase_smooth circlePhase_frame_deriv)
open Picard VariationHilbert MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [Fact (Module.finrank ℝ E = 3)]

/-- An L² curvature bound on a co-closed field suffices for normalization of its harmonic part
by a unitary period. -/
theorem coclosed (R : ℝ) (hR : 0 ≤ R) :
    ∃ C ≥ (0:ℝ), ∀ (B : C(M,Fin 3 → ℝ)) (hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B),
      (∀ x, g.frame.divergence B x = 0) → formEnergy g (g.frame.curl B) ≤ R^2 →
      ∃ p : periodLattice g, formEnergy g (fun x j => B x j - p.val.val x j) ≤ C := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  obtain ⟨K,hK,L,hL,control⟩ := abelian_uniform_mod_period g
  let D := Real.sqrt (2*R^2/K^2)+L
  have hD : 0 ≤ D := add_nonneg (Real.sqrt_nonneg _) hL
  refine ⟨D^2,sq_nonneg _,fun B hB div curv => ?_⟩
  let w := formDomain g B hB
  let A := referenceHessian g
  have hA : ‖A w‖^2 = formEnergy g (g.frame.curl B) := by
    rw [norm_sq_eq]
    apply integral_congr_ae
    filter_upwards with x
    rw [show field g (A w) x = _ from referenceHessian_form g B hB x, SpectralBands.fiberPair_self,div]
    simp
  obtain ⟨p,k,h⟩ := control (fun _ => w) (fun _ => A w) R (fun v t => by
    simpa only [A,neg_add_cancel,inner_zero_right] using (hasDerivAt_const t (inner ℝ v w)))
    (fun _ => (abelianPart_norm_le g _).trans (le_of_sq_le_sq (hA.le.trans curv) hR))
    ⟨‖abelianPart g w‖,fun _ => ⟨0,map_zero _,by simp⟩⟩ 0
  let shifted := abelianPart g w - harmonicDomain g p.val - constantScalar g k
  have hs : ‖shifted‖ ≤ D := h
  refine ⟨p,le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hs 2)⟩
  rw [norm_sq_eq]
  unfold formEnergy
  have cs (j : Fin 3) : Continuous (fun x => B x j-p.val.val x j) :=
    ((contMDiff_pi_module_iff.mp hB j).sub (contMDiff_pi_module_iff.mp
      ((mem_harmonic g p.val.val).mp p.val.property).1 j)).continuous
  apply integral_mono_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((BandSampling.mass_continuous (field_smooth g shifted).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  filter_upwards with x
  change _ ≤ SpectralBands.fiberPair (field g shifted x) (field g shifted x)
  rw [SpectralBands.fiberPair_self]
  have hr : (field g shifted x).1 = B x - p.val.val x := by
    change B x - p.val.val x - 0 = _
    rw [sub_zero]
  rw [hr]
  exact (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (sq_nonneg _))

private theorem closed_sub {B : M → Fin 3 → ℝ} (hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B)
    (p : harmonicSpace g) (x : M) :
    g.frame.curl (fun y => B y-p.val y) x = g.frame.curl B x ∧
    g.frame.divergence (fun y => B y-p.val y) x = g.frame.divergence B x := by
  let b := (⟨B,hB.continuous⟩ : C(M,Fin 3 → ℝ))
  let d := b-p.val
  have hd : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ d := hB.sub ((mem_harmonic g p.val).mp p.property).1
  have he : formDomain g d hd = formDomain g b hB - harmonicDomain g p := by
    apply field_injective g
    funext y
    change (B y-p.val y,0,0) = (B y,(0:Spinor),(0:ℝ))-(p.val y,0,0)
    simp
  have e : referenceHessian g (formDomain g d hd) = referenceHessian g (formDomain g b hB) := by
    rw [he,map_sub,referenceHessian_harmonic,sub_zero]
  have f := congrArg (fun v : Domain g => field g v x) e
  rw [referenceHessian_form,referenceHessian_form] at f
  exact ⟨congrArg Prod.fst f,congrArg (fun v : Variation => v.2.2) f⟩

/-- One spatial unitary transformation makes a smooth field co-closed and bounded in L²
whenever its curvature is bounded in L². Its shift preserves curl for every smooth field. -/
theorem normalize (R : ℝ) (hR : 0 ≤ R) :
    ∃ C ≥ (0:ℝ), ∀ (B : M → Fin 3 → ℝ), ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B →
      formEnergy g (g.frame.curl B) ≤ R^2 →
      ∃ (d : M → Fin 3 → ℝ) (q : M → ℂ), ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ d ∧
        ContMDiff I 𝓘(ℝ,ℂ) ∞ q ∧ (∀ x, q x * star (q x) = 1) ∧
        (∀ j x, g.frame.deriv j q x = -(Complex.I * (d x j:ℂ)) * q x) ∧
        (∀ u : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ u →
          ∀ x, g.frame.curl (fun y => u y + d y) x = g.frame.curl u x) ∧
        (∀ x, g.frame.divergence (fun y => B y+d y) x = 0) ∧
        formEnergy g (fun y => B y+d y) ≤ C := by
  obtain ⟨C,hC,reduce⟩ := coclosed g R hR
  refine ⟨C,hC,fun B hB curv => ?_⟩
  let P := ContactSpinConnection.oneFormOfComponents g.frame B (contMDiff_pi_module_iff.mp hB)
  obtain ⟨φ,hφ,div⟩ := coulomb_potential g P
  rw [show g.frame.components P = B from ContactSpinConnection.components_oneFormOfComponents ..] at div
  let G (x : M) (j : Fin 3) := g.frame.deriv j φ x
  have hG : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ G := contMDiff_pi_module_iff.mpr fun j => frame_deriv_smooth g.frame hφ j
  have negG (j : Fin 3) (x : M) : g.frame.deriv j (fun y => -φ y) x = -G x j :=
    DFunLike.congr_fun ((hφ.mdifferentiable (by simp) x).hasMFDerivAt.neg).mfderiv (g.frame.vec j x)
  have addG {u : M → Fin 3 → ℝ} (hu : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ u) (x : M) :
      g.frame.curl (fun y => u y+G y) x = g.frame.curl u x := by
    funext j
    change g.frame.curl (fun y k => u y k + G y k) x j = g.frame.curl u x j
    simpa only [negG,sub_neg_eq_add,Pi.add_apply] using TemporalGauge.curl_sub_gradient g.frame hu hφ.neg x j
  let b : C(M,Fin 3 → ℝ) := ⟨fun y => B y+G y,hB.continuous.add hG.continuous⟩
  have hb : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b := hB.add hG
  have he : g.frame.curl b = g.frame.curl B := funext (addG hB)
  obtain ⟨p,hp⟩ := reduce b hb div (he ▸ curv)
  obtain ⟨q,hq,uq,dq⟩ : IsPeriod g p.val := p.property
  let v (x : M) := circlePhase (-φ x)
  have hv : ContMDiff I 𝓘(ℝ,ℂ) ∞ v := circlePhase_smooth.contMDiff.comp hφ.neg
  have uv (x : M) : v x * star (v x) = 1 := by
    change v x * (starRingEnd ℂ) (v x) = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖v x‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
    norm_num
  let d (x : M) := G x-p.val.val x
  have hd := (mem_harmonic g p.val.val).mp p.val.property
  refine ⟨d,v*q,hG.sub hd.1,((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.comp hv).clm_apply hq,
    fun x => ?_,fun j x => ?_,fun u hu x => ?_,fun x => ?_,?_⟩
  · change v x * q x * star (v x*q x) = 1
    rw [star_mul]
    calc
      _ = (v x*star (v x))*(q x*star (q x)) := by ring
      _ = 1 := by rw [uq,uv,one_mul]
  · have dv := circlePhase_frame_deriv g.frame hφ.neg j x
    change g.frame.deriv j v x = ((g.frame.deriv j (fun y => -φ y) x:ℝ):ℂ) * (Complex.I*v x) at dv
    rw [negG] at dv
    have e := frame_deriv_bilinear g.frame (ContinuousLinearMap.mul ℝ ℂ) hv hq j x
    change g.frame.deriv j (v*q) x = g.frame.deriv j v x * q x + v x * g.frame.deriv j q x at e
    rw [e,dv,dq]
    change _ = -(Complex.I * (((G x j-p.val.val x j):ℝ):ℂ)) * (v x*q x)
    push_cast
    ring
  · have e := (closed_sub g (hu.add hG) p.val x).1
    simpa only [d,← add_sub_assoc,Pi.add_apply] using e.trans (addG hu x)
  · have e := (closed_sub g (hB.add hG) p.val x).2
    simpa only [d,← add_sub_assoc,Pi.add_apply] using e.trans (div x)
  · have hs : (fun y => B y+d y) = fun y j => b y j-p.val.val y j := by
      funext y j
      change B y j+(G y j-p.val.val y j) = (B y j+G y j)-p.val.val y j
      abel
    rwa [hs]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialGauge
