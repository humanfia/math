-- Adapted from this LOT tree, o058/x0145 at c32e000, AbelianConfinement.lean.
-- Adapted from this LOT tree, o028/x0135 at 1e1e649, AbelianConfinement.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugePeriodsHarmonic
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.KernelConfinement
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.ScalarGraph

/-! # Uniform confinement of the connection and real gauge field -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge (gradient_orthogonal)
open Submission.Obl.Weinstein__irreducibleActionHalfArcs (constant_of_zero_frame_gradient)
open VariationHilbert MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The connection and scalar rows of any zero mode are harmonic and constant, respectively. -/
theorem reference_kernel_fields {w : Domain g} (hw : referenceHessian g w = 0) :
    ∃ (b : harmonicSpace g) (k : ℝ), ∀ x,
      (field g w x).1 = b.val x ∧ (field g w x).2.2 = k := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let := framed_volume_open_pos g
  let B (x : M) := (field g w x).1
  let z (x : M) := (field g w x).2.2
  have hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp (field_smooth g w)
  have hz : ContMDiff I 𝓘(ℝ,ℝ) ∞ z :=
    (ContinuousLinearMap.snd ℝ Spinor ℝ).contDiff.contMDiff.comp
      ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp (field_smooth g w))
  have zero_field (x : M) := (referenceHessian_blocks g w x).symm.trans
    (congrArg (fun y : Domain g => field g y x) hw)
  have curl_eq (x : M) (j : Fin 3) : g.frame.curl B x j = g.frame.deriv j z x :=
    sub_eq_zero.mp (congrArg (fun v : Variation => v.1 j) (zero_field x))
  have hd (x : M) : g.frame.divergence B x = 0 :=
    congrArg (fun v : Variation => v.2.2) (zero_field x)
  let hb := contMDiff_pi_module_iff.mp hB
  have hc := HessianEnergy.smooth_curl_coefficients g.frame hb
  have hdiv (x : M) : g.frame.divergence (g.frame.curl B) x = 0 := by
    rw [← ContactSpinConnection.components_oneFormOfComponents g.frame B hb]
    exact framed_divergence_curl_zero g _ x
  have hi := gradient_orthogonal g hc hdiv hz
  let f (x : M) := ∑ j, (g.frame.curl B x j)^2
  have eq : ∫ x, f x ∂g.vol = 0 := by
    convert hi using 1
    exact integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun j _ => by rw [← curl_eq,sq])
  have pos (x : M) : 0 ≤ f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cf : Continuous f := continuous_finsetSum _ fun j _ => (hc j).continuous.pow 2
  have ae := (integral_eq_zero_iff_of_nonneg pos
    (cf.integrable_of_hasCompactSupport (.of_compactSpace _))).mp eq
  have everywhere := Measure.eq_of_ae_eq ae cf continuous_zero
  have curl_zero (x : M) (j : Fin 3) : g.frame.curl B x j = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (show f x = 0 from congrFun everywhere x) j (Finset.mem_univ j))
  obtain ⟨k,hk⟩ := constant_of_zero_frame_gradient g.frame c hz
    (fun x j => (curl_eq x j).symm.trans (curl_zero x j))
  let b : C(M,Fin 3 → ℝ) := ⟨B,hB.continuous⟩
  refine ⟨⟨b,(mem_harmonic g b).mpr ⟨hB,fun x => funext (curl_zero x),hd⟩⟩,k,
    fun x => ⟨rfl,congrFun hk x⟩⟩

/-- The physical orthogonal projection onto the real connection and scalar rows. -/
def abelianPart : Domain g →ₗ[ℝ] Domain g where
  toFun v := ofSmooth g (v := fun x => ((field g v x).1,0,(field g v x).2.2))
    (((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp
      (field_smooth g v)).prodMk_space (contMDiff_const.prodMk_space
      ((ContinuousLinearMap.snd ℝ Spinor ℝ).contDiff.contMDiff.comp
        ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp (field_smooth g v)))))
  map_add' v w := field_injective g (funext fun _ => Prod.ext rfl (Prod.ext (zero_add _).symm rfl))
  map_smul' k v := field_injective g (funext fun _ => Prod.ext rfl (Prod.ext (smul_zero k).symm rfl))

theorem abelianPart_symmetric : (abelianPart g).IsSymmetric := by
  intro v w
  rw [inner_eq,inner_eq]
  apply integral_congr_ae
  filter_upwards with x
  change SpectralBands.fiberPair ((field g v x).1,0,(field g v x).2.2) (field g w x) =
    SpectralBands.fiberPair (field g v x) ((field g w x).1,0,(field g w x).2.2)
  simp [SpectralBands.fiberPair_apply,variationPair,realPair]

theorem abelianPart_commutes (v : Domain g) :
    abelianPart g (referenceHessian g v) = referenceHessian g (abelianPart g v) := by
  apply field_injective g
  funext x
  change ((field g (referenceHessian g v) x).1,0,(field g (referenceHessian g v) x).2.2) = _
  rw [referenceHessian_blocks,referenceHessian_blocks]
  have hd := ContactSpinConnection.dirac_complex_smul g.frame (fun _ _ => 0)
    (s := fun _ => 0) contMDiff_const 0 x
  apply Prod.ext
  · rfl
  apply Prod.ext
  · change (0 : Spinor) = g.frame.dirac (fun _ _ => 0) (fun _ => 0) x
    simpa only [zero_smul] using hd.symm
  · rfl

theorem abelianPart_norm_le (v : Domain g) : ‖abelianPart g v‖ ≤ ‖v‖ := by
  have e := abelianPart_symmetric g (abelianPart g v) v
  have idempotent : abelianPart g (abelianPart g v) = abelianPart g v := rfl
  rw [idempotent,real_inner_self_eq_norm_sq] at e
  have h := (real_inner_le_norm (abelianPart g v) v)
  nlinarith only [e,h,norm_nonneg (abelianPart g v),norm_nonneg v]

theorem abelian_weak_equation {u f : ℝ → Domain g}
    (ode : ∀ v t, HasDerivAt (fun s => inner ℝ v (u s))
      (inner ℝ v (-referenceHessian g (u t) + f t)) t) (v : Domain g) (s : ℝ) :
    HasDerivAt (fun r => inner ℝ v (abelianPart g (u r)))
      (inner ℝ v (-referenceHessian g (abelianPart g (u s)) + abelianPart g (f s))) s := by
  have eq (y : Domain g) : inner ℝ (abelianPart g v) y = inner ℝ v (abelianPart g y) :=
    abelianPart_symmetric g v y
  simpa only [eq,map_add,map_neg,abelianPart_commutes] using ode (abelianPart g v) s

/-- Spatially constant real gauge coordinate in the reference domain. -/
def constantScalar (k : ℝ) : Domain g := ofSmooth g (v := fun _ => (0,0,k)) contMDiff_const

/-- Bounded forcing of the two abelian rows gives a common L² radius after a
genuine unitary period shift and a constant real gauge correction. The original
bound may depend on the trajectory. -/
theorem abelian_uniform_mod_period [Fact (Module.finrank ℝ E = 3)] :
    ∃ K > 0, ∃ L ≥ 0, ∀ (u f : ℝ → Domain g) (B : ℝ),
      (∀ v t, HasDerivAt (fun s => inner ℝ v (u s))
        (inner ℝ v (-referenceHessian g (u t) + f t)) t) →
      (∀ t, ‖abelianPart g (f t)‖ ≤ B) →
      (∃ C, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ C) →
      ∀ t, ∃ (p : periodLattice g) (k : ℝ),
        ‖abelianPart g (u t)-harmonicDomain g p.val-constantScalar g k‖ ≤
          Real.sqrt (2*B^2/K^2) + L := by
  obtain ⟨R⟩ := referenceHessian_resolution g
  obtain ⟨K,hK,conf⟩ := SpectralConfinement.uniform_mod_kernel R (referenceHessian_symmetric g)
  obtain ⟨A,reps⟩ := bounded_harmonic_representatives g
  refine ⟨K,hK,Real.sqrt A,Real.sqrt_nonneg _,fun u f B ode hf hu t => ?_⟩
  obtain ⟨w,hw,_,bound⟩ := conf (fun s => abelianPart g (u s)) (fun s => abelianPart g (f s))
    B (abelian_weak_equation g ode) hf hu t
  obtain ⟨b,k,hbk⟩ := reference_kernel_fields g hw
  have ew : abelianPart g w = harmonicDomain g b + constantScalar g k := by
    apply field_injective g
    funext x
    change ((field g w x).1,0,(field g w x).2.2) =
      (b.val x + 0,(0:Spinor)+0,(0:ℝ)+k)
    simp only [add_zero,zero_add,(hbk x).1,(hbk x).2]
  obtain ⟨d,hd,hn⟩ := reps b
  have nd : ‖harmonicDomain g d‖ ≤ Real.sqrt A := Real.le_sqrt_of_sq_le
    ((harmonic_norm_sq g d).trans (norm_sq_L2 g d).symm |>.trans_le hn)
  refine ⟨⟨b-d,hd⟩,k,?_⟩
  have e : abelianPart g (u t) - harmonicDomain g (b-d) - constantScalar g k =
      abelianPart g (abelianPart g (u t)-w) + harmonicDomain g d := by
    rw [map_sub,map_sub,ew]
    change abelianPart g (u t) - _ - _ = (abelianPart g (u t)-_) + _
    abel
  change ‖abelianPart g (u t)-harmonicDomain g (b-d)-constantScalar g k‖ ≤ _
  rw [e]
  exact (norm_add_le ..).trans (add_le_add
    ((abelianPart_norm_le g _).trans (Real.le_sqrt_of_sq_le bound)) nd)

/-- One time-independent gauge correction works throughout every unit interval.
The common bound depends only on the background and abelian source bound. -/
theorem abelian_local_gauge [Fact (Module.finrank ℝ E = 3)] (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ (u f : ℝ → Domain g),
      (∀ v t, HasDerivAt (fun s => inner ℝ v (u s))
        (inner ℝ v (-referenceHessian g (u t) + f t)) t) →
      (∀ t, ‖abelianPart g (f t)‖ ≤ B) →
      (∃ D, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ D) →
      ∀ t, ∃ (p : periodLattice g) (k : ℝ), ∀ s, |s-t| ≤ 1 →
        ‖abelianPart g (u s)-harmonicDomain g p.val-constantScalar g k‖ ≤ C := by
  obtain ⟨K,_,L,hL,normalize⟩ := abelian_uniform_mod_period g
  obtain ⟨R⟩ := referenceHessian_resolution g
  obtain ⟨J,_,drift⟩ := SpectralConfinement.uniform_displacement R (referenceHessian_symmetric g)
  refine ⟨2*Real.sqrt (2*B^2/J^2)+B+(Real.sqrt (2*B^2/K^2)+L),by positivity,
    fun u f ode hf hu t => ?_⟩
  obtain ⟨p,k,hn⟩ := normalize u f B ode hf hu t
  refine ⟨p,k,fun s hs => ?_⟩
  have nd := drift (fun s => abelianPart g (u s)) (fun s => abelianPart g (f s))
    B (abelian_weak_equation g ode) hf hu s t
  have shift : abelianPart g (u s) - harmonicDomain g p.val - constantScalar g k =
      (abelianPart g (u s)-abelianPart g (u t)) +
        (abelianPart g (u t)-harmonicDomain g p.val-constantScalar g k) := by abel
  rw [shift]
  apply (norm_add_le ..).trans
  exact add_le_add (nd.trans (add_le_add (le_refl _) (mul_le_of_le_one_right hB hs))) hn

/-- The magnetic moment of a pointwise bounded spinor and a bounded external
one-form give an explicit common L² bound for the abelian source. -/
theorem abelian_source_bound (f : Domain g) (ψ : M → Spinor) (q : M → Fin 3 → ℝ)
    {S D : ℝ} (hS : ∀ x, realPair (ψ x) (ψ x) ≤ S) (hD : ∀ x, ∑ j, (q x j)^2 ≤ D)
    (hm : ∀ x j, (field g f x).1 j = moment j (ψ x)/2 + q x j)
    (hz : ∀ x, (field g f x).2.2 = 0) :
    ‖abelianPart g f‖ ≤ Real.sqrt ((S^2/2+2*D)*g.vol.real Set.univ) := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq_eq]
  let w := field g (abelianPart g f)
  have hc := (field_smooth g (abelianPart g f)).continuous
  have bound (x : M) : SpectralBands.fiberPair (w x) (w x) ≤ S^2/2+2*D := by
    rw [SpectralBands.fiberPair_self]
    change (∑ j, ((field g f x).1 j)^2) + (‖(0:ℂ)‖^2+‖(0:ℂ)‖^2) + ((field g f x).2.2)^2 ≤ _
    simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    calc
      _ ≤ ∑ j, ((moment j (ψ x))^2/2 + 2*(q x j)^2) := Finset.sum_le_sum fun j _ => by
        rw [hm]
        nlinarith only [sq_nonneg (moment j (ψ x)/2-q x j)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
          Submission.Obl.Weinstein__framedPrimitivePairing.spinor_moment_norm]
        have pos : 0 ≤ realPair (ψ x) (ψ x) := by rw [Submission.Lib.SpinorFrame.realPair_self_eq_sq_norms]; positivity
        linarith only [pow_le_pow_left₀ pos (hS x) 2,hD x]
  calc
    _ ≤ ∫ _x : M, S^2/2+2*D ∂g.vol := integral_mono
      (((SpectralBands.fiberPair.continuous.comp hc).clm_apply hc).integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const _) bound
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
