-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombFieldBound.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombFieldBound.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, CoulombFieldBound.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GaugeVelocity

/-! # Uniform physical field size on a slab in the Coulomb gauge -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open MeasureTheory SpectralBands
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [I.Boundaryless] in
/-- An exact smooth connection test pairs to zero with any co-closed field. -/
theorem inner_exact (w v : Domain g) {z : M → ℝ} (hz : ContMDiff I 𝓘(ℝ,ℝ) ∞ z)
    (fw : ∀ x, field g w x = (fun j => g.frame.deriv j z x,0,0))
    (div : ∀ x, g.frame.divergence (fun y => (field g v y).1) x = 0) : ⟪w,v⟫ = 0 := by
  let B (x : M) := (field g v x).1
  have hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp (field_smooth g v)
  rw [inner_eq]
  apply Eq.trans _ (gradient_orthogonal g (contMDiff_pi_module_iff.mp hB) div hz)
  exact integral_congr_ae (.of_forall fun x => by
    simp [fw,fiberPair_apply,variationPair,realPair,B])

/-- The reference Hessian of a scalar-free field has co-closed connection row. -/
theorem reference_coclosed (v : Domain g) (scalar : ∀ x, (field g v x).2.2 = 0) :
    ∀ x, g.frame.divergence (fun y => (field g (referenceHessian g v) y).1) x = 0 := by
  let B (x : M) := (field g v x).1
  have hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp (field_smooth g v)
  have eq : (fun y => (field g (referenceHessian g v) y).1) = g.frame.curl B := by
    funext y j
    rw [referenceHessian_blocks]
    change g.frame.curl B y j - g.frame.deriv j (fun x => (field g v x).2.2) y = _
    rw [funext scalar,Frame.deriv,mfderiv_const]
    change g.frame.curl B y j - 0 = g.frame.curl B y j
    exact sub_zero _
  rw [eq,← ContactSpinConnection.components_oneFormOfComponents g.frame B (contMDiff_pi_module_iff.mp hB)]
  exact framed_divergence_curl_zero g _

variable [ConnectedSpace M]

/-- For a Coulomb path, the exact scalar correction only decreases the norm
of the abelian source. The velocity is needed only in weak smooth tests. -/
theorem abelian_contraction (u f r : ℝ → Domain g)
    (vel : ∀ v t, HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,-referenceHessian g (u t)+f t⟫ t)
    (scalar : ∀ t x, (field g (u t) x).2.2 = 0)
    (div : ∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0)
    (correction : ∀ t, ∃ z : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ z ∧
      ∀ x, field g (abelianPart g (f t)-abelianPart g (r t)) x = (fun j => g.frame.deriv j z x,0,0)) :
    ∀ t, ‖abelianPart g (f t)‖ ≤ ‖abelianPart g (r t)‖ := by
  intro t
  let w := abelianPart g (f t)-abelianPart g (r t)
  obtain ⟨z,hz,fw⟩ := correction t
  have zero (s : ℝ) : ⟪w,u s⟫ = 0 := inner_exact g w (u s) hz fw (div s)
  have hA := inner_exact g w (referenceHessian g (u t)) hz fw (reference_coclosed g (u t) (scalar t))
  have d := vel w t
  rw [funext zero] at d
  have hf := d.unique (hasDerivAt_const t (0:ℝ))
  rw [inner_add_right,inner_neg_right,hA,neg_zero,zero_add] at hf
  have id : abelianPart g w = w := by
    dsimp only [w]
    rw [map_sub]
    rfl
  have hw : ⟪w,abelianPart g (f t)⟫ = 0 :=
    ((abelianPart_symmetric g w (f t)).symm.trans (congrArg (fun k => ⟪k,f t⟫) id)).trans hf
  have sq := norm_sub_sq_real (abelianPart g (f t)) w
  rw [show abelianPart g (f t)-w = abelianPart g (r t) by dsimp [w]; abel,
    ← real_inner_comm (abelianPart g (f t)) w,hw] at sq
  exact le_of_sq_le_sq (by nlinarith only [sq,sq_nonneg ‖w‖]) (norm_nonneg _)

/-- Only the spinor moment and the abelian external field enter the raw
connection source, uniformly in the original connection. -/
theorem raw_abelian_bound (v β : Domain g) {S K : ℝ}
    (spin : ∀ x, realPair (field g v x).2.1 (field g v x).2.1 ≤ S) (force : ‖β‖ ≤ K) :
    ‖abelianPart g (-(quadraticDomain g v + β))‖ ≤
      Real.sqrt ((S^2/2)*g.vol.real Set.univ)+K := by
  have m := abelian_source_bound g (-(quadraticDomain g v)) (fun x => (field g v x).2.1)
    (fun _ _ => 0) spin (D := 0) (fun _ => by simp) (fun x j => by
      change -((field g (quadraticDomain g v) x).1 j) = _
      rw [quadratic_rows]; simp; ring) (fun x => by
      change -((field g (quadraticDomain g v) x).2.2) = _
      rw [quadratic_rows]; simp)
  rw [neg_add,map_add]
  simp only [mul_zero,add_zero] at m
  apply (norm_add_le _ _).trans (add_le_add m _)
  rw [map_neg,norm_neg]
  exact (abelianPart_norm_le g _).trans force

variable [Fact (Module.finrank ℝ E = 3)]

/-- One time-independent period gauge bounds the physical Coulomb field on
each unit slab uniformly in the harmonic lift. The uncorrected external
force can include a harmonic penalty. -/
theorem normalized_coulomb (S : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ (u f β : ℝ → Domain g),
      (∀ v t, HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,-referenceHessian g (u t)+f t⟫ t) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t, ‖β t‖ ≤ K) →
      (∀ t, ∃ z : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ z ∧ ∀ x,
        field g (abelianPart g (f t)-abelianPart g (-(quadraticDomain g (u t)+β t))) x =
          (fun j => g.frame.deriv j z x,0,0)) →
      (∃ L, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ L) →
      ∀ t, ∃ (p : periodLattice g) (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q),
        (∀ x, q x * star (q x) = 1) ∧
        (∀ j x, g.frame.deriv j q x = Complex.I*(p.val.val x j:ℂ)*q x) ∧
        ∀ s, |s-t| ≤ 1 → ‖abelianPart g (u s)-harmonicDomain g p.val + spinPhase g hq (u s)‖ ≤ C := by
  let B := Real.sqrt ((S^2/2)*g.vol.real Set.univ)+K
  obtain ⟨C,hC,near⟩ := abelian_local_gauge g B (add_nonneg (Real.sqrt_nonneg _) hK)
  refine ⟨C+Real.sqrt (S*g.vol.real Set.univ),by positivity,?_⟩
  intro u f β vel scalar div spin force corr individual t
  let raw (s : ℝ) := -(quadraticDomain g (u s)+β s)
  have bound (s : ℝ) : ‖abelianPart g (raw s)‖ ≤ B := by
    exact raw_abelian_bound g _ _ (spin s) (force s)
  have hf := abelian_contraction g u f raw vel scalar div corr
  obtain ⟨p,k,localGauge⟩ := near u f vel (fun s => (hf s).trans (bound s)) individual t
  obtain ⟨q,hq,unit,dq⟩ := p.property
  refine ⟨p,q,hq,unit,dq,fun s hs => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · let w := abelianPart g (u s)-harmonicDomain g p.val
    have orth : ⟪w,constantScalar g k⟫ = 0 := by
      rw [inner_eq]
      have hp (x : M) : fiberPair (field g w x) (field g (constantScalar g k) x) = 0 := by
        change fiberPair ((field g (u s) x).1-p.val.val x,0-0,(field g (u s) x).2.2-0) (0,0,k) = _
        simp [fiberPair_apply,variationPair,realPair,scalar]
      simp only [l2Pair,hp,integral_zero]
    have sq := norm_sub_sq_real w (constantScalar g k)
    rw [orth] at sq
    have h : ‖w‖ ≤ ‖w-constantScalar g k‖ := le_of_sq_le_sq
      (by nlinarith only [sq,sq_nonneg ‖constantScalar g k‖]) (norm_nonneg _)
    exact h.trans (localGauge s hs)
  · apply spinPhase_norm_le g hq _ _ (spin s)
    intro x
    have h := congrArg norm (unit x)
    simp only [norm_mul,norm_star,norm_one] at h
    nlinarith only [h,norm_nonneg (q x)]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
