-- Adapted from this LOT tree, o070/x0171 at deb4397, CoulombGaugeConfinement.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, CoulombGaugeConfinement.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, CoulombGaugeConfinement.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombPeriodFlow
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # Graph and action confinement along entire based Coulomb trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
  (reference_solves onSmooth scalarBlock)
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
open ActionConfinement MeasureTheory UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff RealInnerProductSpace GraphHilbert VariationHilbert NNReal ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "S₀" => onSmooth g scalarBlock

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
private theorem period_smooth (p : harmonicSpace g) {q : M → ℂ}
    (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q) (u : ℝ → Domain g)
    (hu : TimePath.Smooth I (fun z : ℝ × M => field g (u z.1) z.2)) :
    TimePath.Smooth I (fun z : ℝ × M => field g (periodShift g p hq (u z.1)) z.2) := by
  simp_rw [periodShift_rows]
  exact ((formPart.contDiff.contMDiff.comp hu).sub (((mem_harmonic g _).mp p.property).1.comp contMDiff_snd)).prodMk_space
    ((((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp (hq.comp contMDiff_snd)).clm_apply
      (spinPart.contDiff.contMDiff.comp hu)).prodMk_space (gaugePart.contDiff.contMDiff.comp hu))

/-- The smooth based velocity has an exact-gradient correction in the weak
abelian evolution. The spinor phase pairs to zero with every abelian test. -/
theorem weak_coulomb_source (u z β : ℝ → Domain g)
    (hu : TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2))
    (ode : ∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (β t) x) t) :
    ∃ f : ℝ → Domain g,
      (∀ v t, HasDerivAt (fun s => ⟪v,u s⟫) ⟪v,-referenceHessian g (u t)+f t⟫ t) ∧
      ∀ t, ∃ ζ : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ ∧ ∀ x,
        field g (abelianPart g (f t)-abelianPart g (-(quadraticDomain g (u t)+β t))) x =
          (fun j => g.frame.deriv j ζ x,0,0) := by
  let d := TimePath.sectionAt g (TimePath.smooth_dt hu)
  let f (t : ℝ) := referenceHessian g (u t)+d t
  refine ⟨f,?_,?_⟩
  · intro v t
    let F := physicalEquiv g
    let ℓ := innerSL ℝ (F (v : L2 g))
    have du := CylinderField.strong_field g u d hu.continuous (TimePath.smooth_dt hu).continuous
      (TimePath.hasDerivAt_slice hu) t
    have der := ℓ.hasFDerivAt.comp_hasDerivAt t du
    have pair (w : Domain g) : ℓ (F (w : L2 g)) = ⟪v,w⟫ := by
      change ⟪F (v : L2 g),F (w : L2 g)⟫ = _
      rw [F.inner_map_map,Completion.inner_coe]
    change HasDerivAt (fun s => ℓ (F (u s : L2 g))) (ℓ (F (d t : L2 g))) t at der
    simp only [pair] at der
    simpa only [f,neg_add_cancel_left] using der
  · intro t
    refine ⟨fun y => (field g (z t) y).2.2,gaugePart.contDiff.contMDiff.comp (field_smooth g (z t)),?_⟩
    intro x
    have diff : field g (d t) x = _ := (ode t x).deriv
    have col : field g (A (S₀ (z t))) x =
        (fun j => -g.frame.deriv j (fun y => (field g (z t) y).2.2) x,0,0) := by
      rw [reference_scalar_column]
      exact Submission.Obl.Weinstein__irreducibleActionHalfArcs.scalar_hessian g
        (u := referenceConfig a) (fun y => (field g (z t) y).2.2) x
    let raw := field g (quadraticDomain g (u t)) x + field g (β t) x
    change ((field g (referenceHessian g (u t)) x).1+(field g (d t) x).1-(-raw.1),
      (0:Spinor)-0,(field g (referenceHessian g (u t)) x).2.2+(field g (d t) x).2.2-(-raw.2.2)) = _
    rw [diff,basedVelocity,col,CoulombAction.reference_rows,referenceHessian_blocks]
    apply Prod.ext
    · funext j
      dsimp [raw]
      ring
    · refine Prod.ext (sub_zero _) ?_
      dsimp [raw]
      ring

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- A single graph radius and a single absolute action bound work at every
time on every entire smooth based trajectory with the specified spinor,
external field, and time Lipschitz bounds. The initial abelian radius modulo
the kernel can depend on the trajectory. -/
theorem coulomb_confinement (S : ℝ) (K D L : ℝ≥0) :
    ∃ R ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ (u z β : ℝ → Domain g),
      TimePath.Smooth I (fun p : ℝ × M => field g (u p.1) p.2) →
      LipschitzWith D (fun t => smoothAsLp g (β t)) →
      (∀ t, ‖β t‖ ≤ K) → (∀ t x, (field g (β t) x).2.1 = 0) →
      (∀ t x, (field g (u t) x).2.2 = 0) →
      (∀ t x, g.frame.divergence (fun y => (field g (u t) y).1) x = 0) →
      (∀ t x, realPair (field g (u t) x).2.1 (field g (u t) x).2.1 ≤ S) →
      (∀ t x, HasDerivAt (fun s => field g (u s) x) (basedVelocity g h (u t) (z t) (β t) x) t) →
      (∃ B, ∀ t, ∃ w, referenceHessian g w = 0 ∧ ‖abelianPart g (u t)-w‖ ≤ B) →
      ∀ t, ∃ (p : periodLattice g) (q : M → ℂ) (hq : ContMDiff I 𝓘(ℝ,ℂ) ∞ q),
        (∀ x, q x * star (q x) = 1) ∧
        (∀ j x, g.frame.deriv j q x = Complex.I*(p.val.val x j:ℂ)*q x) ∧
        ‖G (periodShift g p.val hq (u t))‖ ≤ R ∧
        ∀ s : ℝ, |s| ≤ L → |CoulombAction.action g h₀ 0 s (G (u t))| ≤ C := by
  obtain ⟨B,hB,near⟩ := normalized_coulomb g S K.coe_nonneg
  let M₀ : ℝ≥0 := ⟨max B K,hB.trans (le_max_left ..)⟩
  let S₁ : ℝ≥0 := ⟨Real.sqrt S,Real.sqrt_nonneg _⟩
  obtain ⟨R,graph⟩ := pointwise_graph_bound g h S₁ M₀ D
  let R₁ : ℝ≥0 := ⟨max R 0,le_max_right ..⟩
  obtain ⟨C,hC,action⟩ := action_bound g h L R₁
  refine ⟨R₁,R₁.coe_nonneg,C,hC,?_⟩
  intro u z β hu lip force pure scalar div spin ode individual t
  obtain ⟨f,weak,corr⟩ := weak_coulomb_source g h u z β hu ode
  obtain ⟨p,q,hq,unit,dq,slab⟩ := near u f β weak scalar div spin force corr individual t
  let w (s : ℝ) := periodShift g p.val hq (u s)
  have sw (s : ℝ) (x : M) : (field g (w s) x).2.2 = 0 := by
    dsimp only [w]
    rw [periodShift_rows]
    exact scalar s x
  have dw (s : ℝ) (x : M) : g.frame.divergence (fun y => (field g (w s) y).1) x = 0 := by
    have e := congrArg (fun b : Variation => b.2.2) (period_source g h p.val hq unit dq (u s) x)
    change (field g (A (u s)) x).2.2 + (field g (quadraticDomain g (u s)) x).2.2 =
      (field g (A (w s)) x).2.2 + (field g (quadraticDomain g (w s)) x).2.2 at e
    rw [quadratic_rows,quadratic_rows,CoulombAction.reference_rows,CoulombAction.reference_rows] at e
    simpa only [div,add_zero] using e.symm
  have size : ‖G (w t)‖ ≤ R₁ := by
    apply le_trans (graph w z β (period_smooth g p.val hq u hu) lip sw dw
      (period_flow g h p.val hq unit dq u z β pure ode) t ?_) (le_max_left ..)
    intro s hs
    refine ⟨(slab s hs).trans (le_max_left ..),(force s).trans (le_max_right ..),?_⟩
    intro x
    apply (spin_norm_le _).trans
    dsimp only [w]
    rw [spinPair_value,periodShift_rows,realPair_unit_phase (unit x)]
    exact Real.sqrt_le_sqrt (spin s x)
  exact ⟨p,q,hq,unit,dq,size,fun s hs => action s p.val hq unit dq (u t) (scalar t) hs size⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
