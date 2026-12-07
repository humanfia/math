-- Adapted from this LOT tree, o070/x0183 at fb27250, WeakResidual.lean.
-- Adapted from this LOT tree, o060/b5c2657 at b5c2657, WeakResidual.lean.
-- Adapted from this LOT tree, o060/x0156 at 132c5ae, WeakResidual.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.TestResidualRows

/-! # Distributional passage of the full based equation -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit
open Submission.Obl.Weinstein__expandingSlabGainApproximation
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open VariationHilbert ReferenceFlow ReferenceFlow.Picard HessianGradient SpectralBands MeasureTheory Set Filter
open scoped Manifold ContDiff Interval Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

def observed (z : Domain g) (F : ℝ × M → Variation) (t : ℝ) :=
  ∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (F (t,x))⟫ ∂g.vol

omit [I.Boundaryless] in
theorem continuous_observed (z : Domain g) {F : ℝ × M → Variation} (cF : Continuous F) :
    Continuous (observed g z F) :=
  SlabApproximation.density_cont g ((fiberEquiv.continuous.comp ((field_smooth g z).continuous.comp continuous_snd)).inner
    (𝕜 := ℝ) (fiberEquiv.continuous.comp cF))

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem observed_domain (z v : Domain g) :
    (∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (field g v x)⟫ ∂g.vol) =
      ⟪smoothAsLp g z,smoothAsLp g v⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothAsLp_ae g z,smoothAsLp_ae g v] with x hx hy
  rw [hx,hy]

omit [T2Space M] [I.Boundaryless] in
private theorem observed_sum (z v : Domain g) {f : M → Variation} (hf : Continuous f) :
    (∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (field g v x + f x)⟫ ∂g.vol) =
      ⟪smoothAsLp g z,smoothAsLp g v⟫ + ∫ x, ⟪fiberEquiv (field g z x),fiberEquiv (f x)⟫ ∂g.vol := by
  have cz := fiberEquiv.continuous.comp (field_smooth g z).continuous
  have cv := fiberEquiv.continuous.comp (field_smooth g v).continuous
  have h₁ := (cz.inner (𝕜 := ℝ) cv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ := g.vol)
  have h₂ := (cz.inner (𝕜 := ℝ) (fiberEquiv.continuous.comp hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := g.vol)
  simp only [Function.comp_apply] at h₁ h₂
  simp only [map_add,inner_add_right]
  rw [integral_add h₁ h₂,observed_domain]

theorem observed_residual (h : OneForm I (M := M)) {ρ : ℝ → ℝ} (cρ : Continuous ρ)
    {F : ℝ × M → Variation} (hF : TimePath.Smooth I F) (z : Domain g) (t : ℝ) :
    observed g z (Extended.residual g h ρ F) t =
      ⟪smoothAsLp g z,KineticTests.path g (TimePath.smooth_dt hF) t⟫ +
      (⟪smoothAsLp g (referenceHessian g z),KineticTests.path g hF t⟫ +
        test g z (KineticTests.path g hF t) + observed g z (fixedSource g h ρ) t) := by
  let d := TimePath.sectionAt g hF t
  let u := TimePath.sectionAt g (TimePath.smooth_dt hF) t
  let w := u + (referenceHessian g d + quadraticDomain g d)
  have eu (x : M) : field g u x = TimePath.dt F (t,x) := rfl
  have ed (x : M) : field g d x = F (t,x) := rfl
  have row (x : M) : Extended.residual g h ρ F (t,x) = field g w x + fixedSource g h ρ (t,x) := by
    simpa only [w,d,map_add,Pi.add_apply,eu] using residual_parts g h ρ hF t x
  have quad : ⟪smoothAsLp g z,smoothAsLp g (quadraticDomain g d)⟫ = test g z (KineticTests.path g hF t) := by
    rw [← observed_domain,test_smooth g z hF]
    apply integral_congr_ae (.of_forall fun x => ?_)
    change ⟪_,fiberEquiv (fiberEquiv.symm _)⟫ = _
    rw [fiberEquiv.apply_symm_apply,ed]
  have symm : ⟪smoothAsLp g z,smoothAsLp g (referenceHessian g d)⟫ =
      ⟪smoothAsLp g (referenceHessian g z),smoothAsLp g d⟫ := by
    rw [KineticTests.inner_measured,KineticTests.inner_measured]
    exact (referenceHessian_symmetric g z d).symm
  change (∫ x, ⟪_,fiberEquiv (Extended.residual g h ρ F (t,x))⟫ ∂g.vol) = _
  simp_rw [row]
  have cf : Continuous (fun x => fixedSource g h ρ (t,x)) :=
    (continuous_fixedSource g h cρ).comp (continuous_const.prodMk continuous_id)
  rw [observed_sum g z w cf]
  simp only [w,map_add,inner_add_right]
  have du : smoothAsLp g u = KineticTests.path g (TimePath.smooth_dt hF) t := (KineticTests.at_slice g _ t).symm
  have dv : smoothAsLp g d = KineticTests.path g hF t := (KineticTests.at_slice g hF t).symm
  rw [symm,quad,du,dv]
  unfold observed
  ring

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.QuadraticTests
