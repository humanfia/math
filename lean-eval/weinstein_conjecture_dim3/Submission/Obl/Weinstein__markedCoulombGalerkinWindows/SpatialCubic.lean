-- Adapted from this LOT tree, o070/x0171 at deb4397, SpatialCubic.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, SpatialCubic.lean.
-- Adapted from this LOT tree, o060/x0156 at 502c950, SpatialCubic.lean.
-- Adapted from this LOT tree, o060/x0157 at ba890a6, SpatialCubic.lean.
-- Adapted from this LOT tree, o058/x0147 at 93e7fb6, SpatialCubic.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, SpatialCubic.lean.
import Submission.Obl.Weinstein__irreducibleActionHalfArcs.SmoothIteration

/-! # The spatial cubic in the Chern--Simons--Dirac action -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialCubic

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set MeasureTheory UniformSpace Filter Function HessianGradient SpectralBands
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

/-- Keep the connection and spinor and remove the auxiliary gauge scalar. -/
def spatial : Variation →L[ℝ] Variation := formPart.prod (spinPart.prod 0)

/-- The quadratic part of the spatial residual, on two independently varied fields. -/
def spatialFiber : Variation →L[ℝ] Variation →L[ℝ] Fiber := quadraticFiber.bilinearComp spatial spatial

def spatialVariation : Variation →L[ℝ] Variation →L[ℝ] Variation :=
  (fiberEquiv.symm.toContinuousLinearMap.postcomp Variation).comp spatialFiber

theorem spatialVariation_apply (v w : Variation) :
    spatialVariation v w = (fun j => (1/2:ℝ)*realPair (Complex.I • cliff j v.2.1) w.2.1,
      ∑ j, w.1 j • (Complex.I • cliff j v.2.1),0) := by
  change fiberEquiv.symm (quadraticFiber (spatial v) (spatial w)) = _
  rw [quadraticFiber_apply,ContinuousLinearEquiv.symm_apply_apply]
  change (_, _ + (Complex.I * ((0:ℝ):ℂ)) • _, _) = _
  simp
  exact ⟨rfl,rfl⟩

/-- Polarization of the matrix-valued moment and the connection term gives
the cubic variational identity pointwise. -/
theorem spatial_pair (v x : Variation) :
    fiberPair (spatialVariation x v + spatialVariation v x) x = 2 * fiberPair (spatialVariation x x) v := by
  simp only [spatialVariation_apply,fiberPair_apply,variationPair,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,zero_mul,add_zero]
  norm_num [Fin.sum_univ_succ,cliff,realPair,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "D" => graphBilinear g hu r t spatialFiber

theorem spatial_measured (v w : Domain g) :
    smoothAsLp g (testProduct g spatialVariation v w) =
      D (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w) := by
  apply Lp.ext
  filter_upwards [smoothAsLp_ae g (testProduct g spatialVariation v w),
    graphBilinear_test g hu r t spatialFiber v w] with x hx hy
  rw [hx,hy]
  exact fiberEquiv.apply_symm_apply _

omit [I.Boundaryless] in
theorem smooth_pair (v w : Domain g) :
    ⟪smoothAsLp g v,smoothAsLp g w⟫ = ∫ z, fiberPair (field g v z) (field g w z) ∂g.vol := by
  rw [← physicalEquiv_coe,← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,inner_eq]
  rfl

/-- The cubic variational identity extends from smooth fields to the whole Hessian graph. -/
theorem graph_cubic (v x : GraphHilbert.Space A) : ⟪D x v + D v x,J x⟫ = 2 * ⟪D x x,J v⟫ := by
  apply isClosed_property2 (p := fun v x : GraphHilbert.Space A => ⟪D x v + D v x,J x⟫ = 2 * ⟪D x x,J v⟫)
    (GraphHilbert.dense_testGraph A) _ _ v x
  · apply isClosed_eq
    · exact ((((D).continuous.comp continuous_snd).clm_apply continuous_fst).add
        (((D).continuous.comp continuous_fst).clm_apply continuous_snd)).inner ((J).continuous.comp continuous_snd)
    · exact continuous_const.mul ((((D).continuous.comp continuous_snd).clm_apply continuous_snd).inner
        ((J).continuous.comp continuous_fst))
  · intro v x
    rw [← spatial_measured,← spatial_measured,← spatial_measured,graphValue_test,graphValue_test,
      physicalEquiv_coe,physicalEquiv_coe,← (smoothAsLp g).map_add,smooth_pair,smooth_pair,← integral_const_mul]
    apply integral_congr_ae (.of_forall fun p => ?_)
    rw [(field g).map_add]
    exact spatial_pair (field g v p) (field g x p)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SpatialCubic
