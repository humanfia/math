-- Adapted from this LOT tree, o070/x0183 at fb27250, ProjectedSpatialPowers.lean.
-- Adapted from this LOT tree, o060/98472b2, ProjectedSpatialPowers.lean.
-- Adapted from this LOT tree, o060/x0157 at a2c2283, ProjectedSpatialPowers.lean.
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

/-! # Spatial regularity when time differentiates only the physical rows

The elliptic first-step and the higher graph products use this LOT tree's o062
ReferenceFlow/SpatialTimePowers.lean. The time coefficient here is an arbitrary
fixed fiber endomorphism, including the projection away from the scalar gauge row.
-/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ShiftedHessian
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers (SmoothLift)
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function UniformSpace
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "S" => inverse g hu r t
local notation "G" => graphInverse g hu r t
local notation "X" => GraphHilbert.Space A

/-- A lifted graph path has a lifted time derivative after any fixed projection
of its rows. This holds also in the first graph domain. -/
theorem derivative_lift (F : Variation →L[ℝ] Variation) {k : ℕ} {x : ℝ → X}
    (lift : SmoothLift G k x) :
    SmoothLift G k (fun s => powerMap g hu r t 0 F (deriv x s)) := by
  obtain ⟨z,cz,hz⟩ := lift
  refine ⟨fun s => powerMap g hu r t k F (deriv z s),
    (powerMap g hu r t k F).contDiff.comp (contDiff_infty_iff_deriv.mp cz).2,fun s => ?_⟩
  rw [powerMap_commute]
  apply congrArg
  have d := (G^k).hasFDerivAt.comp_hasDerivAt s ((contDiff_infty_iff_deriv.mp cz).1 s).hasDerivAt
  have eq : (G^k) ∘ z = x := funext hz
  rw [eq] at d
  exact d.deriv.symm

/-- Bootstrap a projected quadratic equation whose external term preserves
each spatial order already attained by the unknown. -/
theorem relative_spatial_lifts (F : Variation →L[ℝ] Variation)
    (B : Variation →L[ℝ] Variation →L[ℝ] Variation) (D : X →L[ℝ] X →L[ℝ] SectionL2 g)
    (test : ∀ v w : Domain g, smoothAsLp g (testProduct g B v w) =
      D (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w))
    (x p : ℝ → X) (cx : ContDiff ℝ ∞ x) (cp : ContDiff ℝ ∞ p) (src : ∀ k, SmoothLift G k x → SmoothLift G k p)
    (eqn : ∀ s, (S).symm (x s) + D (x s) (x s) =
      J (p s - powerMap g hu r t 0 F (deriv x s))) (k : ℕ) : SmoothLift G k x := by
  let P := powerMap g hu r t 0 F
  have hflip (v w : Domain g) : smoothAsLp g (testProduct g B.flip v w) =
      D.flip (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w) := by
    have e : testProduct g B.flip v w = testProduct g B w v := field_injective g rfl
    exact (congrArg (smoothAsLp g) e).trans (test w v)
  induction k with
  | zero => exact ⟨x,cx,fun _ => rfl⟩
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨w,cw,hw⟩ := SobolevLift.smooth_quadratic_gain J
        ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective _ (operator_symmetric g hu r t)))
        ((physicalEquiv g).surjective.denseRange.comp (GraphHilbert.dense_inclusion A) (physicalEquiv g).continuous) S D
        (MixedMultiplication.mixed g hu r t B) (MixedMultiplication.mixed g hu r t B.flip)
        (MixedMultiplication.mixed_value g hu r t B D test) (MixedMultiplication.mixed_value g hu r t B.flip D.flip hflip)
        x (fun s => p s-P (deriv x s)) cx (cp.sub (P.contDiff.comp (contDiff_infty_iff_deriv.mp cx).2)) eqn
      exact ⟨w,cw,fun s => by rw [pow_one]; exact hw s⟩
    | succ m =>
      obtain ⟨y,cy,hy⟩ := derivative_lift g hu r t F ih
      obtain ⟨b,cb,hb⟩ := src (m+1) ih
      obtain ⟨w,cw,hw⟩ := ih
      let Q := GraphPowerProduct.product g hu r t m B
      let Gk := G^(m+1)
      let z (s : ℝ) := b s-y s-Q (w s) (w s)
      have cq : ContDiff ℝ ∞ (fun s => Q (w s) (w s)) :=
        by simpa only [Function.comp_def] using ((Q.contDiff (n := ∞)).comp cw).clm_apply cw
      refine ⟨z,(cb.sub cy).sub cq,fun s => ?_⟩
      have prod := GraphPowerProduct.product_value g hu r t m B D test (w s) (w s)
      rw [hw] at prod
      have yz : J (Gk (z s)) = (S).symm (x s) := by
        simp only [z,map_sub,show Gk (b s) = p s from hb s,show Gk (y s) = P (deriv x s) from hy s,
          show J (Gk (Q (w s) (w s))) = _ from prod]
        have e := eqn s
        rw [map_sub] at e
        change J (p s)-J (powerMap g hu r t 0 F (deriv x s))-D (x s) (x s) = _
        linear_combination (norm := abel) -e
      rw [pow_succ' G]
      change S (J (Gk (z s))) = x s
      rw [yz,(S).apply_symm_apply]

/-- A smooth trajectory with a projected time derivative in its local
quadratic elliptic equation lifts smoothly to every spatial graph power. -/
theorem projected_spatial_lifts (F : Variation →L[ℝ] Variation)
    (B : Variation →L[ℝ] Variation →L[ℝ] Variation) (D : X →L[ℝ] X →L[ℝ] SectionL2 g)
    (test : ∀ v w : Domain g, smoothAsLp g (testProduct g B v w) =
      D (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w))
    (x p : ℝ → X) (cx : ContDiff ℝ ∞ x) (cp : ContDiff ℝ ∞ p) (src : ∀ k, SmoothLift G k p)
    (eqn : ∀ s, (S).symm (x s) + D (x s) (x s) =
      J (p s - powerMap g hu r t 0 F (deriv x s))) (k : ℕ) : SmoothLift G k x :=
  relative_spatial_lifts g hu r t F B D test x p cx cp (fun k _ => src k) eqn k

/-- Applying a fixed row projection preserves smooth lifts of any order. -/
theorem projected_lift (F : Variation →L[ℝ] Variation) {x : ℝ → X} {k : ℕ}
    (hx : SmoothLift G k x) : SmoothLift G k (fun s => powerMap g hu r t 0 F (x s)) := by
  obtain ⟨v,cv,hv⟩ := hx
  exact ⟨fun s => powerMap g hu r t k F (v s),(powerMap g hu r t k F).contDiff.comp cv,
    fun s => (powerMap_commute g hu r t k F (v s)).trans (congrArg _ (hv s))⟩

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SpatialFiberMaps
