-- Adapted from this LOT tree, o058/x0145 at 4cd1095, SpatialTimePowers.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GraphPowerProduct
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ParametricSobolevLift
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.MonopoleTime

/-! # Smooth time dependence in every spatial Sobolev domain -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Set Filter Function UniformSpace ShiftedHessian
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

section Operators

local notation "A" => operator g hu r t
local notation "J" => graphValue g hu r t
local notation "T" => graphAction g hu r t
local notation "S" => ShiftedHessian.inverse g hu r t
local notation "P" => kernelProjection g hu r t
local notation "G" => graphInverse g hu r t
local notation "X" => GraphHilbert.Space A

/-- A curve is smooth with values in the range of a fixed power of the shifted inverse. -/
def SmoothLift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : V →L[ℝ] V) (k : ℕ) (x : ℝ → V) : Prop :=
  ∃ w : ℝ → V, ContDiff ℝ ∞ w ∧ ∀ s, (Q^k) (w s) = x s

theorem lifts_of_flow (B : Variation →L[ℝ] Variation →L[ℝ] Variation)
    (D : X →L[ℝ] X →L[ℝ] SectionL2 g)
    (test : ∀ v w : Domain g, smoothAsLp g (testProduct g B v w) =
      D (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w))
    (x a : ℝ → X) (hx : ContDiff ℝ ∞ x) (ca : ContDiff ℝ ∞ a) (src : ∀ k, SmoothLift G k a)
    (eqn : ∀ s, (S).symm (x s)+D (x s) (x s) = J (a s-deriv x s)) (k : ℕ) :
    SmoothLift G k x := by
  have hflip (v w : Domain g) : smoothAsLp g (testProduct g B.flip v w) =
      D.flip (GraphHilbert.testGraph A v) (GraphHilbert.testGraph A w) := by
    have e : testProduct g B.flip v w = testProduct g B w v := field_injective g rfl
    exact (congrArg (smoothAsLp g) e).trans (test w v)
  have base : SmoothLift G 1 x := by
    obtain ⟨w,cw,hw⟩ := SobolevLift.smooth_quadratic_gain J
      ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective _ (operator_symmetric g hu r t)))
      ((physicalEquiv g).surjective.denseRange.comp (GraphHilbert.dense_inclusion A) (physicalEquiv g).continuous) S D
      (MixedMultiplication.mixed g hu r t B) (MixedMultiplication.mixed g hu r t B.flip)
      (MixedMultiplication.mixed_value g hu r t B D test) (MixedMultiplication.mixed_value g hu r t B.flip D.flip hflip)
      x (fun s => a s-deriv x s) hx (ca.sub (contDiff_infty_iff_deriv.mp hx).2) eqn
    exact ⟨w,cw,fun s => by rw [pow_one]; exact hw s⟩
  induction k with
  | zero => exact ⟨x,hx,fun _ => rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact base
    | succ m =>
      obtain ⟨w,cw,hw⟩ := ih
      obtain ⟨b,cb,hb⟩ := src (m+1)
      let Q := GraphPowerProduct.product g hu r t m B
      let Gk := G^(m+1)
      let z (s : ℝ) := b s-deriv w s-Q (w s) (w s)
      have cQ : ContDiff ℝ ∞ (fun s => Q (w s) (w s)) := by
        simpa only [Function.comp_def] using ((Q.contDiff (n := ∞)).comp cw).clm_apply cw
      have cz : ContDiff ℝ ∞ z := (cb.sub (contDiff_infty_iff_deriv.mp cw).2).sub cQ
      refine ⟨z,cz,fun s => ?_⟩
      have dw : Gk (deriv w s) = deriv x s := by
        have d := Gk.hasFDerivAt.comp_hasDerivAt s ((contDiff_infty_iff_deriv.mp cw).1 s).hasDerivAt
        have eq : Gk ∘ w = x := funext hw
        rw [eq] at d
        exact d.deriv.symm
      have prod := GraphPowerProduct.product_value g hu r t m B D test (w s) (w s)
      rw [hw] at prod
      have yz : J (Gk (z s)) = (S).symm (x s) := by
        simp only [z,map_sub,show Gk (b s) = a s from hb s,dw,show J (Gk (Q (w s) (w s))) = _ from prod]
        have e := eqn s
        rw [map_sub] at e
        linear_combination (norm := abel) -e
      rw [pow_succ' G]
      change S (J (Gk (z s))) = x s
      rw [yz,(S).apply_symm_apply]

end Operators

/-- The measured quadratic term on the test domain is independent of
the auxiliary interpolation parameter of the reference Hessian. -/
theorem quadratic_measured (v w : Domain g) :
    smoothAsLp g (testProduct g quadraticVariation v w) = graphBilinear g hu r t quadraticFiber
      (GraphHilbert.testGraph (operator g hu r t) v) (GraphHilbert.testGraph _ w) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [smoothAsLp_ae g (testProduct g quadraticVariation v w),
    graphBilinear_test g hu r t quadraticFiber v w] with y h₁ h₂
  rw [h₁,h₂]
  exact fiberEquiv.apply_symm_apply _

/-- Smooth graph-valued time dependence lifts to every spatial order for
an arbitrary reference Hessian and smooth coupling profile. -/
theorem quadratic_spatial_lifts (p : Domain g) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (x : ℝ → GraphHilbert.Space (operator g hu r t)) (sm : ContDiff ℝ ∞ x)
    (flow : ∀ s, HasDerivAt (fun q => graphValue g hu r t (x q))
      (-((graphAction g hu r t (x s)+couplingColumn g (ρ s))+
        graphBilinear g hu r t quadraticFiber (x s) (x s)-smoothAsLp g p)) s) :
    ∀ k, SmoothLift (graphInverse g hu r t) k x := by
  let A := operator g hu r t
  let J := graphValue g hu r t
  let T := graphAction g hu r t
  let G := graphInverse g hu r t
  let U := forwardCore g hu r t
  let S := ShiftedHessian.inverse g hu r t
  let P := kernelProjection g hu r t
  let D := graphBilinear g hu r t quadraticFiber
  let q := couplingTest g
  let src (s : ℝ) := GraphHilbert.testGraph A p-ρ s • GraphHilbert.testGraph A q + S (P (J (x s)))
  have ck : ContDiff ℝ ∞ (fun s => S (P (J (x s)))) := S.contDiff.comp (P.contDiff.comp (J.contDiff.comp sm))
  have lift (k : ℕ) : SmoothLift G k src := by
    refine ⟨fun s => GraphHilbert.testGraph A ((U^k) p)-ρ s • GraphHilbert.testGraph A ((U^k) q)+S (P (J (x s))),
      (contDiff_const.sub (hρ.smul contDiff_const)).add ck,fun s => ?_⟩
    have term (v : Domain g) : (G^k) (GraphHilbert.testGraph A ((U^k) v)) = GraphHilbert.testGraph A v := by
      exact (graphInverse_pow_test g hu r t k _).trans (congrArg (GraphHilbert.testGraph A) (inverse_forward_pow g hu r t k v))
    simp only [map_add,map_sub,map_smul,term,show (G^k) (S (P (J (x s)))) = _ from kernel_graph_pow g hu r t k _,src]
    rfl
  have cs : ContDiff ℝ ∞ src := (contDiff_const.sub (hρ.smul contDiff_const)).add ck
  apply lifts_of_flow g hu r t quadraticVariation D (quadratic_measured g hu r t) x src sm cs lift
  intro s
  have dx : J (deriv x s) = -((T (x s)+couplingColumn g (ρ s))+D (x s) (x s)-smoothAsLp g p) :=
    (J.hasFDerivAt.comp_hasDerivAt s ((contDiff_infty_iff_deriv.mp sm).1 s).hasDerivAt).unique (flow s)
  have shift : S.symm (x s) = T (x s)+P (J (x s)) :=
    (S.symm_apply_eq.mpr (inverse_shift g hu r t (x s)).symm)
  change S.symm (x s)+D (x s) (x s) = J (src s-deriv x s)
  rw [map_sub,dx,shift]
  have sj (v : Domain g) : J (GraphHilbert.testGraph A v) = smoothAsLp g v := (graphValue_test g hu r t v).trans (physicalEquiv_coe g v)
  have jk (v : SectionL2 g) : J (S (P v)) = P v := kernel_graph_value g hu r t v
  simp only [src,map_add,map_sub,map_smul,sj,jk]
  change T (x s)+P (J (x s))+D (x s) (x s) =
    smoothAsLp g p-ρ s • smoothAsLp g q + P (J (x s))-
    (-((T (x s)+ρ s • smoothAsLp g q)+D (x s) (x s)-smoothAsLp g p))
  abel

/-- For a smooth physical spatial perturbation and smooth unit coupling ramp,
the graph solution takes values smoothly in domains of every spatial order. -/
theorem monopole_spatial_lifts (b : DiscreteSpectral.Resolution (operator g hu r 1))
    (p : Domain g) {ρ : ℝ → ℝ} {a₀ a₁ : ℝ} (hρ : Submission.Lib.FloerContinuationData.UnitRamp a₀ a₁ ρ)
    (x : ℝ → GraphHilbert.Space (operator g hu r 1)) {R : ℝ} (cx : Continuous x) (xr : ∀ s, ‖x s‖ ≤ R)
    (flow : ∀ s, HasDerivAt (fun q => graphValue g hu r 1 (x q)) (-(monopoleResidual g hu r (x s,ρ s)-smoothAsLp g p)) s) :
    ∀ k, SmoothLift (graphInverse g hu r 1) k x := by
  obtain ⟨sm,_⟩ := MonopoleFlowLimit.graph_time_smooth g hu r b (smoothAsLp g p) hρ x cx xr flow
  exact quadratic_spatial_lifts g hu r 1 p hρ.1 x sm flow

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
