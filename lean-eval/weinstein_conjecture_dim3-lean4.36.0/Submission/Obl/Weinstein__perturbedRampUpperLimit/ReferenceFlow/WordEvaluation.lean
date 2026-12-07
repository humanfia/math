-- Adapted from this LOT tree, o058/x0145 at a7fe045, WordEvaluation.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TimeCore

/-! # Time differentiation of continuous spatial frame jets -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Set Filter Function MeasureTheory UniformSpace ShiftedHessian
open scoped Topology ContDiff Manifold
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

local notation "A" => operator g hu r t
local notation "G" => graphInverse g hu r t
local notation "V" => inverseCoreLinear g hu r t
local notation "U" => forwardCore g hu r t
local notation "X" => GraphHilbert.Space A
local notation "D₁" => GraphHilbert.Domain A

/-- The frame word of a smooth section, measured in the uniform norm. -/
def wordCore (w : List (Fin 3)) : Domain g →ₗ[ℝ] C(M,Variation) where
  toFun v := ⟨frameJet g.frame w (field g v),(frameJet_smooth g.frame w (field_smooth g v)).continuous⟩
  map_add' v y := by
    ext1 z
    change frameJet g.frame w (field g (v+y)) z = frameJet g.frame w (field g v) z+frameJet g.frame w (field g y) z
    suffices frameJet g.frame w (field g (v+y)) = frameJet g.frame w (field g v)+frameJet g.frame w (field g y) from congrFun this z
    induction w with
    | nil => exact (field g).map_add _ _
    | cons j w ih =>
      simp only [frameJet,ih]
      exact funext (frame_deriv_add g.frame (frameJet_smooth _ _ (field_smooth g v)) (frameJet_smooth _ _ (field_smooth g y)) j)
  map_smul' k v := by
    ext1 z
    change frameJet g.frame w (field g (k • v)) z = k • frameJet g.frame w (field g v) z
    suffices frameJet g.frame w (field g (k • v)) = k • frameJet g.frame w (field g v) from congrFun this z
    induction w with
    | nil => exact (field g).map_smul _ _
    | cons j w ih =>
      simp only [frameJet,ih]
      exact funext (frame_deriv_linear g.frame (k • ContinuousLinearMap.id ℝ Variation)
        (frameJet_smooth g.frame w (field_smooth g v)) j)

/-- The shifted inverse raised to one more than the word length allows
continuous evaluation of the whole spatial jet on the compact manifold. -/
def wordMap (w : List (Fin 3)) : X →L[ℝ] C(M,Variation) :=
  let k := w.length+1
  let down := (V^k).comp (GraphHilbert.value A).toLinearMap
  let q := (wordCore g w).comp down
  let L := SobolevExtension.linear q (by
    intro y hy
    have h1 := (uniformOrder_one_iff g hu r t (fun n => GraphHilbert.value A (y n))).mpr
      ⟨1,fun n => by
        change ‖(y n : X)‖^2 ≤ 1
        rw [Completion.norm_coe]
        exact pow_le_one₀ (norm_nonneg _) (hy n)⟩
    have h := inverse_pow_order g hu r t k 1 _ h1
    have h2 := uniformOrder_frameJet g.frame g.vol w 2 (fun n => field g (down (y n))) (by
      change UniformOrder g.frame g.vol (2+w.length) (fun n => field g ((V^k) (GraphHilbert.value A (y n))))
      rwa [show 2+w.length = 1+k by dsimp [k]; omega])
    obtain ⟨B,hB⟩ := (productEmbeddings g).sup _ (fun n => frameJet_smooth g.frame w (field_smooth g (down (y n)))) h2
    exact ⟨max B 0,fun n => (ContinuousMap.norm_le _ (le_max_right ..)).mpr (fun z => (hB n z).trans (le_max_left ..))⟩)
  L.extend Completion.toComplL

theorem wordMap_test (w : List (Fin 3)) (v : Domain g) :
    wordMap g hu r t w (GraphHilbert.testGraph A v) = wordCore g w ((V^(w.length+1)) v) := by
  unfold wordMap
  exact ContinuousLinearMap.extend_eq _ Completion.denseRange_coe (Completion.isUniformInducing_coe _) ((GraphHilbert.value A).symm v)

theorem graphInverse_injective : Injective G := (ShiftedHessian.inverse g hu r t).injective.comp
  ((physicalEquiv g).injective.comp (GraphHilbert.inclusion_injective A (operator_symmetric g hu r t)))

theorem wordMap_of_lift (w : List (Fin 3)) {v : Domain g} {z : X}
    (eq : (G^(w.length+1)) z = GraphHilbert.testGraph A v) :
    wordMap g hu r t w z = wordCore g w v := by
  let k := w.length+1
  have inj (n : ℕ) : Injective (G^n) := by
    induction n with
    | zero => exact injective_id
    | succ n ih => rw [pow_succ']; exact (graphInverse_injective g hu r t).comp ih
  have zz : z = GraphHilbert.testGraph A ((U^k) v) := by
    apply inj k
    rw [graphInverse_pow_test,inverse_forward_pow]
    exact eq
  rw [zz,wordMap_test]
  exact congrArg (wordCore g w) (inverse_forward_pow g hu r t k v)

theorem word_time_derivative {x : ℝ → X} (hx : ∀ k, SmoothLift G k x)
    (v : ℕ → ℝ → Domain g) (hv : ∀ j s, GraphHilbert.testGraph A (v j s) = iteratedDeriv j x s)
    (j : ℕ) (w : List (Fin 3)) :
    ∀ s, HasDerivAt (fun a => wordCore g w (v j a)) (wordCore g w (v (j+1) s)) s := by
  obtain ⟨z,cz,hz⟩ := ((hx (w.length+1)).iterated j)
  let K := G^(w.length+1)
  have ident (s : ℝ) : wordMap g hu r t w (z s) = wordCore g w (v j s) :=
    wordMap_of_lift g hu r t w ((hz s).trans (hv j s).symm)
  have d (s : ℝ) := ((contDiff_infty_iff_deriv.mp cz).1 s).hasDerivAt
  have p (s : ℝ) : K (deriv z s) = GraphHilbert.testGraph A (v (j+1) s) := by
    have dr := K.hasFDerivAt.comp_hasDerivAt s (d s)
    rw [show K ∘ z = iteratedDeriv j x from funext hz] at dr
    rw [hv,iteratedDeriv_succ,dr.deriv]
  intro s
  have h := (wordMap g hu r t w).hasFDerivAt.comp_hasDerivAt s (d s)
  simpa only [Function.comp_def,ident,wordMap_of_lift g hu r t w (p s)] using h

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialTimePowers
