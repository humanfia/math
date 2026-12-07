-- Adapted from this LOT tree, o058/x0146 at fb4a70a, MeasuredCylinder.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative
import Mathlib.MeasureTheory.Function.L2Space

/-! # Smooth time slices in the physical Hilbert space -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
namespace MeasuredCylinder

open Set Filter MeasureTheory
open scoped Topology

variable {M V : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopologyEither M V]
  (μ : Measure M) [IsFiniteMeasure μ]

/-- A continuous space-time field viewed as a continuous path of measured spatial fields. -/
def measured {F : ℝ × M → V} (hF : Continuous F) : C(ℝ,Lp V 2 μ) :=
  ⟨fun t => (ContinuousMap.toLp 2 μ ℝ) (⟨fun x => F (t,x), hF.comp (continuous_const.prodMk continuous_id)⟩ : C(M,V)),
    (ContinuousMap.toLp 2 μ ℝ).continuous.comp (ContinuousMap.continuous_of_continuous_uncurry _ hF)⟩

theorem measured_ae {F : ℝ × M → V} (hF : Continuous F) (t : ℝ) :
    ⇑(measured μ hF t) =ᵐ[μ] (fun x => F (t,x)) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ (⟨fun x => F (t,x), hF.comp (continuous_const.prodMk continuous_id)⟩ : C(M,V))

/-- A jointly continuous pointwise time derivative gives a strong derivative in physical L². -/
theorem hasDerivAt [CompleteSpace V] {F G : ℝ × M → V} (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t x, HasDerivAt (fun s => F (s,x)) (G (t,x)) t) (t : ℝ) :
    HasDerivAt (measured μ hF) (measured μ hG t) t := by
  let c := 1-t
  let K (s : ℝ) : C(M,V) := ⟨fun x => F (s,x), hF.comp (continuous_const.prodMk continuous_id)⟩
  let L (s : ℝ) : C(M,V) := ⟨fun x => G (s,x), hG.comp (continuous_const.prodMk continuous_id)⟩
  have H := Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.KernelDerivative.hasDerivAt
    (fun s => K (s-c)) (fun s => L (s-c))
    ((hG.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).continuousOn)
    (fun s _ x => by
      change HasDerivAt (fun q => F (q-c,x)) (G (s-c,x)) s
      simpa only [Function.comp_def,id_eq,one_smul] using (hd (s-c) x).scomp s ((hasDerivAt_id s).sub_const c))
    (t := t+c) (by dsimp [c]; linarith)
  have H' : HasDerivAt (fun s => K s) (L t) t := by
    simpa only [Function.comp_def,id_eq,add_sub_cancel_right,one_smul] using
      H.scomp t ((hasDerivAt_id t).add_const c)
  exact (ContinuousMap.toLp 2 μ ℝ).hasFDerivAt.comp_hasDerivAt t H'

end MeasuredCylinder

namespace MeasuredCylinder

open MeasureTheory

variable {M V : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [SecondCountableTopologyEither M V]
  (μ : Measure M) [IsFiniteMeasure μ]

theorem inner_measured {F G : ℝ × M → V} (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    inner ℝ (measured μ hF t) (measured μ hG t) = ∫ x, inner ℝ (F (t,x)) (G (t,x)) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [measured_ae μ hF t,measured_ae μ hG t] with x hx hy
  rw [hx,hy]

end MeasuredCylinder

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
