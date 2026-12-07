-- Adapted from this LOT tree, o008/x0023 at cdadef8, PhysicalSections.lean.
import Submission.Lib.FramedHessianL2
import Submission.Obl.Weinstein__hessianSpectralWindows.SmoothResolution
import Submission.Obl.Weinstein__hessianSpectralWindows.WeakFirstOrder
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Realization of the physical graph theory in the shared space of L² sections -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__framedPrimitivePairing (framed_volume_finite)
open SpectralBands MeasureTheory Set UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

theorem physical_norm_sq (v : Variation) : ‖fiberEquiv v‖^2 = fiberPair v v := by
  rw [fiberPair_self,WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change (∑ j, ‖v.1 j‖^2) + ((‖v.2.1.1‖^2+‖v.2.1.2‖^2)+‖v.2.2‖^2) = _
  simp only [Real.norm_eq_abs,sq_abs,add_assoc]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [CompactSpace M] [BorelSpace M] [T2Space M]

def asContinuous : Domain g →ₗ[ℝ] C(M,Fiber) where
  toFun v := ⟨fun x => fiberEquiv (field g v x),fiberEquiv.continuous.comp (field_smooth g v).continuous⟩
  map_add' v w := ContinuousMap.ext fun x => fiberEquiv.map_add (field g v x) (field g w x)
  map_smul' k v := ContinuousMap.ext fun x => fiberEquiv.map_smul k (field g v x)

omit [BorelSpace M] in
private theorem dense_continuous_sections : DenseRange (asContinuous g) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨w,hw,_⟩ := Continuous.exists_contMDiff_approx I ⊤ f.continuous
    (continuous_const (y := ε)) (fun _ => he)
  let v : Domain g := ofSmooth g (fiberEquiv.symm.contDiff.contMDiff.comp w.contMDiff)
  refine ⟨asContinuous g v,mem_range_self v,?_⟩
  rw [dist_comm,dist_eq_norm]
  apply (ContinuousMap.norm_lt_iff _ he).mpr
  intro x
  change ‖fiberEquiv (fiberEquiv.symm (w x)) - f x‖ < ε
  simpa only [ContinuousLinearEquiv.apply_symm_apply,← dist_eq_norm] using hw x

local instance : IsFiniteMeasure g.vol := framed_volume_finite g

/-- Evaluate a smooth section as a vector in the measured Euclidean fiber L² space. -/
def smoothAsLp : Domain g →ₗ[ℝ] SectionL2 g :=
  (ContinuousMap.toLp 2 g.vol ℝ).toLinearMap.comp (asContinuous g)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem smoothAsLp_ae (v : Domain g) :
    (fun x => smoothAsLp g v x) =ᵐ[g.vol] fun x => fiberEquiv (field g v x) :=
  ContinuousMap.coeFn_toLp g.vol (asContinuous g v)

omit [T2Space M] in
theorem norm_smoothAsLp (v : Domain g) : ‖smoothAsLp g v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,norm_sq_eq]
  apply integral_congr_ae
  filter_upwards [smoothAsLp_ae g v] with x hx
  rw [hx,real_inner_self_eq_norm_sq,physical_norm_sq]

/-- Smooth sections are dense in the full measured L² space. -/
theorem dense_smoothAsLp : DenseRange (smoothAsLp g) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hr := ContinuousMap.toLp_denseRange Fiber g.vol ℝ (p := 2) (by norm_num)
  exact hr.comp (dense_continuous_sections g) (ContinuousMap.toLp 2 g.vol ℝ).continuous

/-- Isometric identification of the completion of smooth graph tests in the
physical norm with the shared measured L² space. -/
def physicalEquiv : L2 g ≃ₗᵢ[ℝ] SectionL2 g :=
  (LinearEquiv.refl ℝ (Domain g)).extendOfIsometry (inclusion g).toLinearMap (smoothAsLp g)
    (dense_inclusion g) (dense_smoothAsLp g) (fun v => by simp [norm_smoothAsLp])

@[simp] theorem physicalEquiv_coe (v : Domain g) : physicalEquiv g (v : L2 g) = smoothAsLp g v :=
  LinearEquiv.extendOfIsometry_eq ..

theorem inner_test_section (x : L2 g) (v : Domain g) :
    inner ℝ x (v : L2 g) = ∫ z, inner ℝ (physicalEquiv g x z) (fiberEquiv (field g v z)) ∂g.vol := by
  rw [← (physicalEquiv g).inner_map_map x (v : L2 g),physicalEquiv_coe,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothAsLp_ae g v] with z hz
  rw [hz]

variable {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

/-- The distributional weak equation in the shared measured Hilbert space
is exactly the weak first-order equation on the completion. -/
theorem weakFirst_iff (e : ℝ) (x : L2 g) :
    GraphHilbert.WeakFirst (operator g hu r t) e x ↔ WeakEigen g r u t e (physicalEquiv g x) := by
  constructor
  · intro h v hv
    have hx := h (ofSmooth g hv)
    rw [inner_test_section,inner_test_section] at hx
    exact hx
  · intro h v
    rw [inner_test_section,inner_test_section]
    exact h (field g v) (field_smooth g v)

variable [I.Boundaryless]

/-- Measured first-order weak regularity suffices by itself for a complete
discrete smooth eigenbasis of the frozen Hessian. -/
theorem hessian_resolution_of_weak_eigen
    (regular : ∀ e w, WeakEigen g r u t e w → ∃ v : M → Variation,
      ContMDiff I 𝓘(ℝ,Variation) ∞ v ∧ (fun x => w x) =ᵐ[g.vol] fun x => fiberEquiv (v x)) :
    Nonempty (DiscreteSpectral.Resolution (operator g hu r t)) := by
  apply hessian_resolution_of_weak_regular g hu r t
  apply GraphHilbert.weak_square_regular_of_first _ (operator_symmetric g hu r t)
  intro e x hx
  obtain ⟨v,hv,hvl⟩ := regular e (physicalEquiv g x) ((weakFirst_iff g hu r t e x).mp hx)
  refine ⟨ofSmooth g hv,(physicalEquiv g).injective ?_⟩
  rw [physicalEquiv_coe]
  exact MeasureTheory.Lp.ext ((smoothAsLp_ae g (ofSmooth g hv)).trans hvl.symm)

end Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
