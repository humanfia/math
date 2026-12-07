-- Adapted from o008/x0023, cdadef8, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/VariationHilbert.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.DiracCounting
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # The physical L² space and the densely defined symmetric framed Hessian -/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Physical

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Estimates Estimates.SpectralBands Estimates.HessianGradient Submission.Lib.FramedWeitzenbock
open MeasureTheory Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Smooth test sections with their pointwise vector space operations. -/
def smoothSections (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Submodule ℝ (M → Variation) where
  carrier := {v | ContMDiff I 𝓘(ℝ,Variation) ∞ v}
  zero_mem' := contMDiff_const
  add_mem' hu hv := hu.add hv
  smul_mem' k _ hv := (k • ContinuousLinearMap.id ℝ Variation).contDiff.contMDiff.comp hv

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The smooth dense domain with the physical norm induced by the chosen volume. -/
@[nolint unusedArguments]
def Domain (_g : Background a c) := ↥(smoothSections I M)

scoped instance : AddCommGroup (Domain g) := inferInstanceAs (AddCommGroup (smoothSections I M))
scoped instance : Module ℝ (Domain g) := inferInstanceAs (Module ℝ (smoothSections I M))

/-- Forget the smoothness certificate. -/
def field : Domain g →ₗ[ℝ] (M → Variation) := (smoothSections I M).subtype

theorem field_injective : Function.Injective (field g) := Subtype.val_injective

theorem field_smooth (v : Domain g) : ContMDiff I 𝓘(ℝ,Variation) ∞ (field g v) := v.property

/-- Regard a smooth variation as an element of the operator domain. -/
def ofSmooth {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) : Domain g := ⟨v,hv⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [BackgroundData g]

private theorem pair_swap (v w : Variation) : fiberPair v w = fiberPair w v := by
  simp only [fiberPair_apply,variationPair,← spinPair_value,spinPair_comm v.2.1 w.2.1,mul_comm (v.2.2),mul_comm (v.1 _)]

scoped instance : InnerProductSpace.Core ℝ (Domain g) where
  inner v w := l2Pair g (field g v) (field g w)
  conj_inner_symm v w := integral_congr_ae (.of_forall fun x => pair_swap _ _)
  re_inner_nonneg v := integral_nonneg fun _ => fiberPair_nonneg _
  add_left v w z := l2Pair_add_left g (field_smooth g v).continuous (field_smooth g w).continuous
    (field_smooth g z).continuous
  smul_left v w k := by
    change l2Pair g (k • field g v) (field g w) = k*l2Pair g (field g v) (field g w)
    simpa only [one_smul,mul_one] using l2Pair_smul_both g k 1 (field g v) (field g w)
  definite v hv := (field_injective g) ((l2Pair_self_eq_zero g (field_smooth g v).continuous).mp hv)

scoped instance : NormedAddCommGroup (Domain g) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
scoped instance : InnerProductSpace ℝ (Domain g) := .ofCore _

omit [FiniteDimensional ℝ E] in
theorem inner_eq (v w : Domain g) : inner ℝ v w = l2Pair g (field g v) (field g w) := rfl

omit [FiniteDimensional ℝ E] in
theorem norm_sq_eq (v : Domain g) : ‖v‖^2 = ∫ x, fiberPair (field g v x) (field g v x) ∂g.vol :=
  (real_inner_self_eq_norm_sq v).symm

/-- Hilbert space obtained by completing smooth variations in the physical L² norm. -/
abbrev L2 := UniformSpace.Completion (Domain g)

def inclusion : Domain g →ₗᵢ[ℝ] L2 g := UniformSpace.Completion.toComplₗᵢ

omit [CompactSpace M] [BorelSpace M] [BackgroundData g] in
/-- Smoothness on the common operator domain follows from the differential
part in the fixed frame and the smooth multiplication terms. -/
theorem hessian_smooth {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (r t : ℝ) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (hessian g r u t v) := by
  let := FiniteDimensional.completeSpace ℝ E
  have hb (i j k : Fin 3) := frame_bracket_smooth g.frame i j k
  have hΓ (i j k : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (g.frame.christoffel i j k) :=
    (((hb i j k).sub (hb j k i)).add (hb k i j)).div_const (2:ℝ)
  have hvb (k : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (v x).1 k) :=
    ((ContinuousLinearMap.proj k).comp formPart).contDiff.contMDiff.comp hv
  have hz : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x ↦ diracCorrection g.frame x (v x).2.1) :=
    ((ContinuousLinearMap.restrictScalarsL ℂ Spinor Spinor ℝ ℝ).contDiff.contMDiff.comp
      (smooth_diracCorrection g.frame)).clm_apply (spinPart.contDiff.contMDiff.comp hv)
  have hf : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun x ↦ hessianFrameTerm g.frame x (v x)) :=
    (contMDiff_pi_module_iff.mpr fun j ↦ (ContMDiff.sum fun k _ ↦
      (hb (j+1) (j+2) k).mul (hvb k)).neg).prodMk_space
      (hz.prodMk_space (ContMDiff.sum fun j _ ↦ ContMDiff.sum fun k _ ↦
        (hΓ j j k).mul (hvb k)).neg)
  have hs := ((t * Real.sqrt (2*r)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp hu
  rw [funext (hessian_principal_expansion g r u t hv)]
  apply ContMDiff.add ((ContMDiff.sum fun i _ ↦
    (hessianSymbolRow i).contDiff.contMDiff.comp (nabla_smooth g.frame _ hv i)).add hf)
  convert (spinorMassForm.contDiff.contMDiff.comp hs).clm_apply hv using 1
  simp [smul_smul]

variable {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)

/-- The actual differential Hessian as a linear operator on its dense smooth domain. -/
def operator : Domain g →ₗ[ℝ] Domain g where
  toFun v := ofSmooth g (hessian_smooth g hu r t (field_smooth g v))
  map_add' v w := (field_injective g) (hessian_add g r u t (field_smooth g v) (field_smooth g w))
  map_smul' k v := (field_injective g) (hessian_smul g r u t k (field_smooth g v))

omit [CompactSpace M] [BorelSpace M] [BackgroundData g] in
theorem operator_field (v : Domain g) : field g (operator g hu r t v) = hessian g r u t (field g v) := rfl

omit [CompactSpace M] [BorelSpace M] [BackgroundData g] in
/-- The pointwise eigenproblem and the eigenproblem in the smooth domain agree exactly. -/
theorem mem_eigenspace_iff (ev : ℝ) (v : Domain g) :
    v ∈ Module.End.eigenspace (operator g hu r t) ev ↔ Eigen g r u t ev (field g v) := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro eqn
    exact ⟨field_smooth g v, fun x => congrFun (congrArg (field g) eqn) x⟩
  · intro hev
    exact (field_injective g) (funext hev.2)


/-- Symmetry in the real Hilbert metric is the integrated Green identity. -/
theorem operator_symmetric : (operator g hu r t).IsSymmetric := by
  intro v w
  let : IsFiniteMeasure g.vol := BackgroundData.finite
  have h := framed_hessian_green g (BackgroundData.divergence (g := g)) r u t (field_smooth g v) (field_smooth g w)
  have hi (v w : Domain g) : Integrable (fun x => fiberPair (field g v x) (field g w x)) g.vol :=
    ((fiberPair.continuous.comp (field_smooth g v).continuous).clm_apply
      (field_smooth g w).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [inner_eq,inner_eq]
  apply sub_eq_zero.mp
  change (∫ x, fiberPair (field g (operator g hu r t v) x) (field g w x) ∂g.vol) -
    (∫ x, fiberPair (field g v x) (field g (operator g hu r t w) x) ∂g.vol) = 0
  rw [← integral_sub (hi _ _) (hi _ _)]
  simpa only [operator_field,fiberPair_apply] using h

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Physical
