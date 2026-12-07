-- Adapted from this LOT tree, x0339, commit a174047,
-- Submission/Obl/hs304_lie_of_nss/RestrictedKernel.lean; uses x0280
-- ContinuousKernel instead of duplicating x0339's generic CompactKernel proof.
import Submission.Obl.hs304_escape_cutoff_decay.ContinuousKernel
import Submission.Obl.hs304_escape_cutoff_decay.RestrictedL2
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Transport compact continuous kernel operators to an ambient restricted measure. -/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (s : Set X) (hs : MeasurableSet s)
  [CompactSpace s] [IsFiniteMeasure (μ.comap ((↑) : s → X))]

/-- Restriction of a continuous ambient kernel to a compact subtype. -/
def kernelOnSubset (k : C(X × X, ℝ)) : C(s × s, ℝ) :=
  k.comp ⟨fun p => ((p.1 : X), (p.2 : X)),
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩

/-- A continuous kernel restricted in both variables to a compact measurable set. -/
def restrictedKernelOperator (k : C(X × X, ℝ)) :
    Lp ℝ 2 (μ.restrict s) →L[ℝ] Lp ℝ 2 (μ.restrict s) :=
  (restrictedL2Equiv μ s hs).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((continuousKernelOperator (μ.comap ((↑) : s → X)) (kernelOnSubset s k)).comp
      (restrictedL2Equiv μ s hs).toContinuousLinearEquiv.toContinuousLinearMap)

lemma restrictedKernelOperator_conjugate (k : C(X × X, ℝ)) (f : Lp ℝ 2 (μ.restrict s)) :
    restrictedL2Equiv μ s hs (restrictedKernelOperator μ s hs k f) =
      continuousKernelOperator (μ.comap ((↑) : s → X)) (kernelOnSubset s k)
        (restrictedL2Equiv μ s hs f) :=
  (restrictedL2Equiv μ s hs).apply_symm_apply _

lemma restrictedKernelOperator_compact (k : C(X × X, ℝ)) :
    IsCompactOperator (restrictedKernelOperator μ s hs k) :=
  ((continuousKernelOperator_compact (μ.comap ((↑) : s → X)) (kernelOnSubset s k)).comp_clm
    (restrictedL2Equiv μ s hs).toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (restrictedL2Equiv μ s hs).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma restrictedKernelOperator_ae (k : C(X × X, ℝ)) (f : Lp ℝ 2 (μ.restrict s)) :
    restrictedKernelOperator μ s hs k f =ᵐ[μ.restrict s]
      (fun x => ∫ y, k (x, y) * f y ∂μ.restrict s) := by
  apply (ae_restrict_iff_subtype hs).mpr
  have Hout := restrictedL2Equiv_ae μ s hs (restrictedKernelOperator μ s hs k f)
  rw [restrictedKernelOperator_conjugate] at Hout
  have Hker := continuousKernelOperator_ae (μ.comap ((↑) : s → X))
    (kernelOnSubset s k) (restrictedL2Equiv μ s hs f)
  filter_upwards [Hout, Hker] with x hx hk
  refine hx.symm.trans (hk.trans ?_)
  rw [← integral_subtype_comap hs]
  apply integral_congr_ae
  filter_upwards [restrictedL2Equiv_ae μ s hs f] with y hy
  rw [hy]
  exact mul_comm _ _

lemma restrictedKernelOperator_ae_zeroExtend (k : C(X × X, ℝ))
    (f : Lp ℝ 2 (μ.restrict s)) :
    restrictedKernelOperator μ s hs k f =ᵐ[μ.restrict s]
      (fun x => ∫ y, k (x, y) * zeroExtendRestrictedL2 μ s hs f y ∂μ) := by
  filter_upwards [restrictedKernelOperator_ae μ s hs k f] with x hx
  exact hx.trans (integral_mul_zeroExtendRestrictedL2 μ s hs f (fun y => k (x, y))).symm

include hs in
/-- Integrating a continuous ambient kernel against a restricted L2 function is
continuous on the whole ambient space. Only the integration variable ranges
over a compact set. -/
lemma continuous_restrictedKernelIntegral (k : C(X × X, ℝ))
    (f : Lp ℝ 2 (μ.restrict s)) :
    Continuous (fun x => ∫ y, k (x, y) * f y ∂μ.restrict s) := by
  let q : C(X × s, ℝ) := k.comp ⟨fun p => (p.1, (p.2 : X)),
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have H : Continuous (fun x => inner ℝ
      (ContinuousMap.toLp 2 (μ.comap ((↑) : s → X)) ℝ (q.curry x))
      (restrictedL2Equiv μ s hs f)) :=
    ((ContinuousMap.toLp 2 (μ.comap ((↑) : s → X)) ℝ).continuous.comp
      q.curry.continuous).inner continuous_const
  apply H.congr
  intro x
  rw [L2.inner_def, ← integral_subtype_comap hs]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (μ.comap ((↑) : s → X)) (q.curry x), restrictedL2Equiv_ae μ s hs f] with y hy hf
  simp only [RCLike.inner_apply, conj_trivial, hy, hf]
  exact mul_comm _ _

lemma restrictedKernelOperator_isSymmetric
    (k : C(X × X, ℝ)) (hk : ∀ x y, k (x, y) = k (y, x)) :
    (restrictedKernelOperator μ s hs k).IsSymmetric := by
  intro f g
  change inner ℝ (restrictedKernelOperator μ s hs k f) g =
    inner ℝ f (restrictedKernelOperator μ s hs k g)
  rw [← (restrictedL2Equiv μ s hs).inner_map_map (restrictedKernelOperator μ s hs k f) g,
    ← (restrictedL2Equiv μ s hs).inner_map_map f (restrictedKernelOperator μ s hs k g),
    restrictedKernelOperator_conjugate, restrictedKernelOperator_conjugate]
  exact (continuousKernelOperator_symmetric (μ.comap ((↑) : s → X)) (kernelOnSubset s k)
    (fun x y => hk x y) _ _).symm

end
end Submission.Obl.hs304_escape_cutoff_decay
