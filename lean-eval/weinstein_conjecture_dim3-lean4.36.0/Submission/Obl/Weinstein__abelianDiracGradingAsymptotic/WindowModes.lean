import Submission.Lib.FramedHeatTrace
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.PhysicalPencil

/-! # Counting a half-open window in physical L² -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open MeasureTheory Set Filter
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private def asSection : C(M, Fiber) →ₗ[ℝ] (M → Variation) where
  toFun v x := fiberEquiv.symm (v x)
  map_add' _ _ := funext fun _ => fiberEquiv.symm.map_add _ _
  map_smul' _ _ := funext fun _ => fiberEquiv.symm.map_smul _ _

omit [MeasurableSpace M] in
private theorem asSection_inj :
    Function.Injective (asSection (M := M)) :=
  fun _ _ h => ContinuousMap.ext fun x => fiberEquiv.symm.injective (congrFun h x)

private def asFiber (v : M → Variation) (hv : Continuous v) : C(M, Fiber) :=
  ⟨fun x => fiberEquiv (v x), fiberEquiv.continuous.comp hv⟩

omit [MeasurableSpace M] in
private theorem asSection_asFiber (v : M → Variation) (hv : Continuous v) :
    asSection (asFiber v hv) = v := funext fun x => fiberEquiv.symm_apply_apply (v x)

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]

private theorem finite_window {ι : Type*} {e : ι → ℝ} {w W : ℝ} (hW : 0 < W)
    (hsum : Summable fun i => gaussianWeight (e i / W)) :
    {i | e i ∈ Ico 0 w}.Finite := by
  have hf := eventually_cofinite.mp (hsum.tendsto_cofinite_zero.eventually_lt_const
    (Real.exp_pos (-((w / W)^2)/4)))
  apply hf.subset
  intro i ⟨h₀, hw⟩
  apply not_lt.mpr (Real.exp_le_exp.mpr _)
  have hsq := pow_le_pow_left₀ (div_nonneg h₀ hW.le) (div_le_div_of_nonneg_right hw.le hW.le) 2
  linarith

/-- The numerical positive window count of any smooth complete real
eigenbasis agrees with the rank of the span of all pointwise eigenvectors. -/
theorem windowRank_eq_count [g.vol.IsOpenPosMeasure]
    {r s : ℝ} {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
    (m : Modes g r ⟨P,F,0⟩ s)
    (hweak : ∀ i, WeakEigen g r ⟨P,F,0⟩ s (m.ev i) (m.basis i))
    {W : ℝ} (hW : 0 < W) (hsum : Summable fun i => gaussianWeight (m.ev i / W)) (w : ℝ) :
    (windowRank g r ⟨P,F,0⟩ s w : ℝ) =
      ∑' i, (Ico 0 w).indicator 1 (m.ev i) := by
  classical
  let S := (finite_window (w := w) hW hsum).toFinset
  have hS (i : m.carrier) : i ∈ S ↔ m.ev i ∈ Ico 0 w := Set.Finite.mem_toFinset _
  let b (i : m.carrier) := asFiber i.val (m.eigen i).1.continuous
  let L := ContinuousMap.toLp 2 g.vol ℝ (E := Fiber)
  have hL (i : m.carrier) : L (b i) = m.basis i := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) g.vol (b i)).trans (m.represents i).symm
  have hlin : LinearIndependent ℝ b := by
    apply LinearIndependent.of_comp L.toLinearMap
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hL] using
      m.basis.orthonormal.linearIndependent
  let v (i : S) : M → Variation := i.val.val
  have hli : LinearIndependent ℝ v := by
    convert (hlin.comp ((↑) : S → m.carrier) Subtype.val_injective).map'
      (asSection (M := M)) (LinearMap.ker_eq_bot.mpr asSection_inj) using 1
    exact funext fun i => (asSection_asFiber _ (m.eigen i.val).1.continuous).symm
  let eigens := {f : M → Variation | ∃ ev ∈ Ico 0 w, Eigen g r ⟨P,F,0⟩ s ev f}
  have hspan : Submodule.span ℝ eigens = Submodule.span ℝ (range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro f ⟨e, he, heig⟩
      let z := asFiber f heig.1.continuous
      have hz := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) g.vol z
      let coeff := m.basis.repr (L z)
      have hzero (i : m.carrier) (hi : i ∉ S) : coeff i = 0 := by
        have h := eigen_overlap g heig hz (hweak i)
        have hne : m.ev i - e ≠ 0 := sub_ne_zero.mpr (fun h => hi ((hS i).mpr (h ▸ he)))
        simp only [sub_self, zero_mul] at h
        exact (m.basis.repr_apply_apply _ _).trans
          ((real_inner_comm _ _).trans ((mul_eq_zero.mp h).resolve_left hne))
      have heq : (∑ i ∈ S, coeff i • m.basis i) = L z := by
        rw [← (m.basis.hasSum_repr (L z)).tsum_eq]
        exact (tsum_eq_sum fun i hi => by rw [show m.basis.repr (L z) i = 0 from hzero i hi, zero_smul]).symm
      have hc : (∑ i ∈ S, coeff i • b i) = z := by
        apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) g.vol
        change L _ = L z
        simpa only [map_sum, map_smul, hL] using heq
      rw [← asSection_asFiber f heig.1.continuous, ← show _ = asFiber f heig.1.continuous from hc, map_sum]
      apply Submodule.sum_mem
      intro i hi
      rw [map_smul, show asSection (b i) = i.val from asSection_asFiber _ _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨m.ev i.val, (hS _).mp i.property, m.eigen _⟩
  change (Module.finrank ℝ (Submodule.span ℝ eigens) : ℝ) = _
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, tsum_eq_sum (s := S)]
  · simp [indicator, ← hS]
  · intro i hi
    exact indicator_of_notMem (fun h => hi ((hS i).mpr h)) _

end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
