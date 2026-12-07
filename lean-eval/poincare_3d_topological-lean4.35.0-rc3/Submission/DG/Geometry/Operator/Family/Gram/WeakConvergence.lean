-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Compactness/Basic.lean, DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Quadratic/WeakConvergence.lean, DifferentialGeometry/Geometry/Operator/Family/Gram/WeakConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Submission.DG.Analysis.Calculus.Compactness.ArzelaAscoli
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.H1.Compactness.Modulus
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Submission.DG.Analysis.Parabolic.TimeSobolev.Operator.WeakConvergence
import Submission.DG.Analysis.Parabolic.TimeSobolev.Quadratic.Basic
import Submission.DG.Geometry.Operator.Family.Gram.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Compactness/Basic.lean ======
section


set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem integral_uIoc_le (f : timeL2 X T) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ∫ s in uIoc a b, ‖f s‖ ≤ Real.sqrt |b - a| * ‖f‖ := by
  let μ : Measure ℝ := volume.restrict (uIoc a b)
  have hsub : uIoc a b ⊆ Icc (0 : ℝ) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have hle : μ ≤ timeMeasure T := by
    exact Measure.restrict_mono hsub le_rfl
  have hmeas : AEStronglyMeasurable (fun s => f s) μ :=
    (Lp.aestronglyMeasurable f).mono_measure hle
  have hmono : eLpNorm (fun s => f s) 2 μ ≤
      eLpNorm (fun s => f s) 2 (timeMeasure T) :=
    eLpNorm_mono_measure _ hle
  have hne : eLpNorm (fun s => f s) 2 μ ≠ ∞ :=
    (hmono.trans_lt (Lp.eLpNorm_ne_top f).lt_top).ne
  have hint : ∫ s in uIoc a b, ‖f s‖ =
      (eLpNorm (fun s => f s) 1 μ).toReal := by
    rw [show (∫ s in uIoc a b, ‖f s‖) = ∫ s, ‖f s‖ ∂μ from rfl,
      integral_norm_eq_lintegral_enorm hmeas, eLpNorm_one_eq_lintegral_enorm hmeas]
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μ) (p := 1) (q := 2) (by norm_num) hmeas
  have hfin : eLpNorm (fun s => f s) 2 μ *
      μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    refine ENNReal.mul_ne_top hne ?_
    simp only [μ, Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)
  rw [hint]
  refine le_trans (ENNReal.toReal_mono hfin hholder) ?_
  rw [ENNReal.toReal_mul, show μ Set.univ = ENNReal.ofReal |b - a| by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_uIoc],
    show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by
      norm_num,
    toReal_ofReal_rpow_half, mul_comm (Real.sqrt |b - a|) ‖f‖]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hmono

namespace timeH1

omit [CompleteSpace X] in
theorem toFun_sub_le (u : timeH1 X T) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ‖u.toFun b - u.toFun a‖ ≤ Real.sqrt |b - a| * ‖u.deriv‖ := by
  rw [u.toFun_sub_toFun ha hb]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (TimeSobolev.integral_uIoc_le u.deriv ha hb)

private def evalAt (t : Icc (0 : ℝ) T) : timeH1 X T →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun u => u.toFun t
      map_add' := fun u v => toFun_add u v t.property
      map_smul' := fun c u => toFun_smul c u t.property }
    (1 + Real.sqrt T) fun u => u.norm_toFun_le_norm t.property

omit [CompleteSpace X] in
@[simp]
private theorem evalAt_apply (t : Icc (0 : ℝ) T) (u : timeH1 X T) :
    evalAt t u = u.toFun t :=
  rfl

private def contRep (u : timeH1 X T) : C(Icc (0 : ℝ) T, X) :=
  ⟨fun t => u.toFun t, u.continuousOn_toFun.domRestrict⟩

omit [CompleteSpace X] in
@[simp]
private theorem contRep_apply (u : timeH1 X T) (t : Icc (0 : ℝ) T) :
    contRep u t = u.toFun t :=
  rfl

section Hilbert

variable {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem compact_subseq (u : ℕ → timeH1 Y T) {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (phi : ℕ → ℕ) (uLim : timeH1 Y T),
      StrictMono phi ∧
        (∀ z, Tendsto (fun n => inner ℝ (u (phi n)) z) atTop
          (nhds (inner ℝ uLim z))) ∧
        TendstoUniformly
          (fun n (t : Icc (0 : ℝ) T) => (u (phi n)).toFun t)
          (fun t => uLim.toFun t) atTop := by
  let f : ℕ → C(Icc (0 : ℝ) T, Y) := fun n => contRep (u n)
  have hmod : Tendsto (fun r : ℝ => C * Real.sqrt r) (nhds 0) (nhds 0) := by
    have hcont : ContinuousAt (fun r : ℝ => C * Real.sqrt r) 0 :=
      Real.continuous_sqrt.continuousAt.const_mul C
    simpa only [ContinuousAt, Real.sqrt_zero, mul_zero] using hcont
  have hequi : Equicontinuous (fun n => (f n : Icc (0 : ℝ) T → Y)) := by
    refine Metric.equicontinuous_of_continuity_modulus
      (fun r : ℝ => C * Real.sqrt r) hmod _ ?_
    intro a b n
    simp only [f, contRep_apply, dist_eq_norm]
    change ‖(u n).toFun a - (u n).toFun b‖ ≤ C * Real.sqrt (dist a b)
    calc
      ‖(u n).toFun a - (u n).toFun b‖
          = ‖(u n).toFun b - (u n).toFun a‖ := norm_sub_rev _ _
      _ ≤ Real.sqrt |(b : ℝ) - a| * ‖(u n).deriv‖ :=
        (u n).toFun_sub_le a.property b.property
      _ ≤ Real.sqrt |(b : ℝ) - a| * C := by
        exact mul_le_mul_of_nonneg_left ((u n).norm_deriv_le.trans (hu n))
          (Real.sqrt_nonneg _)
      _ = C * Real.sqrt (dist a b) := by
        rw [mul_comm]
        congr 2
        simpa [Real.dist_eq, abs_sub_comm] using
          (congrArg Real.sqrt (Subtype.dist_eq a b)).symm
  have hbdd : ∀ t : Icc (0 : ℝ) T, ∃ M : ℝ, ∀ n, ‖f n t‖ ≤ M := by
    intro t
    refine ⟨(1 + Real.sqrt T) * C, fun n => ?_⟩
    calc
      ‖f n t‖ = ‖(u n).toFun t‖ := rfl
      _ ≤ (1 + Real.sqrt T) * ‖u n‖ := (u n).norm_toFun_le_norm t.property
      _ ≤ (1 + Real.sqrt T) * C := by
        exact mul_le_mul_of_nonneg_left (hu n) (by positivity)
  rcases DifferentialGeometry.CheegerGromovCompactness.arzelaAscoli_subseq_vec f hequi hbdd with
    ⟨phi₁, g, hphi₁, hg⟩
  have hguniform : TendstoUniformly (fun n => f (phi₁ n)) g atTop :=
    tendstoUniformlyOn_univ.mp (hg Set.univ isCompact_univ)
  let w : ℕ → WeakDual ℝ (timeH1 Y T) := fun n =>
    StrongDual.toWeakDual (innerSL ℝ (u (phi₁ n)))
  have hwmem : ∀ n, w n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (timeH1 Y T)) C := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖WeakDual.toStrongDual
      (StrongDual.toWeakDual (innerSL ℝ (u (phi₁ n))))‖ ≤ C
    rw [WeakDual.toStrongDual, LinearEquiv.symm_apply_apply, innerSL_apply_norm]
    exact hu (phi₁ n)
  let : SecondCountableTopology Y := inferInstance
  let : TopologicalSpace.SeparableSpace Y := inferInstance
  let : IsSeparable (timeMeasure T) := inferInstance
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (timeL2 Y T) := Lp.SecondCountableTopology
  let : SecondCountableTopology (timeH1 Y T) := by
    unfold timeH1
    exact WithLp.secondCountableTopology 2 Y (timeL2 Y T)
  let : TopologicalSpace.SeparableSpace (timeH1 Y T) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  rcases WeakDual.isSeqCompact_closedBall ℝ (timeH1 Y T)
      (0 : StrongDual ℝ (timeH1 Y T)) C hwmem with
    ⟨wLim, _hwLim, phi₂, hphi₂, hw⟩
  let uLim : timeH1 Y T :=
    (InnerProductSpace.toDual ℝ (timeH1 Y T)).symm (WeakDual.toStrongDual wLim)
  have hweak : ∀ z, Tendsto (fun n => inner ℝ (u (phi₁ (phi₂ n))) z) atTop
      (nhds (inner ℝ uLim z)) := by
    intro z
    have heval := (WeakDual.eval_continuous z).continuousAt.tendsto.comp hw
    simpa only [Function.comp_apply, Function.comp_def, w, StrongDual.toWeakDual_apply,
      WeakDual.toStrongDual_apply, innerSL_apply_apply, uLim,
      InnerProductSpace.toDual_symm_apply] using heval
  have hguniform' : TendstoUniformly (fun n => f (phi₁ (phi₂ n))) g atTop := by
    intro V hV
    have h := hphi₂.tendsto_atTop.eventually (hguniform V hV)
    change ∀ᶠ n in atTop, ∀ x, (g x, f (phi₁ (phi₂ n)) x) ∈ V at h
    exact h
  have hgeq : ∀ t : Icc (0 : ℝ) T, g t = uLim.toFun t := by
    intro t
    apply ext_inner_right ℝ
    intro y
    have hgpoint := hguniform'.tendsto_at t
    have hginner : Tendsto
        (fun n => inner ℝ ((u (phi₁ (phi₂ n))).toFun t) y) atTop
        (nhds (inner ℝ (g t) y)) := by
      simpa only [f, contRep_apply] using hgpoint.inner tendsto_const_nhds
    have hwinner := hweak ((evalAt (X := Y) t).adjoint y)
    have hulim : Tendsto
        (fun n => inner ℝ ((u (phi₁ (phi₂ n))).toFun t) y) atTop
        (nhds (inner ℝ (uLim.toFun t) y)) := by
      simpa only [ContinuousLinearMap.adjoint_inner_right, evalAt_apply] using hwinner
    exact tendsto_nhds_unique hginner hulim
  refine ⟨phi₁ ∘ phi₂, uLim, hphi₁.comp hphi₂, ?_, ?_⟩
  · simpa only [Function.comp_apply] using hweak
  · have hgfun : (fun t : Icc (0 : ℝ) T => uLim.toFun t) = g :=
      funext fun t => (hgeq t).symm
    rw [hgfun]
    intro V hV
    have h := hguniform' V hV
    change ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) T,
      (g t, (u (phi₁ (phi₂ n))).toFun t) ∈ V
    change ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) T,
      (g t, f (phi₁ (phi₂ n)) t) ∈ V at h
    simpa only [f, contRep_apply] using h

private theorem compact_subseq_fin_aux {m : ℕ} (T : Fin m → ℝ)
    (u : (i : Fin m) → ℕ → timeH1 Y (T i)) (C : Fin m → ℝ)
    (hu : ∀ i n, ‖u i n‖ ≤ C i) :
    ∃ (phi : ℕ → ℕ) (uLim : (i : Fin m) → timeH1 Y (T i)),
      StrictMono phi ∧
        (∀ i z, Tendsto (fun n => inner ℝ (u i (phi n)) z) atTop
          (nhds (inner ℝ (uLim i) z))) ∧
        (∀ i, TendstoUniformly
          (fun n (t : Icc (0 : ℝ) (T i)) => (u i (phi n)).toFun t)
          (fun t => (uLim i).toFun t) atTop) := by
  induction m with
  | zero =>
      refine ⟨id, fun i => Fin.elim0 i, fun _ _ h => h, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ m ih =>
      let T₀ : Fin m → ℝ := fun i => T i.castSucc
      let u₀ : (i : Fin m) → ℕ → timeH1 Y (T₀ i) := fun i => u i.castSucc
      let C₀ : Fin m → ℝ := fun i => C i.castSucc
      have hu₀ : ∀ i n, ‖u₀ i n‖ ≤ C₀ i := fun i n => hu i.castSucc n
      obtain ⟨phi₀, uLim₀, hphi₀, hweak₀, huniform₀⟩ := ih T₀ u₀ C₀ hu₀
      let iLast : Fin (m + 1) := Fin.last m
      let uLast : ℕ → timeH1 Y (T iLast) := fun n => u iLast (phi₀ n)
      have huLast : ∀ n, ‖uLast n‖ ≤ C iLast := fun n => hu iLast (phi₀ n)
      obtain ⟨psi, uLimLast, hpsi, hweakLast, huniformLast⟩ :=
        compact_subseq uLast huLast
      let phi : ℕ → ℕ := phi₀ ∘ psi
      let uLim : (i : Fin (m + 1)) → timeH1 Y (T i) :=
        fun i => Fin.lastCases uLimLast (fun j => uLim₀ j) i
      refine ⟨phi, uLim, hphi₀.comp hpsi, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro z
          simpa only [phi, uLast, iLast, Function.comp_apply, uLim,
            Fin.lastCases_last] using hweakLast z
        · intro z
          have hz := (hweak₀ j z).comp hpsi.tendsto_atTop
          simpa only [phi, u₀, T₀, Function.comp_apply, Function.comp_def, uLim,
            Fin.lastCases_castSucc] using hz
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [phi, uLast, iLast, Function.comp_apply, uLim,
            Fin.lastCases_last] using huniformLast
        · intro V hV
          have hVevent := hpsi.tendsto_atTop.eventually (huniform₀ j V hV)
          simpa only [phi, u₀, T₀, Function.comp_apply, uLim,
            Fin.lastCases_castSucc] using hVevent

theorem compact_subseq_fin {m : ℕ} (T : Fin m → ℝ)
    (u : (i : Fin m) → ℕ → timeH1 Y (T i)) (C : Fin m → ℝ)
    (hu : ∀ i n, ‖u i n‖ ≤ C i) :
    ∃ (phi : ℕ → ℕ) (uLim : (i : Fin m) → timeH1 Y (T i)),
      StrictMono phi ∧
        (∀ i (z : timeL2 Y (T i)),
          Tendsto (fun n => inner ℝ (u i (phi n)).deriv z) atTop
            (nhds (inner ℝ (uLim i).deriv z))) ∧
        (∀ i, TendstoUniformly
          (fun n (t : Icc (0 : ℝ) (T i)) => (u i (phi n)).toFun t)
          (fun t => (uLim i).toFun t) atTop) := by
  obtain ⟨phi, uLim, hphi, hweak, huniform⟩ := compact_subseq_fin_aux T u C hu
  refine ⟨phi, uLim, hphi, ?_, huniform⟩
  intro i z
  have hz := hweak i (timeH1.mk 0 z)
  simpa only [timeH1.inner_def, initial_mk, deriv_mk, inner_zero_right, zero_add] using hz

end Hilbert

end timeH1

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/H1/Compactness/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Quadratic/WeakConvergence.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

open scoped Interval ENNReal in
theorem isBoundedUnder_norm_integral_inner_of_tendstoUniformlyOn
    (A : ℕ → ℝ → X →L[ℝ] X) (ALim : ℝ → X →L[ℝ] X)
    (hA : ∀ n, ContinuousOn (A n) (Icc (0 : ℝ) T))
    (hALim : ContinuousOn ALim (Icc (0 : ℝ) T))
    (hconv : TendstoUniformlyOn A ALim atTop (Icc (0 : ℝ) T))
    (hT : 0 ≤ T) (u : ℕ → timeL2 X T) (uLim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop (nhds (inner ℝ uLim z))) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ ‖∫ t in (0 : ℝ)..T, inner ℝ (A n t (u n t)) (u n t)‖) := by
  have hALp : ∀ n, MemLp (A n) ∞ (timeMeasure T) := by
    intro n
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hA n).norm
    apply memLp_top_of_bound ((hA n).aestronglyMeasurable measurableSet_Icc) C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC ⟨t, ht, rfl⟩
  let C : ℕ → NNReal := fun n => (lpNorm (A n) ∞ (timeMeasure T)).toNNReal
  have hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ) := fun n =>
    (ae_le_lpNorm_exponent_top (hALp n)).mono fun _ ht =>
      ht.trans (Real.le_coe_toNNReal _)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hALim.norm
  let B : NNReal := (1 + D).toNNReal
  have hB : ∀ᶠ n in atTop, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (B : ℝ) := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc
      ‖A n t‖ ≤ ‖A n t - ALim t‖ + ‖ALim t‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + D := add_le_add (by
        simpa only [dist_eq_norm, norm_sub_rev] using (hn t ht).le)
        (hD ⟨t, ht, rfl⟩)
      _ ≤ (B : ℝ) := Real.le_coe_toNNReal _
  obtain ⟨D, huD⟩ := banach_steinhaus (g := fun n ↦ innerSL ℝ (u n)) fun z ↦ by
    simpa only [innerSL_apply_apply, forall_mem_range] using
      (isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto (fun n ↦ inner ℝ (u n) z) (hu z)))
  have hnorm : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖) := by
    refine ⟨D, ?_⟩
    change ∀ᶠ n in atTop, ‖u n‖ ≤ D
    refine Eventually.of_forall fun n ↦ ?_
    simpa only [innerSL_apply_norm] using huD n
  have hb := isBoundedUnder_norm_timeQuad A
    (fun n => (hALp n).aestronglyMeasurable) C hC B hB u hnorm
  simpa only [timeQuad_eq_integral _ _ _ _ hT] using hb

private theorem timeOp_pos
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (hself : ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A t))
    (hpos : ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A t x) x) :
    (timeOp A hA C hC).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨?_, fun u ↦ timeQuad_nonneg A hA C hC hpos u⟩
  intro u v
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [timeOp_apply_ae A hA C hC u,
    timeOp_apply_ae A hA C hC v, hself] with t hu hv ht
  change inner ℝ ((timeOp A hA C hC u) t) (v t) =
    inner ℝ (u t) ((timeOp A hA C hC v) t)
  rw [hu, hv]
  exact ht.isSymmetric (u t) (v t)

theorem timeQuad_weak_lim
    (A : ℕ → ℝ → X →L[ℝ] X) (A_lim : ℝ → X →L[ℝ] X)
    (hA : ∀ n, AEStronglyMeasurable (A n) (timeMeasure T))
    (hA_lim : AEStronglyMeasurable A_lim (timeMeasure T))
    (C : ℕ → NNReal) (C_lim : NNReal)
    (hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ))
    (hC_lim : ∀ᵐ t ∂timeMeasure T, ‖A_lim t‖ ≤ (C_lim : ℝ))
    (ε : ℕ → NNReal) (hε : Tendsto ε atTop (nhds 0))
    (hconv : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t - A_lim t‖ ≤ (ε n : ℝ))
    (hself : ∀ n, ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A n t))
    (hpos : ∀ n, ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A n t x) x)
    (u : ℕ → timeL2 X T) (u_lim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop
      (nhds (inner ℝ u_lim z))) :
    timeQuad A_lim hA_lim C_lim hC_lim u_lim ≤
      liminf (fun n ↦ timeQuad (A n) (hA n) (C n) (hC n) (u n)) atTop := by
  let L : timeL2 X T →L[ℝ] timeL2 X T := timeOp A_lim hA_lim C_lim hC_lim
  let Ln : ℕ → timeL2 X T →L[ℝ] timeL2 X T :=
    fun n ↦ timeOp (A n) (hA n) (C n) (hC n)
  let q : ℕ → ℝ := fun n ↦ inner ℝ (Ln n (u n)) (u n)
  let qlim : ℝ := inner ℝ (L u_lim) u_lim
  have hcross : Tendsto (fun n ↦ inner ℝ (Ln n (u n)) u_lim) atTop
      (nhds qlim) := by
    simpa only [Ln, L, qlim] using
      timeOp_weak_lim A A_lim hA hA_lim C C_lim hC hC_lim ε hε hconv
        u u_lim hu u_lim
  have hu_const : ∀ z, Tendsto (fun _n : ℕ ↦ inner ℝ u_lim z) atTop
      (nhds (inner ℝ u_lim z)) := fun z ↦ tendsto_const_nhds
  have hfixed : Tendsto (fun n ↦ inner ℝ (Ln n u_lim) u_lim) atTop
      (nhds qlim) := by
    simpa only [Ln, L, qlim] using
      timeOp_weak_lim A A_lim hA hA_lim C C_lim hC hC_lim ε hε hconv
        (fun _ ↦ u_lim) u_lim hu_const u_lim
  have hlower (n : ℕ) :
      2 * inner ℝ (Ln n (u n)) u_lim - inner ℝ (Ln n u_lim) u_lim ≤ q n := by
    have hLn := timeOp_pos (A n) (hA n) (C n) (hC n) (hself n) (hpos n)
    have hnonneg := hLn.inner_nonneg_left (u n - u_lim)
    have hsymm := hLn.inner_left_eq_inner_right (u n) u_lim
    have hsymm' : inner ℝ (Ln n (u n)) u_lim =
        inner ℝ (u n) (Ln n u_lim) := by
      simpa only [Ln] using hsymm
    have hcross' : inner ℝ (Ln n u_lim) (u n) =
        inner ℝ (Ln n (u n)) u_lim :=
      (real_inner_comm (u n) (Ln n u_lim)).trans hsymm'.symm
    change 0 ≤ inner ℝ (Ln n (u n - u_lim)) (u n - u_lim) at hnonneg
    simp only [map_sub, inner_sub_left, inner_sub_right] at hnonneg
    rw [hcross'] at hnonneg
    dsimp only [q]
    linarith
  have hrhs : Tendsto
      (fun n ↦ 2 * inner ℝ (Ln n (u n)) u_lim - inner ℝ (Ln n u_lim) u_lim)
      atTop (nhds qlim) := by
    convert (hcross.const_mul 2).sub hfixed using 1
    all_goals ring_nf
  obtain ⟨D, huD⟩ := banach_steinhaus (g := fun n ↦ innerSL ℝ (u n)) fun z ↦ by
    simpa only [innerSL_apply_apply, forall_mem_range] using
      (isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto (fun n ↦ inner ℝ (u n) z) (hu z)))
  have hu_norm (n : ℕ) : ‖u n‖ ≤ D := by
    simpa only [innerSL_apply_norm] using huD n
  have hop (n : ℕ) : ‖Ln n - L‖ ≤ (ε n : ℝ) := by
    have heq : Ln n - L = timeOp (fun t ↦ A n t - A_lim t)
        ((hA n).sub hA_lim) (ε n) (hconv n) := by
      ext f
      filter_upwards [Lp.coeFn_sub (Ln n f) (L f),
        timeOp_apply_ae (A n) (hA n) (C n) (hC n) f,
        timeOp_apply_ae A_lim hA_lim C_lim hC_lim f,
        timeOp_apply_ae (fun t ↦ A n t - A_lim t)
          ((hA n).sub hA_lim) (ε n) (hconv n) f]
        with t hsub hAn hAlim hdiff
      change ((Ln n f - L f : timeL2 X T) : ℝ → X) t =
        (timeOp (fun t ↦ A n t - A_lim t) ((hA n).sub hA_lim)
          (ε n) (hconv n) f : ℝ → X) t
      rw [hsub, Pi.sub_apply, hAn, hAlim, hdiff,
        sub_apply]
    rw [heq]
    exact timeOp_norm_le _ _ _ _
  have hε_real : Tendsto (fun n ↦ (ε n : ℝ)) atTop (nhds 0) :=
    NNReal.tendsto_coe.2 hε
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto (fun n ↦ (ε n : ℝ)) hε_real)
  have hεK (n : ℕ) : (ε n : ℝ) ≤ K := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using
      hK (ε n : ℝ) ⟨n, rfl⟩
  have hLnorm : ‖L‖ ≤ (C_lim : ℝ) := timeOp_norm_le _ _ _ _
  have hLn_norm (n : ℕ) : ‖Ln n‖ ≤ K + (C_lim : ℝ) := by
    calc
      ‖Ln n‖ ≤ ‖Ln n - L‖ + ‖L‖ := by
        simpa only [sub_add_cancel] using norm_add_le (Ln n - L) L
      _ ≤ K + (C_lim : ℝ) := add_le_add (hop n |>.trans (hεK n)) hLnorm
  have hD : 0 ≤ D := (norm_nonneg (u 0)).trans (hu_norm 0)
  have hOp : 0 ≤ K + (C_lim : ℝ) :=
    (norm_nonneg (Ln 0)).trans (hLn_norm 0)
  have hq_upper (n : ℕ) : q n ≤ (K + (C_lim : ℝ)) * D * D := by
    calc
      q n ≤ |inner ℝ (Ln n (u n)) (u n)| := le_abs_self _
      _ ≤ ‖Ln n (u n)‖ * ‖u n‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Ln n‖ * ‖u n‖) * ‖u n‖ := by
        gcongr
        exact (Ln n).le_opNorm (u n)
      _ ≤ ((K + (C_lim : ℝ)) * ‖u n‖) * ‖u n‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hLn_norm n) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ((K + (C_lim : ℝ)) * D) * ‖u n‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_norm n) hOp)
          (norm_nonneg _)
      _ ≤ ((K + (C_lim : ℝ)) * D) * D := by
        exact mul_le_mul_of_nonneg_left (hu_norm n) (mul_nonneg hOp hD)
  have hcob : IsCoboundedUnder (· ≥ ·) atTop q :=
    isCoboundedUnder_ge_of_le atTop hq_upper
  have hliminf : qlim ≤ liminf q atTop := by
    apply le_of_forall_lt
    intro r hr
    let s : ℝ := (r + qlim) / 2
    have hrs : r < s := by dsimp only [s]; linarith
    have hslt : s < qlim := by dsimp only [s]; linarith
    have hevR : ∀ᶠ n in atTop,
        s < 2 * inner ℝ (Ln n (u n)) u_lim - inner ℝ (Ln n u_lim) u_lim :=
      (tendsto_order.1 hrhs).1 s hslt
    have hevQ : ∀ᶠ n in atTop, s ≤ q n :=
      hevR.mono fun n hn ↦ (le_of_lt hn).trans (hlower n)
    exact hrs.trans_le (le_liminf_of_le hcob hevQ)
  simpa only [q, qlim, timeQuad, Ln, L] using hliminf

theorem timeQuad_weak_uniform
    (A : ℕ → ℝ → X →L[ℝ] X) (A_lim : ℝ → X →L[ℝ] X)
    (hA : ∀ n, AEStronglyMeasurable (A n) (timeMeasure T))
    (hA_lim : AEStronglyMeasurable A_lim (timeMeasure T))
    (C : ℕ → NNReal) (C_lim : NNReal)
    (hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ))
    (hC_lim : ∀ᵐ t ∂timeMeasure T, ‖A_lim t‖ ≤ (C_lim : ℝ))
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ t ∂timeMeasure T, ‖A n t - A_lim t‖ ≤ δ)
    (hself : ∀ n, ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A n t))
    (hpos : ∀ n, ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A n t x) x)
    (u : ℕ → timeL2 X T) (u_lim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop
      (nhds (inner ℝ u_lim z))) :
    timeQuad A_lim hA_lim C_lim hC_lim u_lim ≤
      liminf (fun n ↦ timeQuad (A n) (hA n) (C n) (hC n) (u n)) atTop := by
  let L : timeL2 X T →L[ℝ] timeL2 X T := timeOp A_lim hA_lim C_lim hC_lim
  let Ln : ℕ → timeL2 X T →L[ℝ] timeL2 X T :=
    fun n ↦ timeOp (A n) (hA n) (C n) (hC n)
  let q : ℕ → ℝ := fun n ↦ inner ℝ (Ln n (u n)) (u n)
  let qlim : ℝ := inner ℝ (L u_lim) u_lim
  have hcross : Tendsto (fun n ↦ inner ℝ (Ln n (u n)) u_lim) atTop
      (nhds qlim) := by
    simpa only [Ln, L, qlim] using
      timeOp_weak_uniform A A_lim hA hA_lim C C_lim hC hC_lim hconv
        u u_lim hu u_lim
  have hu_const : ∀ z, Tendsto (fun _n : ℕ ↦ inner ℝ u_lim z) atTop
      (nhds (inner ℝ u_lim z)) := fun z ↦ tendsto_const_nhds
  have hfixed : Tendsto (fun n ↦ inner ℝ (Ln n u_lim) u_lim) atTop
      (nhds qlim) := by
    simpa only [Ln, L, qlim] using
      timeOp_weak_uniform A A_lim hA hA_lim C C_lim hC hC_lim hconv
        (fun _ ↦ u_lim) u_lim hu_const u_lim
  have hlower (n : ℕ) :
      2 * inner ℝ (Ln n (u n)) u_lim - inner ℝ (Ln n u_lim) u_lim ≤ q n := by
    have hLn := timeOp_pos (A n) (hA n) (C n) (hC n) (hself n) (hpos n)
    have hnonneg := hLn.inner_nonneg_left (u n - u_lim)
    have hsymm := hLn.inner_left_eq_inner_right (u n) u_lim
    have hsymm' : inner ℝ (Ln n (u n)) u_lim =
        inner ℝ (u n) (Ln n u_lim) := by
      simpa only [Ln] using hsymm
    have hcross' : inner ℝ (Ln n u_lim) (u n) =
        inner ℝ (Ln n (u n)) u_lim :=
      (real_inner_comm (u n) (Ln n u_lim)).trans hsymm'.symm
    change 0 ≤ inner ℝ (Ln n (u n - u_lim)) (u n - u_lim) at hnonneg
    simp only [map_sub, inner_sub_left, inner_sub_right] at hnonneg
    rw [hcross'] at hnonneg
    dsimp only [q]
    linarith
  have hrhs : Tendsto
      (fun n ↦ 2 * inner ℝ (Ln n (u n)) u_lim - inner ℝ (Ln n u_lim) u_lim)
      atTop (nhds qlim) := by
    convert (hcross.const_mul 2).sub hfixed using 1
    all_goals ring_nf
  obtain ⟨D, huD⟩ := banach_steinhaus (g := fun n ↦ innerSL ℝ (u n)) fun z ↦ by
    simpa only [innerSL_apply_apply, forall_mem_range] using
      (isBounded_iff_forall_norm_le.1
        (Metric.isBounded_range_of_tendsto (fun n ↦ inner ℝ (u n) z) (hu z)))
  have hnorm : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖) := by
    refine ⟨D, ?_⟩
    change ∀ᶠ n in atTop, ‖u n‖ ≤ D
    refine Eventually.of_forall fun n ↦ ?_
    simpa only [innerSL_apply_norm] using huD n
  have hbound : ∀ᶠ n in atTop, ∀ᵐ t ∂timeMeasure T,
      ‖A n t‖ ≤ ((1 + C_lim : NNReal) : ℝ) := by
    filter_upwards [hconv 1 zero_lt_one] with n hn
    filter_upwards [hn, hC_lim] with t ht ht'
    calc
      ‖A n t‖ ≤ ‖A n t - A_lim t‖ + ‖A_lim t‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + (C_lim : ℝ) := add_le_add ht ht'
      _ = ((1 + C_lim : NNReal) : ℝ) := by simp only [NNReal.coe_add, NNReal.coe_one]
  obtain ⟨B, hB⟩ := isBoundedUnder_norm_timeQuad A hA C hC (1 + C_lim) hbound u hnorm
  have hq_upper : ∀ᶠ n in atTop, q n ≤ B := by
    filter_upwards [hB] with n hn
    change ‖q n‖ ≤ B at hn
    exact (le_abs_self (q n)).trans (by simpa only [Real.norm_eq_abs] using hn)
  have hcob : IsCoboundedUnder (· ≥ ·) atTop q :=
    isCoboundedUnder_ge_of_eventually_le atTop hq_upper
  have hliminf : qlim ≤ liminf q atTop := by
    apply le_of_forall_lt
    intro r hr
    let s : ℝ := (r + qlim) / 2
    have hrs : r < s := by dsimp only [s]; linarith
    have hslt : s < qlim := by dsimp only [s]; linarith
    have hevR : ∀ᶠ n in atTop,
        s < 2 * inner ℝ (Ln n (u n)) u_lim - inner ℝ (Ln n u_lim) u_lim :=
      (tendsto_order.1 hrhs).1 s hslt
    have hevQ : ∀ᶠ n in atTop, s ≤ q n :=
      hevR.mono fun n hn ↦ (le_of_lt hn).trans (hlower n)
    exact hrs.trans_le (le_liminf_of_le hcob hevQ)
  simpa only [q, qlim, timeQuad, Ln, L] using hliminf

open scoped Interval ENNReal in
theorem integral_inner_le_liminf
    (A : ℕ → ℝ → X →L[ℝ] X) (A_lim : ℝ → X →L[ℝ] X)
    (hA : ∀ n, MemLp (A n) ∞ (timeMeasure T))
    (hA_lim : MemLp A_lim ∞ (timeMeasure T))
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ t ∂timeMeasure T, ‖A n t - A_lim t‖ ≤ δ)
    (hself : ∀ n, ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A n t))
    (hpos : ∀ n, ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A n t x) x)
    (hT : 0 ≤ T) (u : ℕ → timeL2 X T) (u_lim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop
      (nhds (inner ℝ u_lim z))) :
    (∫ t in (0 : ℝ)..T, inner ℝ (A_lim t (u_lim t)) (u_lim t)) ≤
      liminf (fun n ↦ ∫ t in (0 : ℝ)..T, inner ℝ (A n t (u n t)) (u n t)) atTop := by
  let C : ℕ → NNReal := fun n => (lpNorm (A n) ∞ (timeMeasure T)).toNNReal
  let C_lim : NNReal := (lpNorm A_lim ∞ (timeMeasure T)).toNNReal
  have hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ) := fun n =>
    (ae_le_lpNorm_exponent_top (hA n)).mono fun _ ht => ht.trans (Real.le_coe_toNNReal _)
  have hC_lim : ∀ᵐ t ∂timeMeasure T, ‖A_lim t‖ ≤ (C_lim : ℝ) :=
    (ae_le_lpNorm_exponent_top hA_lim).mono fun _ ht => ht.trans (Real.le_coe_toNNReal _)
  have hbound := timeQuad_weak_uniform A A_lim (fun n => (hA n).aestronglyMeasurable)
    hA_lim.aestronglyMeasurable C C_lim hC hC_lim hconv hself hpos u u_lim hu
  have hseq : (fun n => timeQuad (A n) (hA n).aestronglyMeasurable (C n) (hC n) (u n)) =
      fun n => ∫ t in (0 : ℝ)..T, inner ℝ (A n t (u n t)) (u n t) :=
    funext fun n => timeQuad_eq_integral (A n) (hA n).aestronglyMeasurable (C n) (hC n) hT (u n)
  rw [timeQuad_eq_integral A_lim hA_lim.aestronglyMeasurable C_lim hC_lim hT u_lim,
    hseq] at hbound
  exact hbound

open scoped Interval ENNReal in
theorem integral_inner_le_liminf_of_tendstoUniformlyOn
    (A : ℕ → ℝ → X →L[ℝ] X) (A_lim : ℝ → X →L[ℝ] X)
    (hA : ∀ n, ContinuousOn (A n) (Icc (0 : ℝ) T))
    (hA_lim : ContinuousOn A_lim (Icc (0 : ℝ) T))
    (hconv : TendstoUniformlyOn A A_lim atTop (Icc (0 : ℝ) T))
    (hself : ∀ n, ∀ᵐ t ∂timeMeasure T, IsSelfAdjoint (A n t))
    (hpos : ∀ n, ∀ᵐ t ∂timeMeasure T, ∀ x, 0 ≤ inner ℝ (A n t x) x)
    (hT : 0 ≤ T) (u : ℕ → timeL2 X T) (u_lim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop
      (nhds (inner ℝ u_lim z))) :
    (∫ t in (0 : ℝ)..T, inner ℝ (A_lim t (u_lim t)) (u_lim t)) ≤
      liminf (fun n ↦ ∫ t in (0 : ℝ)..T, inner ℝ (A n t (u n t)) (u n t)) atTop := by
  have hALp : ∀ n, MemLp (A n) ∞ (timeMeasure T) := by
    intro n
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hA n).norm
    apply memLp_top_of_bound ((hA n).aestronglyMeasurable measurableSet_Icc) C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC ⟨t, ht, rfl⟩
  have hA_limLp : MemLp A_lim ∞ (timeMeasure T) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hA_lim.norm
    apply memLp_top_of_bound (hA_lim.aestronglyMeasurable measurableSet_Icc) C
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC ⟨t, ht, rfl⟩
  apply integral_inner_le_liminf A A_lim hALp hA_limLp ?_ hself hpos hT u u_lim hu
  intro δ hδ
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with n hn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [dist_eq_norm, norm_sub_rev] using (hn t ht).le

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Quadratic/WeakConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Family/Gram/WeakConvergence.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold Topology ContDiff Interval

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M]

theorem chartKin_liminf {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 ≤ L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : ℕ → timeH1 E L) (uLim : timeH1 E L)
    (huK : ∀ n (r : Icc (0 : Real) L), (u n).toFun r.1 ∈ K)
    (huLimK : ∀ r : Icc (0 : Real) L, uLim.toFun r.1 ∈ K)
    (hu : TendstoUniformly
      (fun n (r : Icc (0 : Real) L) ↦ (u n).toFun r.1)
      (fun r ↦ uLim.toFun r.1) atTop)
    (hdu : ∀ z : timeL2 E L,
      Tendsto (fun n ↦ inner Real (u n).deriv z) atTop
        (nhds (inner Real uLim.deriv z))) :
    (∫ r in (0 : Real)..L,
      (1 / 2 : Real) * inner Real
        (chartGramOp (I := I) G alpha (τ r, uLim.toFun r) (uLim.deriv r))
        (uLim.deriv r)) ≤
      liminf (fun n ↦ ∫ r in (0 : Real)..L,
        (1 / 2 : Real) * inner Real
          (chartGramOp (I := I) G alpha (τ r, (u n).toFun r) ((u n).deriv r))
          ((u n).deriv r)) atTop := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  let A : ℕ → Real → E →L[Real] E := fun n r ↦
    (1 / 2 : Real) • chartGramOp (I := I) G alpha (τ r, (u n).toFun r)
  let ALim : Real → E →L[Real] E := fun r ↦
    (1 / 2 : Real) • chartGramOp (I := I) G alpha (τ r, uLim.toFun r)
  have hpair (n : ℕ) : ContinuousOn
      (fun r ↦ (τ r, (u n).toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk (u n).continuousOn_toFun
  have hpairLim : ContinuousOn
      (fun r ↦ (τ r, uLim.toFun r)) (Icc (0 : Real) L) :=
    hτc.prodMk uLim.continuousOn_toFun
  have hAcont (n : ℕ) : ContinuousOn (A n) (Icc (0 : Real) L) := by
    dsimp only [A]
    exact ((chartGramOp_cont (I := I) hG hJreg alpha hKchart).comp
      (hpair n) fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK n ⟨r, hr⟩⟩).const_smul (1 / 2 : Real)
  have hALimCont : ContinuousOn ALim (Icc (0 : Real) L) := by
    dsimp only [ALim]
    exact ((chartGramOp_cont (I := I) hG hJreg alpha hKchart).comp
      hpairLim fun r hr ↦ ⟨⟨r, hr, rfl⟩, huLimK ⟨r, hr⟩⟩).const_smul (1 / 2 : Real)
  have hA : ∀ n, AEStronglyMeasurable (A n) (timeMeasure L) := fun n ↦ by
    simpa only [timeMeasure] using
      (hAcont n).aestronglyMeasurable measurableSet_Icc
  have hALim : AEStronglyMeasurable ALim (timeMeasure L) := by
    simpa only [timeMeasure] using
      hALimCont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hCraw⟩ := chartGramOp_bound (I := I) hG hJreg hJc alpha hKchart hKc
  have hC : ∀ n, ∀ᵐ r ∂timeMeasure L, ‖A n r‖ ≤ (C : Real) := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    dsimp only [A]
    rw [norm_smul]
    have hb := hCraw (τ r, (u n).toFun r) ⟨⟨r, hr, rfl⟩, huK n ⟨r, hr⟩⟩
    have hhalf : ‖(1 / 2 : Real)‖ = (1 / 2 : Real) := by norm_num
    rw [hhalf]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by
      have hC0 := NNReal.coe_nonneg C
      linarith)
  have hCLim : ∀ᵐ r ∂timeMeasure L, ‖ALim r‖ ≤ (C : Real) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    dsimp only [ALim]
    rw [norm_smul]
    have hb := hCraw (τ r, uLim.toFun r) ⟨⟨r, hr, rfl⟩, huLimK ⟨r, hr⟩⟩
    have hhalf : ‖(1 / 2 : Real)‖ = (1 / 2 : Real) := by norm_num
    rw [hhalf]
    exact (mul_le_mul_of_nonneg_left hb (by norm_num)).trans (by
      have hC0 := NNReal.coe_nonneg C
      linarith)
  have hGramUniform : TendstoUniformly
      (fun n (r : Icc (0 : Real) L) ↦
        chartGramOp (I := I) G alpha (τ r.1, (u n).toFun r.1))
      (fun r ↦ chartGramOp (I := I) G alpha (τ r.1, uLim.toFun r.1)) atTop :=
    chartGramOp_uniform (I := I) hG hJreg hJc alpha hKchart hKc
      (fun r ↦ ⟨r.1, r.2, rfl⟩) (Eventually.of_forall huK) huLimK hu
  have hconv : ∀ δ : Real, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ r ∂timeMeasure L, ‖A n r - ALim r‖ ≤ δ := by
    intro δ hδ
    have hev := (Metric.tendstoUniformly_iff.1 hGramUniform) (2 * δ) (by positivity)
    filter_upwards [hev] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hraw := hn ⟨r, hr⟩
    have hraw' :
        ‖chartGramOp (I := I) G alpha (τ r, (u n).toFun r) -
          chartGramOp (I := I) G alpha (τ r, uLim.toFun r)‖ < 2 * δ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hraw
    have hscaled : (1 / 2 : Real) *
        ‖chartGramOp (I := I) G alpha (τ r, (u n).toFun r) -
          chartGramOp (I := I) G alpha (τ r, uLim.toFun r)‖ < δ := by
      linarith
    dsimp only [A, ALim]
    rw [← smul_sub, norm_smul]
    have hhalf : ‖(1 / 2 : Real)‖ = (1 / 2 : Real) := by norm_num
    rw [hhalf]
    exact hscaled.le
  have hself : ∀ n, ∀ᵐ r ∂timeMeasure L, IsSelfAdjoint (A n r) := fun n ↦
    Eventually.of_forall fun r ↦ by
      exact (IsSelfAdjoint.all (1 / 2 : Real)).smul
        (chartGramOp_self (I := I) G alpha (τ r, (u n).toFun r))
  have hpos : ∀ n, ∀ᵐ r ∂timeMeasure L, ∀ x,
      0 ≤ inner Real (A n r x) x := fun n ↦ Eventually.of_forall fun r x ↦ by
    dsimp only [A]
    rw [smul_apply, real_inner_smul_left]
    exact mul_nonneg (by norm_num)
      (chartGramOp_nonneg (I := I) G alpha (τ r, (u n).toFun r) x)
  have hq := timeQuad_weak_uniform A ALim hA hALim (fun _ ↦ C) C hC hCLim hconv
    hself hpos (fun n ↦ (u n).deriv) uLim.deriv hdu
  have hlimEq := timeQuad_eq_integral ALim hALim C hCLim hL uLim.deriv
  have hseqEq :
      (fun n ↦ timeQuad (A n) (hA n) C (hC n) (u n).deriv) =
        (fun n ↦ ∫ r in (0 : Real)..L,
          inner Real (A n r ((u n).deriv r)) ((u n).deriv r)) := by
    funext n
    exact timeQuad_eq_integral (A n) (hA n) C (hC n) hL (u n).deriv
  rw [hlimEq, hseqEq] at hq
  dsimp only [A, ALim] at hq
  simpa only [smul_apply, real_inner_smul_left] using hq

theorem chartH1_norm_bound {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 ≤ L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : ℕ → timeH1 E L) {B : Real}
    (huK : ∀ n (r : Icc (0 : Real) L), (u n).toFun r.1 ∈ K)
    (hkin : ∀ n, (∫ r in (0 : Real)..L,
      (1 / 2 : Real) * inner Real
        (chartGramOp (I := I) G alpha (τ r, (u n).toFun r) ((u n).deriv r))
        ((u n).deriv r)) ≤ B) :
    ∃ C : Real, ∀ n, ‖u n‖ ≤ C := by
  let J : Set Real := τ '' Icc (0 : Real) L
  have hJc : IsCompact J := isCompact_Icc.image_of_continuousOn hτc
  have hJreg : J ⊆ D.regular := by
    rintro t ⟨r, hr, rfl⟩
    exact hτregularity hr
  obtain ⟨c, hc, hcLower⟩ :=
    chartGramOp_lower (I := I) hG hJreg hJc alpha hKchart hKc
  obtain ⟨A, hA⟩ := hKc.bddAbove_image continuous_norm.continuousOn
  have hinit (n : ℕ) : ‖(u n).initial‖ ≤ A := by
    apply hA
    refine ⟨(u n).initial, ?_, rfl⟩
    rw [← timeH1.toFun_zero]
    exact huK n ⟨0, ⟨le_refl 0, hL⟩⟩
  have hderiv (n : ℕ) : ‖(u n).deriv‖ ^ 2 ≤ B / (c / 2) := by
    let Aop : Real → E →L[Real] E := fun r ↦
      chartGramOp (I := I) G alpha (τ r, (u n).toFun r)
    have hpair : ContinuousOn
        (fun r ↦ (τ r, (u n).toFun r)) (Icc (0 : Real) L) :=
      hτc.prodMk (u n).continuousOn_toFun
    have hAcont : ContinuousOn Aop (Icc (0 : Real) L) := by
      exact (chartGramOp_cont (I := I) hG hJreg alpha hKchart).comp
        hpair fun r hr ↦ ⟨⟨r, hr, rfl⟩, huK n ⟨r, hr⟩⟩
    have hAmeas : AEStronglyMeasurable Aop (timeMeasure L) := by
      simpa only [timeMeasure] using
        hAcont.aestronglyMeasurable measurableSet_Icc
    obtain ⟨C, hCraw⟩ :=
      chartGramOp_bound (I := I) hG hJreg hJc alpha hKchart hKc
    have hC : ∀ᵐ r ∂timeMeasure L, ‖Aop r‖ ≤ (C : Real) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hCraw (τ r, (u n).toFun r)
        ⟨⟨r, hr, rfl⟩, huK n ⟨r, hr⟩⟩
    have hnormInt : IntervalIntegrable
        (fun r ↦ ‖(u n).deriv r‖ ^ 2) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL]
      change Integrable (fun r ↦ ‖(u n).deriv r‖ ^ 2) (timeMeasure L)
      simpa only [real_inner_self_eq_norm_sq] using
        (MeasureTheory.L2.integrable_inner (𝕜 := Real) (u n).deriv (u n).deriv)
    have hkinInt : IntervalIntegrable
        (fun r ↦ (1 / 2 : Real) *
          inner Real (Aop r ((u n).deriv r)) ((u n).deriv r)) volume 0 L := by
      exact (timeQuad_int Aop hAmeas C hC hL (u n).deriv).const_mul (1 / 2 : Real)
    have hmono :
        (∫ r in (0 : Real)..L, (c / 2) * ‖(u n).deriv r‖ ^ 2) ≤
          ∫ r in (0 : Real)..L, (1 / 2 : Real) *
            inner Real (Aop r ((u n).deriv r)) ((u n).deriv r) := by
      refine intervalIntegral.integral_mono_on hL
        (hnormInt.const_mul (c / 2)) hkinInt ?_
      intro r hr
      dsimp only [Aop]
      calc
        (c / 2) * ‖(u n).deriv r‖ ^ 2 =
            (1 / 2 : Real) * (c * ‖(u n).deriv r‖ ^ 2) := by ring
        _ ≤ (1 / 2 : Real) * inner Real
            (chartGramOp (I := I) G alpha (τ r, (u n).toFun r) ((u n).deriv r))
            ((u n).deriv r) :=
          mul_le_mul_of_nonneg_left
            (hcLower (τ r, (u n).toFun r)
              ⟨⟨r, hr, rfl⟩, huK n ⟨r, hr⟩⟩ ((u n).deriv r)) (by norm_num)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hnormEq :
        (∫ r in (0 : Real)..L, ‖(u n).deriv r‖ ^ 2) = ‖(u n).deriv‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hL,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← norm_sq_eq_integral]
    rw [hnormEq] at hmono
    exact (le_div_iff₀' (by positivity : 0 < c / 2)).2 (hmono.trans (hkin n))
  let C : Real := Real.sqrt (A ^ 2 + B / (c / 2))
  refine ⟨C, fun n ↦ ?_⟩
  have hinitSq : ‖(u n).initial‖ ^ 2 ≤ A ^ 2 := by
    nlinarith [hinit n, norm_nonneg (u n).initial]
  have hsq : ‖u n‖ ^ 2 ≤ A ^ 2 + B / (c / 2) := by
    rw [timeH1.norm_sq_eq]
    exact add_le_add hinitSq (hderiv n)
  have hrad : 0 ≤ A ^ 2 + B / (c / 2) :=
    (sq_nonneg ‖u n‖).trans hsq
  dsimp only [C]
  nlinarith [Real.sq_sqrt hrad, Real.sqrt_nonneg (A ^ 2 + B / (c / 2)),
    norm_nonneg (u n)]

theorem chartH1_subseq {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    (alpha : M) {L : Real} (hL : 0 ≤ L) (τ : Real → Real)
    (hτc : ContinuousOn τ (Icc (0 : Real) L))
    (hτregularity : MapsTo τ (Icc (0 : Real) L) D.regular)
    {K : Set E} (hKc : IsCompact K)
    (hKchart : K ⊆ interior (extChartAt I alpha).target)
    (u : ℕ → timeH1 E L) {B : Real}
    (huK : ∀ n (r : Icc (0 : Real) L), (u n).toFun r.1 ∈ K)
    (hkin : ∀ n, (∫ r in (0 : Real)..L,
      (1 / 2 : Real) * inner Real
        (chartGramOp (I := I) G alpha (τ r, (u n).toFun r) ((u n).deriv r))
        ((u n).deriv r)) ≤ B) :
    ∃ (phi : ℕ → ℕ) (uLim : timeH1 E L),
      StrictMono phi ∧
        (∀ z : timeL2 E L,
          Tendsto (fun n ↦ inner Real (u (phi n)).deriv z) atTop
            (nhds (inner Real uLim.deriv z))) ∧
        TendstoUniformly
          (fun n (r : Icc (0 : Real) L) ↦ (u (phi n)).toFun r.1)
          (fun r ↦ uLim.toFun r.1) atTop := by
  obtain ⟨C, hC⟩ := chartH1_norm_bound (I := I) hG alpha hL τ hτc hτregularity
    hKc hKchart u huK hkin
  obtain ⟨phi, uLim, hphi, hweak, huniform⟩ := timeH1.compact_subseq u hC
  refine ⟨phi, uLim, hphi, ?_, huniform⟩
  intro z
  have hz := hweak (timeH1.mk 0 z)
  simpa only [timeH1.inner_def, timeH1.initial_mk, timeH1.deriv_mk,
    inner_zero_right, zero_add] using hz

theorem chartH1_fin {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {m : ℕ} (p : Fin m → M) (L : Fin m → Real)
    (hL : ∀ i, 0 ≤ L i) (τ : (i : Fin m) → Real → Real)
    (hτc : ∀ i, ContinuousOn (τ i) (Icc (0 : Real) (L i)))
    (hτregularity : ∀ i, MapsTo (τ i) (Icc (0 : Real) (L i)) D.regular)
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKchart : ∀ i, K i ⊆ interior (extChartAt I (p i)).target)
    (u : (i : Fin m) → ℕ → timeH1 E (L i)) (B : Fin m → Real)
    (huK : ∀ i n (r : Icc (0 : Real) (L i)), (u i n).toFun r.1 ∈ K i)
    (hkin : ∀ i n, (∫ r in (0 : Real)..L i,
      (1 / 2 : Real) * inner Real
        (chartGramOp (I := I) G (p i) (τ i r, (u i n).toFun r) ((u i n).deriv r))
        ((u i n).deriv r)) ≤ B i) :
    ∃ (phi : ℕ → ℕ) (uLim : (i : Fin m) → timeH1 E (L i)),
      StrictMono phi ∧
        (∀ i (z : timeL2 E (L i)),
          Tendsto (fun n ↦ inner Real (u i (phi n)).deriv z) atTop
            (nhds (inner Real (uLim i).deriv z))) ∧
        (∀ i, TendstoUniformly
          (fun n (r : Icc (0 : Real) (L i)) ↦ (u i (phi n)).toFun r.1)
          (fun r ↦ (uLim i).toFun r.1) atTop) := by
  have hbound : ∀ i, ∃ C : Real, ∀ n, ‖u i n‖ ≤ C := fun i =>
    chartH1_norm_bound (I := I) hG (p i) (hL i) (τ i) (hτc i) (hτregularity i)
      (hKc i) (hKchart i) (u i) (huK i) (hkin i)
  choose C hC using hbound
  exact timeH1.compact_subseq_fin L u C hC

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Family/Gram/WeakConvergence.lean ======
