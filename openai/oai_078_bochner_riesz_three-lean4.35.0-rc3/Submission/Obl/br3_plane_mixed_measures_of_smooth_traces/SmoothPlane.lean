import Mathlib
import Submission.Lib.BR3RateClosure

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

/-- The characteristic plane as a continuous linear map. -/
noncomputable def planeMap {n : ℕ} (c : Fin n → ℝ) :
    (ℝ × ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.snoc
    (fun j => ContinuousLinearMap.fst ℝ ℝ ℝ + c j • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] lemma planeMap_castSucc {n : ℕ} (c : Fin n → ℝ) (q : ℝ × ℝ) (j : Fin n) :
    planeMap c q j.castSucc = q.1 + c j * q.2 := by simp [planeMap]

@[simp] lemma planeMap_last {n : ℕ} (c : Fin n → ℝ) (q : ℝ × ℝ) :
    planeMap c q (Fin.last n) = q.2 := by simp [planeMap]

lemma planeMap_eq {n : ℕ} (c : Fin n → ℝ) (q : ℝ × ℝ) :
    planeMap c q = Fin.snoc (fun j => q.1 + c j * q.2) q.2 := by
  ext α
  refine Fin.lastCases ?_ (fun j => ?_) α <;> simp

/-- Coordinate first and second ambient derivatives. -/
noncomputable def coordinateDerivative {m : ℕ} (f : (Fin m → ℝ) → ℝ) (α : Fin m) :
    (Fin m → ℝ) → ℝ := fun z => fderiv ℝ f z (Pi.single α 1)

noncomputable def mixedDerivative {m : ℕ} (f : (Fin m → ℝ) → ℝ) (α β : Fin m) :
    (Fin m → ℝ) → ℝ := coordinateDerivative (coordinateDerivative f α) β

lemma coordinateDerivative_contDiff {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α : Fin m) : ContDiff ℝ 1 (coordinateDerivative f α) := by
  exact (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

lemma mixedDerivative_continuous {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α β : Fin m) : Continuous (mixedDerivative f α β) := by
  exact ((coordinateDerivative_contDiff hf α).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

lemma mixedDerivative_eq {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α β : Fin m) (z : Fin m → ℝ) :
    mixedDerivative f α β z = fderiv ℝ (fderiv ℝ f) z (Pi.single β 1) (Pi.single α 1) := by
  unfold mixedDerivative coordinateDerivative
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by norm_num) z
  rw [fderiv_clm_apply hd (differentiableAt_const (Pi.single α 1))]
  simp

lemma mixedDerivative_symm {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (α β : Fin m) (z : Fin m → ℝ) :
    mixedDerivative f α β z = mixedDerivative f β α z := by
  rw [mixedDerivative_eq hf, mixedDerivative_eq hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Chain rule on the plane, expanded in ambient coordinate vectors. -/
lemma fderiv_plane {n : ℕ} (c : Fin n → ℝ) {h : (Fin (n + 1) → ℝ) → ℝ}
    (hh : Differentiable ℝ h) (q v : ℝ × ℝ) :
    fderiv ℝ (fun r => h (planeMap c r)) q v =
      (∑ j : Fin n, (v.1 + c j * v.2) * coordinateDerivative h j.castSucc (planeMap c q)) +
      v.2 * coordinateDerivative h (Fin.last n) (planeMap c q) := by
  change (fderiv ℝ (h ∘ planeMap c) q) v = _
  rw [fderiv_comp q (hh _) (planeMap c).differentiableAt]
  rw [(planeMap c).fderiv]
  change (fderiv ℝ h (planeMap c q)).toLinearMap (planeMap c v) = _
  rw [LinearMap.pi_apply_eq_sum_univ]
  have hs (α : Fin (n + 1)) : (fun β => if α = β then (1 : ℝ) else 0) = Pi.single α 1 := by
    ext β
    simp [Pi.single_apply, eq_comm]
  simp only [hs]
  rw [Fin.sum_univ_castSucc]
  simp only [planeMap_castSucc, planeMap_last, smul_eq_mul, coordinateDerivative]
  rfl


lemma fderiv_plane_horizontal {n : ℕ} (c : Fin n → ℝ) {h : (Fin (n + 1) → ℝ) → ℝ}
    (hh : Differentiable ℝ h) (q : ℝ × ℝ) :
    fderiv ℝ (fun r => h (planeMap c r)) q (1, 0) =
      ∑ j : Fin n, coordinateDerivative h j.castSucc (planeMap c q) := by
  simp [fderiv_plane c hh]

lemma fderiv_plane_vertical {n : ℕ} (c : Fin n → ℝ) {h : (Fin (n + 1) → ℝ) → ℝ}
    (hh : Differentiable ℝ h) (q : ℝ × ℝ) :
    fderiv ℝ (fun r => h (planeMap c r)) q (0, 1) =
      (∑ j : Fin n, c j * coordinateDerivative h j.castSucc (planeMap c q)) +
      coordinateDerivative h (Fin.last n) (planeMap c q) := by
  simp [fderiv_plane c hh]

lemma fderiv_plane_characteristic {n : ℕ} (c : Fin n → ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin n) (q : ℝ × ℝ) :
    fderiv ℝ (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1) =
      mixedDerivative f j.castSucc (Fin.last n) (planeMap c q) +
      ∑ k : Fin n, (c k - c j) * mixedDerivative f j.castSucc k.castSucc (planeMap c q) := by
  rw [fderiv_plane c ((coordinateDerivative_contDiff hf _).differentiable (by norm_num))]
  change (∑ k : Fin n, (-c j + c k * 1) * mixedDerivative f j.castSucc k.castSucc (planeMap c q)) +
    1 * mixedDerivative f j.castSucc (Fin.last n) (planeMap c q) = _
  simp only [mul_one, one_mul, sub_eq_add_neg, add_comm (-c j)]
  exact add_comm _ _

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
