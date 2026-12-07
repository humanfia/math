-- Adapted from: here:o008
import Submission.Lib.FramedWeitzenbock.SpinCov
import Submission.Lib.SpinorMaximum

namespace Submission.Lib.FramedWeitzenbock

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.SpinorMaximum
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section

/-- Real inner product for the physical spin length on the two complex
coordinates (the ambient product norm is the maximum norm). -/
def spinPair : Spinor →L[ℝ] Spinor →L[ℝ] ℝ :=
  let P := ContinuousLinearMap.fst ℝ ℂ ℂ
  let Q := ContinuousLinearMap.snd ℝ ℂ ℂ
  (innerSL ℝ (E := ℂ)).bilinearComp P P + (innerSL ℝ (E := ℂ)).bilinearComp Q Q

theorem spinPair_value (s t : Spinor) : spinPair s t = realPair s t := by
  change ⟪s.1,t.1⟫ + ⟪s.2,t.2⟫ = _
  simp [real_inner_eq_re_inner (𝕜 := ℂ),RCLike.inner_apply,realPair,Complex.add_re,mul_comm]

theorem spinPair_self (s : Spinor) : spinPair s s = ‖s.1‖^2 + ‖s.2‖^2 := by
  change ⟪s.1,s.1⟫ + ⟪s.2,s.2⟫ = _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem spinPair_nonneg (s : Spinor) : 0 ≤ spinPair s s := by rw [spinPair_self]; positivity

theorem spinPair_comm (s t : Spinor) : spinPair s t = spinPair t s := by
  change ⟪s.1,t.1⟫ + ⟪s.2,t.2⟫ = ⟪t.1,s.1⟫+⟪t.2,s.2⟫
  rw [real_inner_comm (x := s.1),real_inner_comm (x := s.2)]

theorem spin_norm_le (s : Spinor) : ‖s‖ ≤ Real.sqrt (spinPair s s) := by
  rw [spinPair_self,Prod.norm_def]
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> linarith only [sq_nonneg ‖s.1‖,sq_nonneg ‖s.2‖]

theorem spinPair_bound (s t : Spinor) : |spinPair s t| ≤ 2*‖s‖*‖t‖ := by
  change |⟪s.1,t.1⟫ + ⟪s.2,t.2⟫| ≤ _
  calc
    _ ≤ |⟪s.1,t.1⟫| + |⟪s.2,t.2⟫| := abs_add_le .. 
    _ ≤ ‖s.1‖*‖t.1‖ + ‖s.2‖*‖t.2‖ := add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..)
    _ ≤ ‖s‖*‖t‖ + ‖s‖*‖t‖ := add_le_add
      (mul_le_mul (norm_fst_le _) (norm_fst_le _) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le _) (norm_snd_le _) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem spinPair_imag_skew (c : ℝ) (s t : Spinor) :
    spinPair (imagCoeff c • s) t + spinPair s (imagCoeff c • t) = 0 := by
  simp [spinPair_value,imagCoeff_apply,realPair,Complex.add_re,Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

def spinCliffImag (n : Fin 3 → ℝ) : SpinEnd := ∑ j, imagCoeff (n j) • cliffL j

def negativeSpin (n : Fin 3 → ℝ) : SpinEnd :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℂ Spinor + spinCliffImag n)

theorem negativeSpin_apply (n : Fin 3 → ℝ) (s : Spinor) :
    negativeSpin n s = positiveSpinorMap (-n) s := by
  apply Prod.ext <;>
    simp [negativeSpin,spinCliffImag,positiveSpinorMap_apply,twicePositiveSpinor,Fin.sum_univ_three,
      cliff,imagCoeff_apply,Complex.real_smul,smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem negativeSpin_idem {n : Fin 3 → ℝ} (hn : ∑ j, n j^2 = 1) (s : Spinor) :
    negativeSpin n (negativeSpin n s) = negativeSpin n s := by
  simp only [negativeSpin_apply]
  exact positiveSpinorMap_idempotent (by simpa only [Pi.neg_apply,neg_sq] using hn) s

theorem negativeSpin_square {n : Fin 3 → ℝ} (hn : ∑ j, n j^2 = 1) (s : Spinor) :
    spinPair (negativeSpin n s) (negativeSpin n s) =
      (realPair s s - ∑ j, n j * moment j s)/2 := by
  rw [spinPair_value,negativeSpin_apply,positiveSpinorMap_apply,realPair_smul_self,projected_norm]
  simp only [Pi.neg_apply,neg_sq,neg_mul,Finset.sum_neg_distrib,hn]
  ring

theorem negativeSpin_pair {n : Fin 3 → ℝ} (s t : Spinor) :
    spinPair s (negativeSpin n t) = spinPair (negativeSpin n s) t := by
  rw [spinPair_value,spinPair_value,negativeSpin_apply,negativeSpin_apply]
  simp [positiveSpinorMap_apply,twicePositiveSpinor,realPair,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.real_smul]
  ring

theorem spinCliffImag_moment (s : Spinor) :
    spinCliffImag (fun j ↦ moment j s) s = -(spinPair s s • s) := by
  rw [spinPair_value]
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [spinCliffImag,Fin.sum_univ_three,imagCoeff_apply,moment,cliff,realPair,smul_eq_mul,
      Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring

private def spinCliffLinear : (Fin 3 → ℝ) →L[ℝ] SpinEnd :=
  ∑ j, (((ContinuousLinearMap.toSpanSingleton ℂ (cliffL j)).restrictScalars ℝ).comp imagCoeff).comp
    (ContinuousLinearMap.proj j)

private theorem spinCliffLinear_apply (n : Fin 3 → ℝ) : spinCliffLinear n = spinCliffImag n := by
  simp only [spinCliffLinear,spinCliffImag,sum_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem spin_reaction_split (n t : Fin 3 → ℝ) (r : ℝ) (s : Spinor) :
    spinCliffImag (fun j ↦ r*(moment j s-n j)+t j) s =
      spinCliffImag t s - r • ((spinPair s s-1) • s + (2:ℝ) • negativeSpin n s) := by
  let m (j : Fin 3) := moment j s
  have hm : spinCliffImag (fun j ↦ r*(moment j s-n j)+t j) =
      r • (spinCliffImag m - spinCliffImag n) + spinCliffImag t := by
    change spinCliffImag (r • (m-n)+t) = _
    simp only [← spinCliffLinear_apply,map_add,map_smul,map_sub]
  have hp : (2:ℝ) • negativeSpin n s = s + spinCliffImag n s := by
    simp only [negativeSpin,smul_apply,smul_smul,add_apply,ContinuousLinearMap.id_apply]
    norm_num
  rw [hm,hp]
  simp only [add_apply,smul_apply,sub_apply]
  change r • (spinCliffImag (fun j ↦ moment j s) s - _) + _ = _
  rw [spinCliffImag_moment,sub_smul,one_smul]
  simp only [smul_add,smul_sub,smul_neg]
  abel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem smooth_spinCliffImag {n : M → Fin 3 → ℝ}
    (hn : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ n x j)) :
    ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (fun x ↦ spinCliffImag (n x)) := by
  exact ContMDiff.sum fun j _ ↦
    ((ContinuousLinearMap.toSpanSingleton ℂ (cliffL j)).restrictScalars ℝ).contDiff.contMDiff.comp
      (imagCoeff.contDiff.contMDiff.comp (hn j))

omit [IsManifold I ∞ M] in
theorem smooth_negativeSpin {n : M → Fin 3 → ℝ}
    (hn : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ n x j)) :
    ContMDiff I 𝓘(ℝ,SpinEnd) ∞ (fun x ↦ negativeSpin (n x)) :=
  (((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ SpinEnd).contDiff.contMDiff).comp
    (contMDiff_const.add (smooth_spinCliffImag hn))

omit [IsManifold I ∞ M] in
theorem spinPair_smooth {s t : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s)
    (ht : ContMDiff I 𝓘(ℝ,Spinor) ∞ t) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ spinPair (s y) (t y)) :=
  (spinPair.contDiff.contMDiff.comp hs).clm_apply ht

theorem spinPair_deriv (f : Frame I M) (b : M → Fin 3 → ℝ)
    {s t : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (ht : ContMDiff I 𝓘(ℝ,Spinor) ∞ t)
    (j : Fin 3) (x : M) : f.deriv j (fun y ↦ spinPair (s y) (t y)) x =
      spinPair (spinCov f b j s x) (t x) + spinPair (s x) (spinCov f b j t x) := by
  rw [frame_deriv_bilinear f spinPair hs ht]
  simp only [spinCov,map_add,add_apply]
  linarith only [spinPair_imag_skew (b x j) (s x) (t x)]

end
end Submission.Lib.FramedWeitzenbock
