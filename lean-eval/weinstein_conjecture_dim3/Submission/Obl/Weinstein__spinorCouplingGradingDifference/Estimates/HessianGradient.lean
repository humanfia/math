-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianGradient.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.SpectralBands
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianCommutator

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock
open SpectralBands
open Set
open scoped Manifold ContDiff

noncomputable section

abbrev formPart := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
abbrev spinPart := (ContinuousLinearMap.fst ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))
abbrev gaugePart := (ContinuousLinearMap.snd ℝ Spinor ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ))

/-- The infinitesimal circle action affects only the spinor part of a variation. -/
def phase : Variation →L[ℝ] Variation :=
  (0 : Variation →L[ℝ] (Fin 3 → ℝ)).prod
    ((((Complex.I • ContinuousLinearMap.id ℂ Spinor).restrictScalars ℝ).comp spinPart).prod 0)

theorem phase_apply (v : Variation) : phase v = (0,Complex.I • v.2.1,0) := rfl

theorem phase_skew (v w : Variation) : fiberPair (phase v) w + fiberPair v (phase w) = 0 := by
  simp only [fiberPair_apply,phase_apply,variationPair,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,
    add_zero,zero_add,← spinPair_value]
  simpa [imagCoeff_apply] using spinPair_imag_skew 1 v.2.1 w.2.1

theorem phase_commutes (i : Fin 3) (v : Variation) :
    phase (hessianSymbolRow i v) = hessianSymbolRow i (phase v) := by
  fin_cases i <;> ext <;> norm_num [hessianSymbolRow_apply,hessianSymbol,phase_apply,Pi.single_apply,
    Fin.sum_univ_three,cliff_formula,smul_eq_mul]

theorem row_skew (i : Fin 3) (v w : Variation) :
    fiberPair (hessianSymbolRow i v) w = -fiberPair v (hessianSymbolRow i w) := by
  fin_cases i <;> norm_num [fiberPair_apply,variationPair,hessianSymbolRow_apply,hessianSymbol,Pi.single_apply,
    Fin.sum_univ_three,cliff_formula,realPair_formula,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    smul_eq_mul] <;> ring

theorem row_square (i : Fin 3) (v : Variation) : hessianSymbolRow i (hessianSymbolRow i v) = -v := by
  rw [hessianSymbolRow_apply,hessianSymbolRow_apply,hessianSymbol_sq]
  simp [Pi.single_apply]

private theorem symbol_add (ξ η : Fin 3 → ℝ) (v : Variation) :
    hessianSymbol (ξ+η) v = hessianSymbol ξ v + hessianSymbol η v := by
  apply Prod.ext
  · funext j
    simp [hessianSymbol,add_mul]
    ring
  · apply Prod.ext
    · simp [hessianSymbol,add_smul,Finset.sum_add_distrib]
    · simp [hessianSymbol,add_mul,Finset.sum_add_distrib]

theorem row_anticommute {i j : Fin 3} (hij : i ≠ j) (v : Variation) :
    hessianSymbolRow i (hessianSymbolRow j v) = -hessianSymbolRow j (hessianSymbolRow i v) := by
  let a : Fin 3 → ℝ := Pi.single i 1
  let b : Fin 3 → ℝ := Pi.single j 1
  have hab : ∑ k, ((a+b) k)^2 = 2 := by
    dsimp [a,b]
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [Pi.single_apply,Fin.sum_univ_three]
  have h := hessianSymbol_sq (a+b) v
  simp only [symbol_add] at h
  change hessianSymbolRow i (hessianSymbolRow i v+hessianSymbolRow j v) +
    hessianSymbolRow j (hessianSymbolRow i v+hessianSymbolRow j v) = _ at h
  rw [map_add,map_add,row_square,row_square,hab,neg_smul,two_smul] at h
  calc
    _ = ((-v + hessianSymbolRow i (hessianSymbolRow j v)) +
      (hessianSymbolRow j (hessianSymbolRow i v) + -v)) +
      (v+v) - hessianSymbolRow j (hessianSymbolRow i v) := by abel
    _ = _ := by rw [h]; abel

theorem row_isometry (i : Fin 3) (v w : Variation) :
    fiberPair (hessianSymbolRow i v) (hessianSymbolRow i w) = fiberPair v w := by
  rw [row_skew,row_square,map_neg,neg_neg]

theorem row_pair_skew {i j : Fin 3} (hij : i ≠ j) (v w : Variation) :
    fiberPair (hessianSymbolRow i (hessianSymbolRow j v)) w =
      -fiberPair v (hessianSymbolRow i (hessianSymbolRow j w)) := by
  rw [row_skew,row_skew,neg_neg,row_anticommute hij.symm,map_neg]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (f : Frame I M)

/-- The abelian connection on the spinor summand and the ordinary frame derivatives
on the connection and gauge summands. -/
def nabla (P : OneForm I (M := M)) (i : Fin 3) (v : M → Variation) (x : M) : Variation :=
  (f.deriv i (fun y => (v y).1) x, spinCov f (f.components P) i (fun y => (v y).2.1) x,
    f.deriv i (fun y => (v y).2.2) x)

theorem nabla_smooth (P : OneForm I (M := M)) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (i : Fin 3) : ContMDiff I 𝓘(ℝ,Variation) ∞ (nabla f P i v) :=
  (frame_deriv_smooth f (formPart.contDiff.contMDiff.comp hv) i).prodMk_space
    ((spinCov_smooth f (b := f.components P) (fun k => Submission.Lib.ReebFlow.contMDiff_oneForm_apply P (f.vec k))
      (spinPart.contDiff.contMDiff.comp hv) i).prodMk_space
      (frame_deriv_smooth f (gaugePart.contDiff.contMDiff.comp hv) i))

private theorem phase_smul (b : ℝ) (w : Spinor) : b • (Complex.I • w) = imagCoeff b • w := by
  rw [imagCoeff_apply,mul_smul,smul_comm]
  rfl

theorem nabla_expansion (P : OneForm I (M := M)) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (i : Fin 3) (x : M) : nabla f P i v x = f.deriv i v x + f.components P x i • phase (v x) := by
  have hf := frame_deriv_linear f formPart hv i x
  have hs := frame_deriv_linear f spinPart hv i x
  have hg := frame_deriv_linear f gaugePart hv i x
  apply Prod.ext
  · simpa [nabla,phase_apply] using hf
  · apply Prod.ext
    · change f.deriv i (fun y => spinPart (v y)) x + _ = spinPart (f.deriv i v x) + _
      rw [hs]
      exact congrArg (spinPart (f.deriv i v x) + ·) (phase_smul (f.components P x i) ((v x).2.1)).symm
    · simpa [nabla,phase_apply] using hg

theorem nabla_row (P : OneForm I (M := M)) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (i j : Fin 3) (x : M) :
    nabla f P i (fun y => hessianSymbolRow j (v y)) x = hessianSymbolRow j (nabla f P i v x) := by
  have hv' : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun y => hessianSymbolRow j (v y)) := (hessianSymbolRow j).contDiff.contMDiff.comp hv
  rw [nabla_expansion f P hv',nabla_expansion f P hv,
    frame_deriv_linear f _ hv,phase_commutes,map_add,map_smul]

theorem nabla_pair (P : OneForm I (M := M)) {v w : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) (i : Fin 3) (x : M) :
    f.deriv i (fun y => fiberPair (v y) (w y)) x =
      fiberPair (nabla f P i v x) (w x) + fiberPair (v x) (nabla f P i w x) := by
  rw [frame_deriv_bilinear f fiberPair hv hw,nabla_expansion f P hv,nabla_expansion f P hw]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  linear_combination -(f.components P x i) * phase_skew (v x) (w x)

theorem nabla_commutator [FiniteDimensional ℝ E] [I.Boundaryless]
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (i j : Fin 3) (x : M) :
    nabla f P i (nabla f P j v) x - nabla f P j (nabla f P i v) x =
      (∑ k, f.bracket i j k x • nabla f P k v x) + F x (f.vec i x) (f.vec j x) • phase (v x) := by
  apply Prod.ext
  · simp only [Prod.fst_sub,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,nabla,phase_apply,smul_zero,add_zero]
    exact frame_deriv_commutator f (formPart.contDiff.contMDiff.comp hv) i j x
  · apply Prod.ext
    · simp only [Prod.snd_sub,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,Prod.fst_sub,Prod.fst_add,
        Prod.fst_sum,Prod.smul_fst,nabla,phase_apply,phase_smul]
      exact spinCov_commutator f hF (spinPart.contDiff.contMDiff.comp hv) i j x
    · simp only [Prod.snd_sub,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,nabla,phase_apply,smul_zero,add_zero]
      exact frame_deriv_commutator f (gaugePart.contDiff.contMDiff.comp hv) i j x

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient
