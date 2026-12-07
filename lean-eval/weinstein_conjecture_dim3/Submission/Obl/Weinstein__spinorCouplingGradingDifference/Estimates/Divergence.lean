-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/Divergence.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGreen
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.ExteriorForm

/-! # Divergence theorem in an adapted framing -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.ReebFlow
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)

/-- The exterior derivative of a one-form in the orthonormal frame is its curl. -/
theorem frame_magnetic_of_exterior (f : Frame I M) {P : OneForm I (M := M)}
    {F : TwoForm I (M := M)} (hP : IsExteriorDerivative I P F) (x : M) (j : Fin 3) :
    f.magnetic F x j = f.curl (f.components P) x j := by
  have hb := f.expand x (VectorField.mlieBracket I (⇑(f.vec (j + 1))) (⇑(f.vec (j + 2))) x)
  have h := congrArg (P x) hb
  simp only [map_sum, map_smul, smul_eq_mul] at h
  delta Frame.magnetic Frame.curl Frame.bracket Frame.deriv Frame.components
  rw [hP, h]

private theorem bracket_swap (x : M) (i j k : Fin 3) : f.bracket i j k x = -f.bracket j i k x := by
  unfold Frame.bracket
  rw [VectorField.mlieBracket_swap (V := ⇑(f.vec i)) (W := ⇑(f.vec j)), Pi.neg_apply, map_neg]

private theorem bracket_self (x : M) (i k : Fin 3) : f.bracket i i k x = 0 := by
  linarith [bracket_swap f x i i k]

private theorem christoffel_diag (x : M) (i k : Fin 3) : f.christoffel i i k x = f.bracket k i i x := by
  delta Frame.christoffel
  rw [bracket_self]
  linarith [bracket_swap f x i k i]

private def summand (i : Fin 3) (b : M → ℝ) (x : M) : ℝ :=
  f.deriv i b x - ∑ j, f.bracket i j j x * b x

private theorem divergence_sum (b : M → Fin 3 → ℝ) (x : M) :
    f.divergence b x = ∑ i, summand f i (fun y => b y i) x := by
  simp only [divergence_formula, summand, christoffel_diag, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i k : Fin 3 => f.bracket k i i x * b x k)]

variable [FiniteDimensional ℝ E]

private def frameIntegrand (P : OneForm I (M := M)) (F : TwoForm I (M := M)) (x : M) :=
  ∑ j, f.components P x j * f.magnetic F x j

private theorem summand_stokes_density (i : Fin 3) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) (x : M) :
    let P := f.covec (i + 1)
    let Q := scaleCovector hb (f.covec (i + 2))
    frameIntegrand f Q (frameExterior f P) x - frameIntegrand f P (frameExterior f Q) x =
      summand f i b x := by
  let P (j : Fin 3) := f.covec j
  let Q (j : Fin 3) := scaleCovector hb (f.covec j)
  have hP (j k : Fin 3) (y : M) : f.components (P j) y k = if j = k then 1 else 0 := f.dual ..
  have hQ (j k : Fin 3) (y : M) : f.components (Q j) y k = b y * (if j = k then 1 else 0) := by
    change b y * (f.covec j y (f.vec k y)) = _
    rw [f.dual]
  have hconst (j : Fin 3) (k : ℝ) : f.deriv j (fun _ : M => k) x = 0 := by
    simp [Frame.deriv]
    rfl
  change frameIntegrand f (Q (i + 2)) (frameExterior f (P (i + 1))) x -
    frameIntegrand f (P (i + 1)) (frameExterior f (Q (i + 2))) x = _
  simp only [frameIntegrand, frame_magnetic_of_exterior _ (frameExterior_derivative _ _),
    curl_formula, hP, hQ, summand]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, bracket_self, hconst] <;>
    first | linear_combination b x * (bracket_swap f x 2 0 2) | linear_combination b x * (bracket_swap f x 0 1 0) |
      linear_combination b x * (bracket_swap f x 1 2 1)

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- Stokes' identity in the one-form and two-form pairing. -/
def StokesPairing : Prop := ∀ {P Q : OneForm I (M := M)} {F G : TwoForm I (M := M)},
  IsExteriorDerivative I P F → IsExteriorDerivative I Q G → pairing g P G = pairing g Q F

private theorem integrate_summand (hStokes : StokesPairing g) (i : Fin 3) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b) :
    Integrable (summand g.frame i b) g.vol ∧ (∫ x, summand g.frame i b x ∂g.vol) = 0 := by
  let P := g.frame.covec (i + 1)
  let Q := scaleCovector hb (g.frame.covec (i + 2))
  let F := frameExterior g.frame P
  let G := frameExterior g.frame Q
  have hint (P : OneForm I (M := M)) (G : TwoForm I (M := M)) : Integrable (frameIntegrand g.frame P G) g.vol :=
    integrable_finsetSum _ fun j _ =>
      (((contMDiff_oneForm_apply P (g.frame.vec j)).mul
        (contMDiff_twoForm_apply G (g.frame.vec (j+1)) (g.frame.vec (j+2)))).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : summand g.frame i b = (fun x => frameIntegrand g.frame Q F x - frameIntegrand g.frame P G x) :=
    funext fun x => (summand_stokes_density g.frame i hb x).symm
  rw [heq]
  refine ⟨(hint Q F).sub (hint P G), ?_⟩
  rw [integral_sub (hint Q F) (hint P G)]
  exact sub_eq_zero.mpr (hStokes (frameExterior_derivative g.frame Q) (frameExterior_derivative g.frame P))

theorem framed_divergence_integrable (hStokes : StokesPairing g) (b : M → Fin 3 → ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) : Integrable (g.frame.divergence b) g.vol := by
  change Integrable (fun x => g.frame.divergence b x) g.vol
  simp_rw [divergence_sum]
  exact integrable_finsetSum _ fun i _ => (integrate_summand g hStokes i (hb i)).1

/-- The integral of the divergence of a smooth field vanishes for the metric volume
specified in the covering charts. -/
theorem framed_integral_divergence (hStokes : StokesPairing g) (b : M → Fin 3 → ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) :
    ∫ x, g.frame.divergence b x ∂g.vol = 0 := by
  simp_rw [divergence_sum]
  rw [integral_finsetSum _ (fun i _ => (integrate_summand g hStokes i (hb i)).1)]
  exact Finset.sum_eq_zero fun i _ => (integrate_summand g hStokes i (hb i)).2

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
