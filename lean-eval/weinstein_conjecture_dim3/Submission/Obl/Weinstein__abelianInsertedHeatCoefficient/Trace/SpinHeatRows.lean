-- Adapted from this LOT tree, o022/x0046 at b2372b6, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/SpinHeatRows.lean.
import Submission.Lib.FramedHeatTrace
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy
import Submission.Lib.FramedWeitzenbock.SpinReaction
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace.ChartFields

/-! # Real spin rows of the physical heat operator -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace Submission.Lib.SpinorFrame
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

abbrev SpinHilbert := WithLp 2 Spinor

def spinBasis : OrthonormalBasis (Fin 4) ℝ SpinHilbert :=
  (Complex.orthonormalBasisOneI.prod Complex.orthonormalBasisOneI).reindex finSumFinEquiv

theorem spinBasis_values : (fun j => (spinBasis j).ofLp) =
    ![(1,0), (Complex.I,0), (0,1), (0,Complex.I)] := by
  funext j
  fin_cases j <;> simp [spinBasis, OrthonormalBasis.reindex_apply, finSumFinEquiv,
    Complex.coe_orthonormalBasisOneI, Fin.addCases]

def spinProjection : Fiber →L[ℝ] SpinHilbert :=
  (WithLp.fstL 2 ℝ SpinHilbert ℝ).comp (WithLp.sndL 2 ℝ _ _)

theorem spinProjection_norm : ‖spinProjection‖ ≤ 1 := by
  apply spinProjection.opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  exact (WithLp.norm_fst_le _ v.snd).trans (WithLp.norm_snd_le _ v)

theorem spinProjection_fiber (v : Variation) : spinProjection (fiberEquiv v) = WithLp.toLp 2 v.2.1 := rfl

theorem spin_inner (u v : SpinHilbert) : ⟪u,v⟫ = realPair u.ofLp v.ofLp := by
  change inner ℝ u.fst v.fst + inner ℝ u.snd v.snd = _
  simp [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply, realPair, Complex.add_re, mul_comm]

/-- The whole spin insertion as a linear function of the three real
connection coefficients. -/
def spinActionCoeff : (Fin 3 → ℝ) →L[ℝ] SpinHilbert →L[ℝ] SpinHilbert :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm
  ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).smulRight
    (e.arrowCongr e ((Complex.I • cliffL j).restrictScalars ℝ))

theorem spinActionCoeff_apply (b : Fin 3 → ℝ) (v : SpinHilbert) :
    (spinActionCoeff b v).ofLp = spinCliffImag b v.ofLp := by
  apply Prod.ext
  · simp [spinActionCoeff, spinCliffImag, Fin.sum_univ_three, imagCoeff_apply, Complex.real_smul,
      Prod.smul_fst, Prod.fst_add]
    ring
  · simp [spinActionCoeff, spinCliffImag, Fin.sum_univ_three, imagCoeff_apply, Complex.real_smul,
      Prod.smul_snd, Prod.snd_add]
    ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def spinAction (P : OneForm I (M := M)) : C(M, SpinHilbert →L[ℝ] SpinHilbert) where
  toFun x := spinActionCoeff (g.frame.components P x)
  continuous_toFun := spinActionCoeff.continuous.comp (continuous_pi fun j =>
    Submission.Obl.Weinstein__framedPrimitivePairing.continuous_frame_component g P j)

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]

abbrev SpinL2 := Lp SpinHilbert 2 g.vol

def spinMultiplication (P : OneForm I (M := M)) : SpinL2 g →L[ℝ] SpinL2 g :=
  (ContinuousLinearMap.id ℝ (SpinHilbert →L[ℝ] SpinHilbert)).holderL g.vol ∞ 2 2
    (ContinuousMap.toLp ∞ g.vol ℝ (spinAction g P))

theorem spinMultiplication_apply (P : OneForm I (M := M)) (v : SpinL2 g) :
    ⇑(spinMultiplication g P v) =ᵐ[g.vol] fun x => spinAction g P x (v x) := by
  let W := ContinuousMap.toLp ∞ g.vol ℝ (spinAction g P)
  have h := (ContinuousLinearMap.id ℝ (SpinHilbert →L[ℝ] SpinHilbert)).coeFn_holder (r := 2) W v
  filter_upwards [h, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) g.vol (spinAction g P)]
    with x h₁ h₂
  exact h₁.trans (congrArg (fun A : SpinHilbert →L[ℝ] SpinHilbert => A (v x)) h₂)

theorem spinMultiplication_norm [FiniteDimensional ℝ E] :
    ∃ K ≥ (0:ℝ), ∀ (P : OneForm I (M := M)) (L : ℝ), 0 ≤ L → PrimitiveBound I c P L →
      ‖spinMultiplication g P‖ ≤ K*L := by
  obtain ⟨C,hC,hP⟩ := primitive_frame_bound c g.frame
  let A := (ContinuousLinearMap.id ℝ (SpinHilbert →L[ℝ] SpinHilbert)).holderL g.vol ∞ 2 2
  let U := ContinuousMap.toLp (E := SpinHilbert →L[ℝ] SpinHilbert) ∞ g.vol ℝ
  refine ⟨‖A‖*‖U‖*‖spinActionCoeff‖*C, by positivity, fun P L hL hb => ?_⟩
  have hsup : ‖spinAction g P‖ ≤ ‖spinActionCoeff‖*(C*L) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    apply (spinActionCoeff.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (hP P L hL hb x)) (norm_nonneg _)
  calc
    _ ≤ ‖A‖ * ‖U (spinAction g P)‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (‖U‖ * (‖spinActionCoeff‖*(C*L))) := by
      exact mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hsup U.opNorm_nonneg)) A.opNorm_nonneg
    _ = _ := by ring

def spinMode {r s : ℝ} {u : Configuration I M} (m : Modes g r u s) (i : m.carrier) : SpinL2 g :=
  spinProjection.compLp (m.basis i)

omit [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol] in
theorem spinMode_repr {r s : ℝ} {u : Configuration I M} (m : Modes g r u s) (i : m.carrier) :
    ⇑(spinMode g m i) =ᵐ[g.vol] fun x => WithLp.toLp 2 (i.val x).2.1 := by
  filter_upwards [spinProjection.coeFn_compLp (m.basis i), m.represents i] with x hx hx'
  exact hx.trans (congrArg spinProjection hx')

omit [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol] in
theorem spinMode_norm {r s : ℝ} {u : Configuration I M} (m : Modes g r u s) (i : m.carrier) :
    ‖spinMode g m i‖ ≤ 1 := by
  apply (spinProjection.norm_compLp_le (m.basis i)).trans
  rw [m.basis.orthonormal.norm_eq_one, mul_one]
  exact spinProjection_norm

theorem spinMode_diagonal {r s : ℝ} {u : Configuration I M} (m : Modes g r u s) (P : OneForm I (M := M))
    (i : m.carrier) : ⟪spinMultiplication g P (spinMode g m i), spinMode g m i⟫ =
      potentialElement g P i.val i.val := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spinMultiplication_apply g P (spinMode g m i), spinMode_repr g m i]
    with x hx hx'
  simp only [hx,hx', spin_inner, spinAction, ContinuousMap.coe_mk, spinActionCoeff_apply]

def trueSpinRow {r s : ℝ} {u : Configuration I M} (m : Modes g r u s) (t : ℝ) (i : m.carrier) :
    SpinL2 g := Real.exp (-t * (m.ev i)^2) • spinMode g m i

theorem insertedTrace_spinRows {r s : ℝ} {u : Configuration I M} (m : Modes g r u s)
    (P : OneForm I (M := M)) {W : ℝ} (hW : W ≠ 0) :
    let X := trueSpinRow g m (1/(2*W^2))
    m.insertedTrace P W = ((Real.sqrt Real.pi)⁻¹ * W⁻¹) *
      ∑' i, ⟪spinMultiplication g P (X i), X i⟫ := by
  dsimp only
  rw [Modes.insertedTrace, ← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [trueSpinRow, map_smul, real_inner_smul_left, real_inner_smul_right,
    spinMode_diagonal]
  have h : Real.exp (-((m.ev i / W)^2)) =
      (Real.exp (-(1/(2*W^2))*(m.ev i)^2))^2 := by
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h]
  ring

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
