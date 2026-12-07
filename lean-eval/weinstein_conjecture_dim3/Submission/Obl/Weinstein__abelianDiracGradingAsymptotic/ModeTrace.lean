import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.PhysicalPencil
import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.GaussianPrimitive
import Submission.Lib.FramedHeatTrace

/-! # Comparison at the physical heat-trace normalization -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace Submission.Lib.FramedWeitzenbock
open MeasureTheory Set Filter Real
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c}
  {r : ℝ} {P : OneForm I (M := M)} {F : TwoForm I (M := M)}
  [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol]

variable (m : ∀ s : ℝ, Modes g r ⟨P,F,0⟩ s)
  (weak : ∀ s i, WeakEigen g r ⟨P,F,0⟩ s ((m s).ev i) ((m s).basis i))

def scaledModes (W : ℝ) :=
  physicalPencil g W (fun s => (m s).basis) (fun s => (m s).ev) (fun _ i => i.val)
    (fun s => (m s).eigen) (fun s => (m s).represents) weak

theorem scaledModes_inserted (W s : ℝ) :
    (scaledModes m weak W).inserted (fun x => (√π)⁻¹ * exp (-(x^2))) s =
      (m s).insertedTrace P W := by
  apply tsum_congr
  intro i
  change _ * ⟪W⁻¹ • connectionVariation g P ((m s).basis i), (m s).basis i⟫ = _
  rw [real_inner_smul_left, connectionVariation_diagonal g P ((m s).represents i)]
  congr 2
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  apply congrArg (fun z => realPair z (i.val x).2.1)
  simp only [spinCliffImag, sum_apply, smul_apply, imagCoeff_apply, mul_smul,
    Submission.Lib.SpinorFrame.cliffL_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.coe_smul, smul_comm]

omit [BorelSpace M] [CompactSpace M] [IsFiniteMeasure g.vol] in
private theorem mode_ne_cut {s : ℝ} {w : ℝ} (hgap : inGap g r ⟨P,F,0⟩ s w)
    (i : (m s).carrier) : (m s).ev i ≠ w := by
  rintro rfl
  have he := hgap _ ((m s).eigen i)
  have hb : (m s).basis i = 0 := by
    apply Lp.ext
    filter_upwards [(m s).represents i, Lp.coeFn_zero (E := Fiber) (p := 2) (μ := g.vol)] with x hx h0
    exact hx.trans ((by simp [he] : fiberEquiv (i.val x) = 0).trans h0.symm)
  exact (m s).basis.orthonormal.ne_zero i hb

/-- Universal constant for the tails at the two endpoints. -/
def endpointConstant : ℝ := 2 * (Classical.choose_spec gaussian_primitive).choose

theorem endpointConstant_nonneg : 0 ≤ endpointConstant :=
  mul_nonneg (by norm_num) (Classical.choose_spec gaussian_primitive).choose_spec.1

include weak in
/-- The numerical comparison needed for the actual zero-spinor grading.
One modes family suffices. Neither a labeling in s nor a count of crossings
with nonzero derivative is required. -/
theorem grading_trace_bound :
    ∀ (W B Err a₀ : ℝ), 0 < W →
      (∀ s ∈ Icc (0:ℝ) 1, Summable (fun i => gaussianWeight ((m s).ev i / W)) ∧
        (∑' i, gaussianWeight ((m s).ev i / W)) ≤ B) →
      (∀ s ∈ Icc (0:ℝ) 1, ∀ w > (0:ℝ),
        (windowRank g r ⟨P,F,0⟩ s w : ℝ) =
         ∑' i, (Ico 0 w).indicator 1 ((m s).ev i)) →
      (∀ s ∈ Icc (0:ℝ) 1, |(m s).insertedTrace P W - a₀*s| ≤ Err) →
      ∀ k, HasGrading g r ⟨P,F,0⟩ k → |(k : ℝ) - a₀/2| ≤ Err + endpointConstant*B := by
  obtain ⟨hD, hG, htail⟩ := (Classical.choose_spec gaussian_primitive).choose_spec
  intro W B Err a₀ hW hB hcount hins k hk
  obtain ⟨N, s, w, hs0, hs1, hmon, hcut, rfl⟩ := hk
  let A := scaledModes m weak W
  let Q (x : ℝ) := a₀ * x^2 / 2
  have hQ (x : ℝ) : HasDerivAt Q (a₀*x) x := by
    simpa [Q, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using
      ((((hasDerivAt_id x).pow 2).const_mul a₀).div_const 2)
  have h := A.flow_comparison hG htail hD hB hQ
    (fun t ht => (scaledModes_inserted m weak W t) ▸ hins t ht)
    s (fun j => w j / W) hs0 hs1 hmon (fun j => ⟨div_nonneg (hcut j).1.le hW.le,
      fun t ht i he => mode_ne_cut m ((hcut j).2 t ht).1 i ((div_left_inj₀ hW.ne').mp he)⟩)
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : ℝ) (hv : 0 < v) :
      A.count t (v / W) = (windowRank g r ⟨P,F,0⟩ t v : ℝ) := by
    rw [hcount t ht v hv]
    apply tsum_congr
    intro i
    change (Ico 0 (v/W)).indicator (1 : ℝ → ℝ) ((m t).ev i / W) = _
    simp only [Set.indicator_apply, mem_Ico, le_div_iff₀ hW, zero_mul,
      div_lt_div_iff_of_pos_right hW, Pi.one_apply]
  have hI (j) : s j ∈ Icc (0:ℝ) 1 :=
    ⟨hs0 ▸ hmon (Fin.zero_le j), hs1 ▸ hmon (Fin.le_last j)⟩
  push_cast
  simpa only [fun j => hc _ (hI j.succ) _ (hcut j).1, fun j => hc _ (hI j.castSucc) _ (hcut j).1,
    endpointConstant, Q, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), mul_one, mul_zero, zero_div, sub_zero] using h

end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
