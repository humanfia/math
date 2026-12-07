-- Adapted from this LOT tree, o041/x0078 at bf6d38d, EllipticGain.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.SobolevBounds
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianEstimate

/-! # Higher-order elliptic estimates for the extended Hodge–Dirac principal part -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open SpectralBands HessianGradient MeasureTheory Set
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The framed Hodge–Dirac principal operator acting on a variation. -/
def framePrincipal (f : Frame I M) (u : M → Variation) (x : M) : Variation :=
  ∑ j, hessianSymbolRow j (f.deriv j u x)

theorem framePrincipal_smooth (f : Frame I M) {u : M → Variation} (hu : ContMDiff I 𝓘(ℝ,Variation) ∞ u) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (framePrincipal f u) :=
  ContMDiff.sum fun j _ => (hessianSymbolRow j).contDiff.contMDiff.comp (frame_deriv_smooth f hu j)

/-- Commuting one derivative through the principal part gives smooth multiples of first derivatives. -/
theorem framePrincipal_commute [FiniteDimensional ℝ E] [I.Boundaryless] (f : Frame I M)
    {u : M → Variation} (hu : ContMDiff I 𝓘(ℝ,Variation) ∞ u) (j : Fin 3) (x : M) :
    framePrincipal f (f.deriv j u) x = f.deriv j (framePrincipal f u) x +
      ∑ i, ∑ k, (f.bracket i j k x • hessianSymbolRow i) (f.deriv k u x) := by
  have hD i := frame_deriv_smooth f hu i
  have hd := frame_deriv_sum f Finset.univ (fun i y => hessianSymbolRow i (f.deriv i u y))
    (fun i _ => (hessianSymbolRow i).contDiff.contMDiff.comp (hD i)) j x
  change f.deriv j (framePrincipal f u) x = _ at hd
  rw [hd,framePrincipal,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [frame_deriv_linear f _ (hD i)]
  have hc := eq_add_of_sub_eq (frame_deriv_commutator f hu i j x)
  rw [hc, map_add, map_sum]
  simp only [map_smul, smul_apply]
  abel

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
local instance : ∀ x : M, AddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem integral_fiberPair_le {u : M → Variation} (hu : Continuous u) :
    l2Pair g u u ≤ ‖fiberPair‖ * ∫ x, ‖u x‖^2 ∂g.vol := by
  let := framed_volume_finite g
  rw [← integral_const_mul]
  apply integral_mono (((fiberPair.continuous.comp hu).clm_apply hu).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((hu.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
  intro x
  change fiberPair (u x) (u x) ≤ ‖fiberPair‖ * ‖u x‖^2
  calc
    _ ≤ ‖fiberPair (u x) (u x)‖ := le_abs_self _
    _ ≤ _ := (fiberPair.le_opNorm₂ _ _).trans_eq (by ring)

/-- The integrated coercivity estimate for zero connection gives a uniform bound for every first derivative. -/
theorem framePrincipal_gain_zero {U : ℕ → M → Variation} (hU : ∀ n, ContMDiff I 𝓘(ℝ,Variation) ∞ (U n))
    (u : UniformOrder g.frame g.vol 0 U) (p : UniformOrder g.frame g.vol 0 (fun n => framePrincipal g.frame (U n)))
    (j : Fin 3) : UniformOrder g.frame g.vol 0 (fun n => g.frame.deriv j (U n)) := by
  let := framed_volume_finite g
  obtain ⟨A,hA⟩ := u
  obtain ⟨B,hB⟩ := p
  obtain ⟨C,hC,henergy⟩ := covariant_energy_estimate g
  have hz : IsExteriorDerivative I (0 : OneForm I (M := M)) 0 := by
    intro X Y x
    change 0 = mfderiv I 𝓘(ℝ) (fun _ : M => (0:ℝ)) x _ - mfderiv I 𝓘(ℝ) (fun _ : M => (0:ℝ)) x _ - 0
    simp
  refine ⟨2*(‖fiberPair‖*B) + C*(‖fiberPair‖*A),fun n => ?_⟩
  let D (x : M) (i : Fin 3) := g.frame.deriv i (U n) x
  have hd i : Continuous (fun x => D x i) := (frame_deriv_smooth g.frame (hU n) i).continuous
  have h0 i x : nabla g.frame 0 i (U n) x = D x i := by
    rw [nabla_expansion g.frame 0 (hU n)]
    change _ + (0:ℝ) • _ = _
    simp [D]
  have h := henergy 0 0 hz 0 le_rfl (fun x => by change ‖(0 : Fin 3 → ℝ)‖ ≤ 0; simp) (U n) (hU n)
  simp only [h0, add_zero, mul_one] at h
  change (∫ x, gradientSquare (D x) ∂g.vol) ≤ 2*l2Pair g (framePrincipal g.frame (U n)) (framePrincipal g.frame (U n)) + C*l2Pair g (U n) (U n) at h
  have hpoint (x : M) : ‖D x j‖^2 ≤ gradientSquare (D x) :=
    (norm_sq_le_metric _).trans (Finset.single_le_sum (fun k _ => fiberPair_nonneg (D x k)) (Finset.mem_univ j))
  have hint : Integrable (fun x => gradientSquare (D x)) g.vol :=
    (continuous_finsetSum _ fun i _ => (fiberPair.continuous.comp (hd i)).clm_apply (hd i)).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply (integral_mono (((hd j).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) hint hpoint).trans (h.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left ((integral_fiberPair_le g (framePrincipal_smooth _ (hU n)).continuous).trans
    (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))) (by norm_num))
    (mul_le_mul_of_nonneg_left ((integral_fiberPair_le g (hU n).continuous).trans
    (mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _))) (zero_le_one.trans hC))

/-- If the field and its principal operator are bounded in order `m`, the field is bounded
in order `m+1`. No constant in this estimate varies with the member of the sequence. -/
theorem framePrincipal_gain (m : ℕ) {U : ℕ → M → Variation} (hU : ∀ n, ContMDiff I 𝓘(ℝ,Variation) ∞ (U n))
    (u : UniformOrder g.frame g.vol m U) (p : UniformOrder g.frame g.vol m (fun n => framePrincipal g.frame (U n))) :
    UniformOrder g.frame g.vol (m+1) U := by
  let := framed_volume_finite g
  let := FiniteDimensional.completeSpace ℝ E
  induction m generalizing U with
  | zero => exact ⟨u,framePrincipal_gain_zero g hU u p⟩
  | succ m ih =>
    refine ⟨u,fun j => ih (fun n => frame_deriv_smooth g.frame (hU n) j) (u.2 j) ?_⟩
    let A (i k : Fin 3) (x : M) := g.frame.bracket i j k x • hessianSymbolRow i
    let d (k : Fin 3) (n : ℕ) := g.frame.deriv k (U n)
    have hA i k : ContMDiff I 𝓘(ℝ,Variation →L[ℝ] Variation) ∞ (A i k) := (frame_bracket_smooth g.frame i j k).smul contMDiff_const
    have hd k n : ContMDiff I 𝓘(ℝ,Variation) ∞ (d k n) := frame_deriv_smooth g.frame (hU n) k
    have hs i k n := (hA i k).clm_apply (hd k n)
    have hpc n := framePrincipal_smooth g.frame (hU n)
    have eq n : framePrincipal g.frame (d j n) = fun x => g.frame.deriv j (framePrincipal g.frame (U n)) x +
        ∑ i, ∑ k, A i k x (d k n x) := funext (framePrincipal_commute g.frame (hU n) j)
    change UniformOrder _ _ _ (fun n => framePrincipal g.frame (d j n))
    simp_rw [eq]
    apply uniformOrder_add g.frame g.vol m (fun n => frame_deriv_smooth g.frame (hpc n) j)
      (fun n => ContMDiff.sum fun i _ => ContMDiff.sum fun k _ => hs i k n) (p.2 j)
    exact uniformOrder_sum_three _ _ m (fun i n => ContMDiff.sum fun k _ => hs i k n)
      (fun i => uniformOrder_sum_three _ _ m (hs i) (fun k => uniformOrder_coefficient _ _ m (hA i k) (hd k) (u.2 k)))

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
