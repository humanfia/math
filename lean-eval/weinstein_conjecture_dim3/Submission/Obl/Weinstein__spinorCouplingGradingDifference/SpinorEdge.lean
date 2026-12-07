import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Rectangle
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.SolutionCompact
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.SpectralCone

/-! # A gap cone for the spinor perturbation in physical L² -/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock
open Estimates Estimates.SpectralBands Estimates.HessianGradient Physical
open Set MeasureTheory
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) [CompactSpace M] [BorelSpace M] [BackgroundData g]

/-- Squaring the mixed block gives the physical spinor length squared times
the identity. Integrating this pointwise bound controls the displacement of
the Hessian on every smooth test variation. -/
theorem spinor_edge_lipschitz {L r : ℝ} {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hp : Pointwise g L r u) (s t : ℝ) (v : Domain g) :
    ‖operator g (damped_smooth hu s) r 1 v - operator g (damped_smooth hu t) r 1 v‖ ≤
      (2*(2+2*L)*Real.sqrt r * |s-t|)*‖v‖ := by
  let T := Real.sqrt (2*r)*(t-s)
  let B := 2*(2+2*L)*Real.sqrt r * |s-t|
  have hL' : 0 ≤ 2+2*L := by linarith
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let z := operator g (damped_smooth hu s) r 1 v - operator g (damped_smooth hu t) r 1 v
  have disp (x : M) : field g z x = T • hessianPotential 0 (u.spinor x) (field g v x) := by
    change hessian g r (damped u s) 1 (field g v) x -
      hessian g r (damped u t) 1 (field g v) x = _
    rw [DiracCounting.hessian_spinor_difference g r (damped u s) (damped u t) 1 rfl (field_smooth g v) x]
    simp only [damped,one_mul,← sub_smul,sub_sub_sub_cancel_left,smul_smul,map_smul,smul_apply,
      spinorMassForm_apply,T]
  have mass (x : M) : realPair (u.spinor x) (u.spinor x) ≤ 2*(2+2*L)^2 := by
    have hh := (le_abs_self _).trans (spinPair_bound (u.spinor x) (u.spinor x))
    rw [spinPair_value] at hh
    have hnorm := pointwise_spinor_norm g hL hr hp x
    nlinarith only [hh, (sq_le_sq₀ (norm_nonneg _) hL').mpr hnorm]
  have coef : T^2 * (2*(2+2*L)^2) = B^2 := by
    simp only [T,B,mul_pow,Real.sq_sqrt hr',Real.sq_sqrt (by positivity : 0 ≤ 2*r),sq_abs]
    ring
  have bound (x : M) : fiberPair (field g z x) (field g z x) ≤ B^2 * fiberPair (field g v x) (field g v x) := by
    rw [disp]
    simp only [map_smul,smul_apply,smul_eq_mul, fiberPair_apply,hessian_spinor_mass_pair]
    calc
      T*(T*(realPair (u.spinor x) (u.spinor x)*variationPair (field g v x) (field g v x))) =
        (T^2 * realPair (u.spinor x) (u.spinor x)) * variationPair (field g v x) (field g v x) := by ring
      _ ≤ (T^2*(2*(2+2*L)^2))*variationPair (field g v x) (field g v x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mass x) (sq_nonneg _))
          (fiberPair_apply _ _ ▸ fiberPair_nonneg (field g v x))
      _ = _ := by rw [coef]
  let _ := BackgroundData.finite (g := g)
  have hi (w : Domain g) : Integrable (fun x ↦ fiberPair (field g w x) (field g w x)) g.vol :=
    ((fiberPair.continuous.comp (field_smooth g w).continuous).clm_apply
      (field_smooth g w).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := integral_mono (hi z) ((hi v).const_mul (B^2)) bound
  rw [integral_const_mul, ← norm_sq_eq, ← norm_sq_eq, ← mul_pow] at he
  exact le_of_sq_le_sq he (mul_nonneg hB (norm_nonneg _))

variable [T2Space M] [I.Boundaryless]

/-- The local gap cone on the whole terminal edge, with a uniform speed of
order the square root of the scale. -/
theorem spinor_edge_cone {h : OneForm I (M := M)} {L r : ℝ} {u : Configuration I M}
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hu : Solves g h r u) (hp : Pointwise g L r u) (t z : ℝ) :
    ∃ ε > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ e : ℝ, |s-t| < ε → |e-z| < ε →
      (2*(2*(2+2*L)*Real.sqrt r))*|s-t| < |e-z| → inGap g r (damped u s) 1 e := by
  let A (s : ℝ) := operator g (damped_smooth hu.1 s) r 1
  have hc₀ : IsCompactOperator (GraphHilbert.inclusion (A 0)) := by
    have hA : A 0 = operator g hu.1 r 1 := by
      ext v : 1
      apply field_injective g
      change hessian g r (damped u 0) 1 (field g v) = hessian g r u 1 (field g v)
      rw [damped_zero]
    rw [hA]
    exact compact_at_solution g hL hr hu hp
  have hB : 0 ≤ 2*(2+2*L)*Real.sqrt r := by
    have : 0 ≤ 2+2*L := by linarith
    positivity
  obtain ⟨ε,hε,H⟩ := symmetric_family_cone (Physical.inclusion g) A
    (fun s ↦ operator_symmetric g (damped_smooth hu.1 s) r 1) hB
    (spinor_edge_lipschitz g hu.1 hL hr hp)
    (fun v hv ⟨C,hC⟩ ↦ graph_subsequence _ hc₀ v hv hC) t z
  refine ⟨ε,hε,fun s hs e hst hez hsl v hev ↦ ?_⟩
  let w := ofSmooth g hev.1
  have eqn : A s w = e • w := Module.End.mem_eigenspace_iff.mp
    ((mem_eigenspace_iff g (damped_smooth hu.1 s) r 1 e w).mpr hev)
  exact congrArg (field g) (H s hs e hst hez hsl w eqn)

end Submission.Obl.Weinstein__spinorCouplingGradingDifference
