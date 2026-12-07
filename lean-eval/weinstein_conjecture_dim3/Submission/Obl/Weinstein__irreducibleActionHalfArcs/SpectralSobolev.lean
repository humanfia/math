import Submission.Obl.Weinstein__irreducibleActionHalfArcs.ScalarPoisson
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.CoulombSystem
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Embeddings
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Bootstrap

/-! # Reference Hessian powers and framed Sobolev estimates -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open VariationHilbert HessianGradient SpectralBands MeasureTheory Set Filter UniformSpace
open scoped Manifold ContDiff Topology
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)

set_option backward.isDefEq.respectTransparency false

local notation "A" => operator g hu 0 0

omit [T2Space M] [I.Boundaryless] in
private theorem uniform_zero_iff (v : ℕ → Domain g) :
    UniformOrder g.frame g.vol 0 (fun n => field g (v n)) ↔ ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hv n := (field_smooth g (v n)).continuous
  have hi n := (((hv n).norm.pow 2).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _))
  have hp n := (((fiberPair.continuous.comp (hv n)).clm_apply (hv n)).integrable_of_hasCompactSupport
    (μ := g.vol) (.of_compactSpace _))
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨Real.sqrt (‖fiberPair‖*C),fun n => Real.le_sqrt_of_sq_le ?_⟩
    rw [norm_sq_eq]
    calc
      _ ≤ ∫ x, ‖fiberPair‖*‖field g (v n) x‖^2 ∂g.vol := by
        apply integral_mono (hp n) ((hi n).const_mul _)
        intro x
        change fiberPair (field g (v n) x) (field g (v n) x) ≤ ‖fiberPair‖ * ‖field g (v n) x‖ ^ 2
        exact (le_abs_self _).trans ((fiberPair.le_opNorm₂ _ _).trans_eq (by ring))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg fiberPair)
  · rintro ⟨C,hC⟩
    refine ⟨C ^ 2,fun n => ?_⟩
    have hle := integral_mono (hi n) (hp n) (fun x => norm_sq_le_metric (field g (v n) x))
    exact hle.trans ((norm_sq_eq g (v n)).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2))

omit [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless] in
private theorem reference_eq (d : Domain g) (x : M) :
    field g (A d) x = framePrincipal g.frame (field g d) x + frameCorrection g.frame x (field g d x) :=
  hessian_reference_expansion g 0 u (field_smooth g d) x

/-- Uniform bounds on the differential operator and on the sequence imply
one more framed Sobolev order. -/
theorem reference_order_gain (m : ℕ) (v : ℕ → Domain g)
    (hv : UniformOrder g.frame g.vol m (fun n => field g (v n)))
    (hA : UniformOrder g.frame g.vol m (fun n => field g (A (v n)))) :
    UniformOrder g.frame g.vol (m+1) (fun n => field g (v n)) := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  apply framePrincipal_gain g m (fun n => field_smooth g (v n)) hv
  let K := fun x => -frameCorrection g.frame x
  have hK : ContMDiff I 𝓘(ℝ,Variation →L[ℝ] Variation) ∞ K := (frameCorrection_smooth g.frame).neg
  have h (n : ℕ) : framePrincipal g.frame (field g (v n)) =
      fun x => field g (A (v n)) x + K x (field g (v n) x) := by
    funext x
    rw [reference_eq g hu]
    simp [K]
  simp_rw [h]
  exact uniformOrder_add _ _ m (fun n => field_smooth g (A (v n)))
    (fun n => hK.clm_apply (field_smooth g (v n))) hA
    (uniformOrder_coefficient _ _ m hK (fun n => field_smooth g (v n)) hv)

omit [T2Space M] [I.Boundaryless] in
/-- One application of the reference differential operator costs one framed derivative. -/
theorem reference_lowers_order (m : ℕ) (v : ℕ → Domain g)
    (hv : UniformOrder g.frame g.vol (m+1) (fun n => field g (v n))) :
    UniformOrder g.frame g.vol m (fun n => field g (A (v n))) := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hd j n := frame_deriv_smooth g.frame (field_smooth g (v n)) j
  have hr j n := (hessianSymbolRow j).contDiff.contMDiff.comp (hd j n)
  have hc n := (frameCorrection_smooth g.frame).clm_apply (field_smooth g (v n))
  have heq : (fun n => field g (A (v n))) = fun n x =>
      framePrincipal g.frame (field g (v n)) x + frameCorrection g.frame x (field g (v n) x) :=
    funext fun n => funext (reference_eq g hu (v n))
  rw [heq]
  apply uniformOrder_add _ _ m (fun n => framePrincipal_smooth _ (field_smooth g (v n))) hc
  · exact uniformOrder_sum_three _ _ m hr (fun j => uniformOrder_coefficient _ _ m
      (contMDiff_const (c := hessianSymbolRow j)) (hd j) (hv.2 j))
  · exact uniformOrder_coefficient _ _ m (frameCorrection_smooth g.frame) (fun n => field_smooth g (v n)) hv.1

/-- Bounded graph powers up to the m-th imply bounded frame derivatives of order m. -/
theorem uniformOrder_of_powers (m : ℕ) (v : ℕ → Domain g)
    (h : ∀ j ≤ m, ∃ C : ℝ, ∀ n, ‖(A^j) (v n)‖ ≤ C) :
    UniformOrder g.frame g.vol m (fun n => field g (v n)) := by
  induction m generalizing v with
  | zero =>
    apply (uniform_zero_iff g v).mpr
    simpa using h 0 le_rfl
  | succ m ih =>
    refine reference_order_gain g hu m v (ih v (fun j hj => h j (Nat.le_succ_of_le hj))) ?_
    apply ih (fun n => A (v n))
    intro j hj
    simpa only [pow_succ,mul_apply_eq_comp] using h (j+1) (Nat.succ_le_succ hj)

omit [T2Space M] [I.Boundaryless] in
/-- Framed Sobolev bounds imply bounds on the corresponding graph power. -/
theorem bounded_power_of_order (m : ℕ) (v : ℕ → Domain g)
    (h : UniformOrder g.frame g.vol m (fun n => field g (v n))) :
    ∃ C : ℝ, ∀ n, ‖(A^m) (v n)‖ ≤ C := by
  induction m generalizing v with
  | zero => simpa using (uniform_zero_iff g v).mp h
  | succ m ih =>
    simpa only [pow_succ,mul_apply_eq_comp] using
      ih (fun n => A (v n)) (reference_lowers_order g hu m v h)

/-- Finite spectral truncations of an element in the m-th graph domain have
uniformly bounded framed derivatives through order m. -/
theorem trunc_uniformOrder (res : DiscreteSpectral.Resolution A) {x : L2 g} {m : ℕ}
    (hx : SpectralApproximation.HasPower res m x) :
    UniformOrder g.frame g.vol m (fun n => field g (SpectralApproximation.trunc res x n)) := by
  apply uniformOrder_of_powers g hu m
  intro j hj
  have hc := SpectralApproximation.cauchy_pow_trunc res (SpectralApproximation.power_le res hj hx)
  obtain ⟨C,hC⟩ := hc.isBounded_range.exists_norm_le
  exact ⟨C,fun n => hC _ (mem_range_self n)⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
