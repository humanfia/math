-- Adapted from this LOT tree, o060/x0157 at b1d65fa, TwistedSlab.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.PhysicalCoulombSlab

/-! # Uniform graph bounds across an interpolated Dirac connection -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open MeasureTheory SpectralBands HessianGradient
open scoped Manifold ContDiff NNReal ENNReal GraphHilbert VariationHilbert

private theorem modulated_increment {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : W →L[ℝ] Y) (u v : W) (p q : Y) (s t : ℝ) :
    ‖(s • F u+p)-(t • F v+q)‖ ≤
      |s| * (‖F‖*‖u-v‖)+|s-t| * ‖F v‖+‖p-q‖ := by
  rw [show (s • F u+p)-(t • F v+q) = (s • F (u-v)+(s-t) • F v)+(p-q) by
    rw [map_sub,smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (F.le_opNorm _) (abs_nonneg _)) _

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r τ : ℝ)

local notation "A" => operator g hu r τ
local notation "X" => GraphHilbert.Space A
local notation "J" => graphValue g hu r τ
local notation "L" => graphL4 g hu r τ
local notation "U" => ShiftedHessian.inverse g hu r τ
local notation "σ" => GaugePrimitive.phaseMap g hu r τ
local notation "Q" => graphBilinear g hu r τ quadraticFiber

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h : (4:ℝ≥0)⁻¹+4⁻¹=2⁻¹ := by norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (show (4:ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_inv (show (2:ℝ≥0) ≠ 0 by norm_num),ENNReal.coe_ofNat] using congrArg (fun v : ℝ≥0 => (v:ℝ≥0∞)) h

/-- The fixed second column in the varying Dirac operator takes only the
spinor of the first input; its measured norm is uniform on a spinor ball. -/
theorem mixed_spin_bound (v d : X) {S : ℝ} (spin : ∀ᵐ x ∂g.vol, ‖(L v x).2.1‖ ≤ S) :
    ‖Q v d‖ ≤ ‖quadraticFiber‖*S*‖J d‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have prod : (fun x => Q v d x) =ᵐ[g.vol] fun x => quadraticFiber (L v x) (L d x) :=
    quadraticFiber.coeFn_holder (r := 2) (L v) (L d)
  filter_upwards [prod,PhysicalSource.graph_field_ae g hu r τ d,spin] with x hp hj hs
  rw [hp,hj]
  exact (PhysicalSource.quadratic_fiber_bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (norm_nonneg quadraticFiber)) (norm_nonneg _))

/-- The center graph norm is common to all finite cutoffs and all connection
interpolations with the indicated amplitude and speed. Only the original
magnetic term is assumed Lipschitz in time. -/
theorem physical_twisted_graph_bound (b : DiscreteSpectral.Resolution A) (d : X)
    (C E₀ : ℕ → SectionL2 g →L[ℝ] SectionL2 g) (hc : ∀ n, ‖C n‖ ≤ 1) (he : ∀ n, ‖E₀ n‖ ≤ 1)
    (S N D H₀ H₁ : ℝ≥0) :
    ∃ R : ℝ, ∀ (n : ℕ) (v : ℝ → X) (p f : ℝ → SectionL2 g) (α : ℝ → ℝ),
      Continuous v → Continuous f → LipschitzWith D p → LipschitzWith H₁ α → (∀ t, |t| ≤ 1 → |α t| ≤ H₀) →
      (∀ t, |t| ≤ 1 → f t = CoulombForcing.lower (C n) (E₀ n) (σ (L (v t)))
        (Q (v t) (v t)+(α t • Q (v t) d+p t))) →
      (∀ t, HasDerivAt (fun s => J (v s)) (-(graphAction g hu r τ (v t)+f t)) t) →
      (∀ t, |t| ≤ 1 → ‖J (v t)‖ ≤ N ∧ ‖p t‖ ≤ N ∧
        ∀ᵐ x ∂g.vol, ‖(L (v t) x).2.1‖ ≤ S) → ‖v 0‖ ≤ R := by
  let B := quadraticFiber.holderL g.vol 4 4 2
  let F := B.flip (L d)
  let T₀ : ℝ≥0 := ⟨‖quadraticFiber‖*S*‖J d‖,by positivity⟩
  let M₀ : ℝ≥0 := ⟨‖quadraticFiber‖*S*N+H₀*T₀+N,by positivity⟩
  let S₀ : ℝ≥0 := ⟨‖GaugePrimitive.phaseFiber‖*S*‖(J).comp (U).toContinuousLinearMap‖,by positivity⟩
  obtain ⟨I₀,hI,interp⟩ := MonopoleCompact.graph_interpolation g hu r τ
  obtain ⟨R,est⟩ := controlled_graph_bound b (physicalEquiv g) (operator_symmetric g hu r τ) L hI interp
    B σ C E₀ hc he S₀ M₀ (D+H₁*T₀) (H₀*‖F‖₊)
  refine ⟨R,?_⟩
  intro n v p f α cv cf lp lα bα source flow bound
  let ext (t : ℝ) := α t • F (L (v t))+p t
  have mixed (t : ℝ) (ht : |t| ≤ 1) : ‖F (L (v t))‖ ≤ T₀ :=
    mixed_spin_bound g hu r τ (v t) d (bound t ht).2.2
  apply est n v ext f cv cf _ source flow
  · intro t ht
    obtain ⟨val,bp,spin⟩ := bound t ht
    refine ⟨val.trans (by change (N:ℝ) ≤ ‖quadraticFiber‖*S*N+H₀*T₀+N; exact le_add_of_nonneg_left (by positivity)),phase_norm g hu r τ _ S spin,?_⟩
    have m := mul_le_mul_of_nonneg_left val (show 0 ≤ ‖quadraticFiber‖*(S:ℝ) by positivity)
    have force : ‖ext t‖ ≤ H₀*T₀+N := by
      refine (norm_add_le _ _).trans (add_le_add ?_ bp)
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (bα t ht) (mixed t ht) (norm_nonneg _) H₀.coe_nonneg
    exact (norm_add_le _ _).trans ((add_le_add ((PhysicalSource.quadratic_bound g hu r τ _ spin).trans m)
      force).trans_eq (by change _ = ‖quadraticFiber‖*(S:ℝ)*N + H₀*T₀+N; ring))
  · intro s hs t ht
    have time : ‖p s-p t‖ ≤ D*|s-t| := by simpa only [dist_eq_norm,Real.norm_eq_abs] using lp.dist_le_mul s t
    have speed : |α s-α t| ≤ H₁*|s-t| := by simpa only [Real.dist_eq] using lα.dist_le_mul s t
    have h := modulated_increment F (L (v s)) (L (v t)) (p s) (p t) (α s) (α t)
    apply h.trans
    let dist := ‖L (v s)-L (v t)‖
    have dt : 0 ≤ dist := norm_nonneg _
    have m := mul_le_mul speed (mixed t ht) (norm_nonneg _) (by positivity)
    have w := mul_le_mul_of_nonneg_right (bα s hs) (mul_nonneg (norm_nonneg F) dt)
    have large : (1:ℝ) ≤ 1+‖L (v s)‖+‖L (v t)‖ := by linarith [norm_nonneg (L (v s)),norm_nonneg (L (v t))]
    calc
      _ ≤ (H₀:ℝ)*(‖F‖*dist)+(H₁*|s-t|)*T₀+D*|s-t| := add_le_add (add_le_add w m) time
      _ ≤ ((H₀:ℝ)*‖F‖)*(1+‖L (v s)‖+‖L (v t)‖)*dist+((D:ℝ)+H₁*T₀)*|s-t| := by
        nlinarith only [mul_le_mul_of_nonneg_right large (mul_nonneg (mul_nonneg H₀.coe_nonneg (norm_nonneg F)) dt)]
      _ = _ := rfl

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CorrectedInterior
