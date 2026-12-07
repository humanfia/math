-- Adapted from this LOT tree, o070/x0171 at deb4397, CorrectedSlab.lean.
-- Adapted from this LOT tree, o060/98472b2, CorrectedSlab.lean.
-- Adapted from this LOT tree, o060/x0157 at 9683f1c, CorrectedSlab.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombForcing

/-! # A priori graph bounds for the finite and limiting Coulomb equations -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior

open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open Submission.Obl.Weinstein__hessianSpectralWindows Set Metric
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped NNReal

variable {Y W : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The bounds on the corrected source depend on the phase operator and the
uncorrected source, uniformly in the Coulomb and exact projections. -/
theorem lower_on_balls (C E : ℕ → Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1)
    (S M : ℝ≥0) :
    FamilyBounds.Bounds ((closedBall (0 : Y →L[ℝ] Y) S) ×ˢ closedBall (0 : Y) M)
      (fun n z => CoulombForcing.lower (C n) (E n) z.1 z.2) := by
  let U := (closedBall (0 : Y →L[ℝ] Y) S) ×ˢ closedBall (0 : Y) M
  have phase : FamilyBounds.Bounds U (fun _ => Prod.fst) :=
    FamilyBounds.const_family (B := S) (fun z hz => by simpa only [mem_closedBall,dist_zero_right] using hz.1)
      LipschitzWith.prod_fst.lipschitzOnWith
  have source : FamilyBounds.Bounds U (fun _ => Prod.snd) :=
    FamilyBounds.const_family (B := M) (fun z hz => by simpa only [mem_closedBall,dist_zero_right] using hz.2)
      LipschitzWith.prod_snd.lipschitzOnWith
  exact CoulombForcing.uniform_bounds C E bc be _ _ phase source

omit [CompleteSpace Y] in
private theorem input_distance (B : W →L[ℝ] W →L[ℝ] Y) (σ : W →L[ℝ] Y →L[ℝ] Y) (s t : W) (v w : Y) :
    dist (σ s,B s s+v) (σ t,B t t+w) ≤
      (‖σ‖+‖B‖)*(1+‖s‖+‖t‖)*‖s-t‖ + ‖v-w‖ := by
  rw [Prod.dist_eq]
  have hσ : ‖σ s-σ t‖ ≤ ‖σ‖*‖s-t‖ := by rw [← map_sub]; exact σ.le_opNorm _
  have hB := FlowHolder.quadratic_difference B s t
  have c₁ : ‖σ‖ ≤ (‖σ‖+‖B‖)*(1+‖s‖+‖t‖) := by
    nlinarith only [norm_nonneg B,mul_nonneg (norm_nonneg σ) (norm_nonneg s),mul_nonneg (norm_nonneg σ) (norm_nonneg t),
      mul_nonneg (norm_nonneg B) (norm_nonneg s),mul_nonneg (norm_nonneg B) (norm_nonneg t)]
  have c₂ : ‖B‖*(‖s‖+‖t‖) ≤ (‖σ‖+‖B‖)*(1+‖s‖+‖t‖) := by
    nlinarith only [norm_nonneg B,norm_nonneg σ,mul_nonneg (norm_nonneg σ) (norm_nonneg s),
      mul_nonneg (norm_nonneg σ) (norm_nonneg t)]
  simp only [dist_eq_norm]
  refine max_le ((hσ.trans (mul_le_mul_of_nonneg_right c₁ (norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))) ?_
  rw [show B s s+v-(B t t+w) = (B s s-B t t)+(v-w) by abel]
  exact (norm_add_le _ _).trans (add_le_add (hB.trans (mul_le_mul_of_nonneg_right c₂ (norm_nonneg _))) le_rfl)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : UniformSpace.Completion V ≃ₗᵢ[ℝ] Y)

include b in
/-- The center estimate admits a lower-order source with a spatial modulus
proportional to the observed trajectory increment and a separate time modulus. -/
theorem controlled_graph_bound (hA : A.IsSymmetric) (L : GraphHilbert.Space A →L[ℝ] W)
    {I : ℝ} (hI : 0 ≤ I) (interp : ∀ x, ‖L x‖^4 ≤ I*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (B : W →L[ℝ] W →L[ℝ] Y) (σ : W →L[ℝ] Y →L[ℝ] Y)
    (C E : ℕ → Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1) (S M D P : ℝ≥0) :
    ∃ U : ℝ, ∀ (n : ℕ) (x : ℝ → GraphHilbert.Space A) (p f : ℝ → Y), Continuous x → Continuous f →
      (∀ s, |s| ≤ 1 → ∀ t, |t| ≤ 1 →
        ‖p s-p t‖ ≤ P*(1+‖L (x s)‖+‖L (x t)‖)*‖L (x s)-L (x t)‖ + D*|s-t|) →
      (∀ t, |t| ≤ 1 → f t = CoulombForcing.lower (C n) (E n) (σ (L (x t)))
        (B (L (x t)) (L (x t))+p t)) →
      (∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s))) (-(F (GraphHilbert.action A (x t))+f t)) t) →
      (∀ t, |t| ≤ 1 → ‖F (GraphHilbert.inclusion A (x t))‖ ≤ M ∧
        ‖σ (L (x t))‖ ≤ S ∧ ‖B (L (x t)) (L (x t))+p t‖ ≤ M) → ‖x 0‖ ≤ U := by
  obtain ⟨⟨N,hN⟩,K,lip⟩ := lower_on_balls C E bc be S M
  obtain ⟨U,est⟩ := graph_bound b F hA L hI interp (M := max (M:ℝ) N) (K := (K:ℝ)*(‖σ‖+‖B‖+P))
    (D := (K:ℝ)*D) (le_trans M.coe_nonneg (le_max_left ..)) (by positivity) (by positivity)
  refine ⟨U,?_⟩
  intro n x p f cx cf lp eqn flow bound
  let z (t : ℝ) := (σ (L (x t)), B (L (x t)) (L (x t))+p t)
  have mem (t : ℝ) (ht : |t| ≤ 1) : z t ∈ closedBall 0 (S:ℝ) ×ˢ closedBall 0 (M:ℝ) := by
    simpa only [z,mem_prod,mem_closedBall,dist_zero_right] using (bound t ht).2
  refine est x f cx cf (fun s hs t ht => ?_) flow (fun t ht => ?_)
  · have h := ((lip n).dist_le_mul (z s) (mem s hs) (z t) (mem t ht)).trans
      (mul_le_mul_of_nonneg_left (input_distance B σ (L (x s)) (L (x t)) (p s) (p t)) K.coe_nonneg)
    rw [eqn s hs,eqn t ht]
    rw [dist_eq_norm] at h
    apply h.trans
    have := mul_le_mul_of_nonneg_left (lp s hs t ht) K.coe_nonneg
    linarith only [this]
  · refine ⟨(bound t ht).1.trans (le_max_left ..),?_⟩
    rw [eqn t ht]
    exact (hN n (z t) (mem t ht)).trans (le_max_right ..)

include b in
/-- On a single normalized slab, bounds on the measured field, ordinary source,
and spinor phase give a graph radius independent of both cutoffs. The same
statement with constant projections applies to the limiting Coulomb flow. -/
theorem corrected_graph_bound (hA : A.IsSymmetric) (L : GraphHilbert.Space A →L[ℝ] W)
    {I : ℝ} (hI : 0 ≤ I) (interp : ∀ x, ‖L x‖^4 ≤ I*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (B : W →L[ℝ] W →L[ℝ] Y) (σ : W →L[ℝ] Y →L[ℝ] Y)
    (C E : ℕ → Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1) (S M D : ℝ≥0) :
    ∃ U : ℝ, ∀ (n : ℕ) (x : ℝ → GraphHilbert.Space A) (p f : ℝ → Y), Continuous x → Continuous f →
      LipschitzWith D p →
      (∀ t, |t| ≤ 1 → f t = CoulombForcing.lower (C n) (E n) (σ (L (x t)))
        (B (L (x t)) (L (x t))+p t)) →
      (∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s))) (-(F (GraphHilbert.action A (x t))+f t)) t) →
      (∀ t, |t| ≤ 1 → ‖F (GraphHilbert.inclusion A (x t))‖ ≤ M ∧
        ‖σ (L (x t))‖ ≤ S ∧ ‖B (L (x t)) (L (x t))+p t‖ ≤ M) → ‖x 0‖ ≤ U := by
  obtain ⟨R,est⟩ := controlled_graph_bound b F hA L hI interp B σ C E bc be S M D 0
  refine ⟨R,?_⟩
  intro n x p f cx cf lp eqn flow bound
  apply est n x p f cx cf _ eqn flow bound
  intro s _ t _
  simpa only [NNReal.coe_zero,zero_mul,zero_add,dist_eq_norm,Real.norm_eq_abs] using lp.dist_le_mul s t

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CorrectedInterior
