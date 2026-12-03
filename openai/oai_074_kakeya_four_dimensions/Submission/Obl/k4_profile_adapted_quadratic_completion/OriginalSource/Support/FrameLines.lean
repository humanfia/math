/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/FrameLines.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/FrameLines.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/FragmentHeavyGroup.lean. Existing attributions are retained.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.SourceJointSupport

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

noncomputable section
open MeasureTheory Set
open Submission.Obl.k4_clean_cover_graph_atlas Submission.Lib.K4XInterface

/-- The frame intercept, truncated to a set of lines. -/
def frameInterceptOn (A₀ : Set Line) (T : ℕ) (c u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (l : Line) : Base := by
  classical
  exact if l ∈ A₀ then frameIntercept T c u Q l else 0

/-- The frame velocity, truncated to a set of lines. -/
def frameVelocityOn (A₀ : Set Line) (T : ℕ) (u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (l : Line) : Plane := by
  classical
  exact if l ∈ A₀ then frameVelocity T u Q l else 0

lemma affineBase_frameOn {A₀ : Set Line} {T : ℕ} {c u : Plane} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {x : Event} (hx : x.1 ∈ A₀) :
    affineBase (frameInterceptOn A₀ T c u Q) (frameVelocityOn A₀ T u Q) x =
      affineBase (frameIntercept T c u Q) (frameVelocity T u Q) x := by
  classical
  unfold affineBase frameInterceptOn frameVelocityOn
  rw [if_pos hx, if_pos hx]

lemma measurable_frameIntercept (T : ℕ) (c u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (frameIntercept T c u Q) := by
  have h : Continuous (frameIntercept T c u Q) := by
    unfold frameIntercept zc
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · simp only [Matrix.cons_val_one, Matrix.head_cons]
      refine continuous_const.mul ?_
      have : Continuous fun l : Line => Matrix.toEuclideanLin Q⁻¹ (gy l 0 - c - (0 : ℝ) • u) := by
        apply (Matrix.toEuclideanLin Q⁻¹).continuous_of_finiteDimensional.comp
        unfold gy gx
        fun_prop
      exact (PiLp.continuous_apply 2 _ 0).comp this
    · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      refine continuous_const.mul ?_
      have : Continuous fun l : Line => Matrix.toEuclideanLin Q⁻¹ (gy l 0 - c - (0 : ℝ) • u) := by
        apply (Matrix.toEuclideanLin Q⁻¹).continuous_of_finiteDimensional.comp
        unfold gy gx
        fun_prop
      exact (PiLp.continuous_apply 2 _ 1).comp this
  exact h.measurable

lemma measurable_frameVelocity (T : ℕ) (u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (frameVelocity T u Q) := by
  have h1 : Continuous fun l : Line => Matrix.toEuclideanLin Q⁻¹ (gv l - u) := by
    apply (Matrix.toEuclideanLin Q⁻¹).continuous_of_finiteDimensional.comp
    unfold gv
    fun_prop
  have h : Continuous (frameVelocity T u Q) := by
    unfold frameVelocity
    exact h1.const_smul (((2 : ℝ) ^ T)⁻¹)
  exact h.measurable

lemma measurable_frameInterceptOn {A₀ : Set Line} (hA₀ : MeasurableSet A₀) (T : ℕ)
    (c u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (frameInterceptOn A₀ T c u Q) := by
  classical
  unfold frameInterceptOn
  exact Measurable.ite hA₀ (measurable_frameIntercept T c u Q) measurable_const

lemma measurable_frameVelocityOn {A₀ : Set Line} (hA₀ : MeasurableSet A₀) (T : ℕ)
    (u : Plane) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (frameVelocityOn A₀ T u Q) := by
  classical
  unfold frameVelocityOn
  exact Measurable.ite hA₀ (measurable_frameVelocity T u Q) measurable_const


end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
