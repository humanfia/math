import Mathlib
import ChallengeDeps

/-! # A sup estimate by a mixed derivative on a grid

Iterate the one-dimensional fundamental theorem of calculus once in
each coordinate. The resulting integral has dimension-independent
constant one, at a cost of one derivative per coordinate.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordSobolev.Angular
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev basisDir (i : ι) : E ι := axis i

def part (i : ι) (f : E ι → ℝ) (x : E ι) := fderiv ℝ f x (basisDir i)

def mixed : List ι → (E ι → ℝ) → E ι → ℝ
  | [], f => f
  | i :: l, f => mixed l (part i f)

variable {f : E ι → ℝ}

theorem part_smooth (hf : ContDiff ℝ ∞ f) (i : ι) : ContDiff ℝ ∞ (part i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [Fintype ι] in
theorem part_support (hs : HasCompactSupport f) (i : ι) : HasCompactSupport (part i f) :=
  (hs.fderiv ℝ).comp_left (g := fun L : E ι →L[ℝ] ℝ => L (basisDir i)) rfl

theorem mixed_smooth (hf : ContDiff ℝ ∞ f) (l : List ι) : ContDiff ℝ ∞ (mixed l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (part_smooth hf i)

omit [Fintype ι] in
theorem mixed_support (hs : HasCompactSupport f) (l : List ι) : HasCompactSupport (mixed l f) := by
  induction l generalizing f with
  | nil => exact hs
  | cons i l ih => exact ih (part_support hs i)

theorem grid_line (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (i : ι) (x : E ι) :
    ‖f x‖ₑ ≤ ∫⁻ t : ℝ, ‖part i f (Function.update x i t)‖ₑ := by
  have hc : ContDiff ℝ 1 (f ∘ Function.update x i) :=
    (hf.of_le (by simp)).comp (contDiff_update 1 x i)
  have hk := hs.comp_isClosedEmbedding (isClosedEmbedding_update x i)
  have h := HasCompactSupport.eNorm_le_lintegral_Ici_deriv hc hk (x i)
  simp only [Function.comp_apply, Function.update_eq_self] at h
  refine h.trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  apply lintegral_mono
  intro t
  dsimp only
  rw [fderiv_comp_deriv t (hf.differentiable (by simp) _)
    (hasDerivAt_update x i t).differentiableAt, deriv_update]
  exact le_rfl

theorem grid_aux (s : Finset ι) :
    ∃ L : List ι, L.length = s.card ∧
      ∀ f : E ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ x,
        ‖f x‖ₑ ≤ lmarginal (fun _ : ι => (volume : Measure ℝ)) s
          (fun y => ‖mixed L f y‖ₑ) x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],rfl,fun f _ _ x => by rw [lmarginal_empty]; exact le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨L,hL,h⟩ := ih
    refine ⟨i :: L,by simp [hL,hi],?_⟩
    intro f hf hs x
    rw [lmarginal_insert _ ((mixed_smooth hf _).continuous.eNorm.measurable) hi]
    refine (grid_line hf hs i x).trans (lintegral_mono fun t => ?_)
    exact h _ (part_smooth hf i) (part_support hs i) _

/-- The same ordered list works for all compactly supported test functions. -/
theorem grid_estimate (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ L : List ι, L.length = Fintype.card ι ∧
      ∀ f : E ι → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ x,
        |f x| ≤ ∫ y, |mixed L f y| := by
  obtain ⟨L,hL,h⟩ := grid_aux (Finset.univ : Finset ι)
  refine ⟨L,hL,?_⟩
  intro f hf hs x
  have ht := h f hf hs x
  rw [lmarginal_univ,← volume_pi] at ht
  have hi : Integrable (mixed L f) :=
    (mixed_smooth hf L).continuous.integrable_of_hasCompactSupport (mixed_support hs L)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi] at ht
  have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at hk
  simpa [Real.norm_eq_abs] using hk

end Submission.Lib.CliffordSobolev.Angular
