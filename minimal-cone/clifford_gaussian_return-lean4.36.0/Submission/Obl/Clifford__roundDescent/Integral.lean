import Submission.Lib.CliffordElliptic.Jets
import Submission.Lib.CliffordRound

/-! Uniform estimates for parameter integrals over the unit interval. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Submission.Lib.CliffordElliptic
namespace Submission.Obl.Clifford__roundDescent

variable {I A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set A} {n : ℕ}

def avgInt (f : A × ℝ → F) (x : A) := ∫ t in (0 : ℝ)..1, f (x,t)

theorem avgInt_smooth {f : A × ℝ → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (avgInt f) := by
  unfold avgInt
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact ContDiff.parametric_integral (f := fun x t => f (x,t)) isCompact_Icc
    Ioc_subset_Icc_self (measure_Ioc_lt_top.ne) hf

def onFirst (f : A × ℝ → F) (p : A × ℝ) : A →L[ℝ] F :=
  (fderiv ℝ f p).comp (.inl ℝ A ℝ)

theorem avgInt_deriv {f : A × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (avgInt f) = avgInt (onFirst f) := by
  funext x
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := 0) (b := 1) (f := fun x t => f (x,t)) (univ_mem (f := 𝓝 x))
    (hf.of_le (by simp)).contDiffOn
  rw [show fderiv ℝ (avgInt f) x = _ from h.fderiv]
  unfold avgInt
  congr 1
  funext t
  exact ((hf.differentiable (by simp) (x,t)).hasFDerivAt.comp
    (f := fun y => (y,t)) x (hasFDerivAt_prodMk_left x t)).fderiv

theorem avgInt_bound (j : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : I → A × ℝ → V},
      (∀ i, ContDiff ℝ ∞ (f i)) → UJ (K ×ˢ Icc (0 : ℝ) 1) j f →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (avgInt (f i)) x‖ ≤ C := by
  induction j with
  | zero =>
    intro V _ _ f hf h
    obtain ⟨C,hC,hb⟩ := h.bound 0 le_rfl
    refine ⟨C,hC,fun i x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero,avgInt]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one]
    exact fun t ht => by simpa using hb i (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩
  | succ j ih =>
    intro V _ _ f hf h
    have hd : UJ (K ×ˢ Icc (0 : ℝ) 1) j (fun i => onFirst (f i)) :=
      (h.diff le_rfl).linear ((ContinuousLinearMap.inl ℝ A ℝ).precomp V)
    have hs (i) : ContDiff ℝ ∞ (onFirst (f i)) :=
      ((hf i).fderiv_right (by simp)).clm_comp contDiff_const
    obtain ⟨C,hC,hb⟩ := ih hs hd
    refine ⟨C,hC,fun i x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,avgInt_deriv (hf i)]
    exact hb i x hx

theorem avgInt_uj {f : I → A × ℝ → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : UJ (K ×ˢ Icc (0 : ℝ) 1) n f) : UJ K n (fun i => avgInt (f i)) := by
  refine ⟨fun i _ _ => (avgInt_smooth (hf i)).contDiffAt, fun j hj => ?_⟩
  simpa using avgInt_bound j hf (h.mono hj)

end Submission.Obl.Clifford__roundDescent
