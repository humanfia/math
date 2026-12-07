import Submission.Obl.br3_cutoff_endpoint_decay.EndpointDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/- Adapted from this LOT tree, obligation o007, session x0019, commit 989b580.
   Source: Submission/Obl/br3_endpoint_expansion/PowerCutoff.lean. -/

namespace Submission.Obl.br3_cutoff_endpoint_decay

open MeasureTheory Set
open scoped Interval Topology

/-- The smooth factor in the successive derivatives of `t ^ β * a t`. -/
noncomputable def powerFactor (β : ℝ) (a : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => a
  | k + 1 => fun t => ((β - (k : ℝ) : ℝ) : ℂ) * powerFactor β a k t +
      (t : ℂ) * deriv (powerFactor β a k) t

noncomputable def powerSequence (β : ℝ) (a : ℝ → ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ((t ^ (β - (k : ℝ)) : ℝ) : ℂ) * powerFactor β a k t

lemma contDiff_powerFactor (β : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (powerFactor β a k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    have hd := (contDiff_infty_iff_deriv.mp ih).2
    exact (contDiff_const.mul ih).add (Complex.ofRealCLM.contDiff.mul hd)

lemma hasDerivAt_powerSequence (β : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerSequence β a k) (powerSequence β a (k + 1) t) t := by
  have hr := (Real.hasDerivAt_rpow_const (p := β - (k : ℝ)) (Or.inl ht.ne')).ofReal_comp
  have hd := ((contDiff_powerFactor β ha k).differentiable (by simp) t).hasDerivAt
  have hp : t ^ (β - (k : ℝ)) = t ^ (β - (k : ℝ) - 1) * t := by
    calc
      _ = t ^ ((β - (k : ℝ) - 1) + 1) := by congr 1; ring
      _ = t ^ (β - (k : ℝ) - 1) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
      _ = _ := by rw [Real.rpow_one]
  apply HasDerivAt.congr_deriv (hr.mul hd)
  change _ = _ * _
  dsimp only [powerSequence, powerFactor]
  rw [show β - ((k + 1 : ℕ) : ℝ) = β - (k : ℝ) - 1 by push_cast; ring]
  rw [hp]
  push_cast
  ring

lemma powerSequence_bound (β : ℝ) {a : ℝ → ℂ} (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t → t ≤ 2 →
      ‖powerSequence β a k t‖ ≤ B * t ^ (β - (k : ℝ)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_powerFactor β ha k).continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht ht2
  rw [powerSequence, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  calc
    _ ≤ t ^ (β - (k : ℝ)) * max B 0 :=
      mul_le_mul_of_nonneg_left ((hB t ⟨ht.le, ht2⟩).trans (le_max_left _ _))
        (Real.rpow_nonneg ht.le _)
    _ = _ := mul_comm _ _

lemma powerFactor_zero (β c : ℝ) {a : ℝ → ℂ}
    (hvan : ∀ t : ℝ, c < t → a t = 0) (k : ℕ) :
    ∀ t : ℝ, c < t → powerFactor β a k t = 0 := by
  induction k with
  | zero => exact hvan
  | succ k ih =>
    intro t ht
    have heq : powerFactor β a k =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) (fun x hx => ih x hx)
    have hd : deriv (powerFactor β a k) t = 0 := by
      rw [heq.deriv_eq]
      simp
    simp [powerFactor, ih t ht, hd]

theorem power_cutoff_integral_bound (β : ℝ) (hβ : 0 ≤ β) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hvan : ∀ t : ℝ, (3 / 2 : ℝ) < t → a t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ q : ℂ, q.re = 0 → R ≤ ‖q‖ →
      ‖∫ t in (0 : ℝ)..2, ((t ^ β : ℝ) : ℂ) * a t * Complex.exp (q * (t : ℂ))‖ ≤
        C * R ^ (-β - 1) := by
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ q : ℂ, q.re = 0 → R ≤ ‖q‖ →
      ‖∫ t in (0 : ℝ)..2, powerSequence β a 0 t * Complex.exp (q * (t : ℂ))‖ ≤
        C * R ^ (-β - 1) by
    simpa [powerSequence, powerFactor] using h
  apply endpoint_integral_bound β (powerSequence β a) (by linarith)
  · change ContinuousOn (fun t : ℝ => ((t ^ (β - ((0 : ℕ) : ℝ)) : ℝ) : ℂ) * a t) (Icc 0 2)
    simp only [Nat.cast_zero, sub_zero]
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hβ)).continuousOn
    · exact ha.continuous.continuousOn
  · exact fun k t ht _ => hasDerivAt_powerSequence β ha k ht
  · intro k
    simp [powerSequence, powerFactor_zero β (3 / 2) hvan k 2 (by norm_num)]
  · exact powerSequence_bound β ha

end Submission.Obl.br3_cutoff_endpoint_decay
