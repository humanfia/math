import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Extension
import Submission.Obl.gate_critical_phase_sweep.Basic

open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The analytic and functional-equation part of the given repelling chart. -/
structure RepellingData (c : ℂ) (ψ : ℂ → ℂ) (R : ℝ) : Prop where
  diff : DifferentiableOn ℂ ψ {w | w.re < -R}
  inj : InjOn ψ {w | w.re < -R}
  half : ∀ w : ℂ, w.re < -R - 1 →
    (Tantibar c)^[5] (ψ w) = ψ (conj w + 1 / 2)

/-- The holomorphic extension of a repelling coordinate by forward iteration. -/
noncomputable def repellingExtension (c : ℂ) (ψ : ℂ → ℂ) (R : ℝ) : ℂ → ℂ :=
  entireExtension (gate_critical_phase_sweep.F c) ψ (-R - 1)

lemma RepellingData.shift {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) :
    ∀ w ∈ leftDomain (-R - 1) 0,
      gate_critical_phase_sweep.F c (ψ w) = ψ (w + 1) := by
  simpa only [leftDomain, mem_ofPred_eq, Nat.cast_zero, add_zero] using
    gate_critical_phase_sweep.repelling_step h.diff h.half

lemma RepellingData.extension_eq_stage {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {n : ℕ} {w : ℂ}
    (hw : w.re < -R - 1 + n) :
    repellingExtension c ψ R w = (Tantibar c)^[10 * n] (ψ (w - (n : ℂ))) := by
  change entireExtension _ _ _ _ = _
  rw [entireExtension_eq_stage h.shift hw]
  exact gate_critical_phase_sweep.F_iterate c (ψ (w - (n : ℂ))) n

lemma RepellingData.extension_eq {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ} (hw : w.re < -R) :
    repellingExtension c ψ R w = ψ w := by
  obtain ⟨n, hn⟩ := exists_mem_leftDomain (-R - 1) w
  rw [h.extension_eq_stage hn]
  have he := gate_critical_phase_sweep.repelling_iterate
    (gate_critical_phase_sweep.repelling_step h.diff h.half)
    (w - (n : ℂ)) n (by simpa only [sub_add_cancel] using hw)
  simpa only [gate_critical_phase_sweep.F_iterate, sub_add_cancel] using he

lemma RepellingData.extension_differentiable {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) : Differentiable ℂ (repellingExtension c ψ R) := by
  apply entireExtension_differentiable (gate_critical_phase_sweep.differentiable_F c)
    (h.diff.mono ?_) h.shift
  intro w hw
  simp only [leftDomain, mem_ofPred_eq, Nat.cast_zero, add_zero] at hw ⊢
  linarith

lemma RepellingData.extension_add_one {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) :
    repellingExtension c ψ R (w + 1) = (Tantibar c)^[10] (repellingExtension c ψ R w) :=
  entireExtension_shift h.shift w

lemma RepellingData.extension_add_nat {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) (n : ℕ) :
    repellingExtension c ψ R (w + (n : ℂ)) =
      (Tantibar c)^[10 * n] (repellingExtension c ψ R w) := by
  exact (entireExtension_add_nat h.shift w n).trans
    (gate_critical_phase_sweep.F_iterate c _ n)

lemma RepellingData.extension_half {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) :
    repellingExtension c ψ R (conj w + 1 / 2) =
      (Tantibar c)^[5] (repellingExtension c ψ R w) := by
  obtain ⟨n, hn⟩ := exists_mem_leftDomain (-R - 1) (conj w + 1 / 2)
  have hw : w.re < -R - 1 + n := by
    change (conj w + 1 / 2).re < -R - 1 + n at hn
    simp only [Complex.add_re, Complex.conj_re, Complex.div_ofNat_re,
      Complex.one_re] at hn
    linarith
  have hm : (w - (n : ℂ)).re < -R - 1 := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have he : conj (w - (n : ℂ)) + 1 / 2 = conj w + 1 / 2 - (n : ℂ) := by
    simp only [map_sub, map_natCast]
    ring
  have hn' : (conj w + 1 / 2).re < -R - 1 + n := hn
  rw [h.extension_eq_stage hn', h.extension_eq_stage hw, ← he, ← h.half _ hm,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

lemma RepellingData.extension_not_constant {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (v : ℂ) : repellingExtension c ψ R ≠ Function.const ℂ v := by
  intro hc
  have h₁ : (((-R - 1 : ℝ) : ℂ)).re < -R := by simp only [Complex.ofReal_re]; linarith
  have h₂ : (((-R - 2 : ℝ) : ℂ)).re < -R := by simp only [Complex.ofReal_re]; linarith
  have he : ψ ((-R - 1 : ℝ) : ℂ) = ψ ((-R - 2 : ℝ) : ℂ) := by
    rw [← h.extension_eq h₁, ← h.extension_eq h₂, hc]
    rfl
  have hr := congrArg Complex.re (h.inj h₁ h₂ he)
  simp only [Complex.ofReal_re] at hr
  linarith

end Submission.Obl.root_characteristic_loop_common_access
