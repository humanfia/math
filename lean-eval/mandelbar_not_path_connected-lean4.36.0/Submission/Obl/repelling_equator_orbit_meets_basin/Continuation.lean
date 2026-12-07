import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

open Complex Set Filter Topology Function

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- A unit translation equation iterated inside a left half-plane. -/
lemma iterate_translate {F ψ : ℂ → ℂ} {B : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < B → F (ψ ξ) = ψ (ξ + 1))
    (n : ℕ) (ξ : ℂ) (hξ : ξ.re + n < B) :
    F^[n] (ψ ξ) = ψ (ξ + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ξ.re + n < B := by push_cast at hξ; linarith
    rw [iterate_succ_apply', ih hn, he]
    · congr 1
      push_cast
      ring
    · simpa only [add_re, natCast_re] using hn

lemma exists_translate_left (B : ℝ) (ξ : ℂ) :
    ∃ n : ℕ, (ξ - n).re < B := by
  obtain ⟨n, hn⟩ := exists_nat_gt (ξ.re - B)
  refine ⟨n, ?_⟩
  simp only [sub_re, natCast_re]
  linarith

/-- Continue a parametrization forward along the dynamics. -/
noncomputable def continuation (F ψ : ℂ → ℂ) (B : ℝ) (ξ : ℂ) : ℂ :=
  let n := (exists_translate_left B ξ).choose
  F^[n] (ψ (ξ - n))

lemma continuation_eq {F ψ : ℂ → ℂ} {B : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < B → F (ψ ξ) = ψ (ξ + 1))
    {ξ : ℂ} {n : ℕ} (hn : (ξ - n).re < B) :
    continuation F ψ B ξ = F^[n] (ψ (ξ - n)) := by
  let m := (exists_translate_left B ξ).choose
  have hm : (ξ - m).re < B := (exists_translate_left B ξ).choose_spec
  have hmn : F^[n] (ψ (ξ - (m + n))) = ψ (ξ - m) := by
    convert iterate_translate he n (ξ - (m + n)) ?_ using 1 <;>
      simp only [sub_re, add_re, natCast_re] at *
    · congr 1; ring
    · linarith
  have hnm : F^[m] (ψ (ξ - (m + n))) = ψ (ξ - n) := by
    convert iterate_translate he m (ξ - (m + n)) ?_ using 1 <;>
      simp only [sub_re, add_re, natCast_re] at *
    · congr 1; ring
    · linarith
  change F^[m] (ψ (ξ - m)) = F^[n] (ψ (ξ - n))
  rw [← hmn, ← hnm, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm m n]

lemma continuation_of_left {F ψ : ℂ → ℂ} {B : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < B → F (ψ ξ) = ψ (ξ + 1))
    {ξ : ℂ} (hξ : ξ.re < B) : continuation F ψ B ξ = ψ ξ := by
  simpa using continuation_eq he (n := 0) (ξ := ξ) (by simpa using hξ)

lemma continuation_step {F ψ : ℂ → ℂ} {B : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < B → F (ψ ξ) = ψ (ξ + 1)) (ξ : ℂ) :
    continuation F ψ B (ξ + 1) = F (continuation F ψ B ξ) := by
  obtain ⟨n, hn⟩ := exists_translate_left B ξ
  have hn' : (ξ + 1 - (n + 1 : ℕ)).re < B := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] using hn
  rw [continuation_eq he hn', continuation_eq he hn, iterate_succ_apply']
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]

lemma continuation_differentiable {F ψ : ℂ → ℂ} {B : ℝ}
    (hF : Differentiable ℂ F) (hψ : DifferentiableOn ℂ ψ {ξ : ℂ | ξ.re < B})
    (he : ∀ ξ : ℂ, ξ.re < B → F (ψ ξ) = ψ (ξ + 1)) :
    Differentiable ℂ (continuation F ψ B) := by
  intro ξ
  obtain ⟨n, hn⟩ := exists_translate_left B ξ
  have hψn : DifferentiableAt ℂ ψ (ξ - n) :=
    hψ.differentiableAt ((isOpen_lt continuous_re continuous_const).mem_nhds hn)
  have hd : DifferentiableAt ℂ (fun w : ℂ => F^[n] (ψ (w - n))) ξ :=
    ((hF.iterate n) _).comp ξ (hψn.comp ξ (differentiableAt_id.sub_const _))
  apply hd.congr_of_eventuallyEq
  have hl : ∀ᶠ w : ℂ in 𝓝 ξ, (w - n).re < B :=
    (isOpen_lt (continuous_re.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds hn
  filter_upwards [hl] with w hw
  exact continuation_eq he hw

/-- Every point of the continued real curve comes from an arbitrarily leftward parameter. -/
lemma continuation_real_representation {F ψ : ℂ → ℂ} {B : ℝ}
    (he : ∀ ξ : ℂ, ξ.re < B → F (ψ ξ) = ψ (ξ + 1))
    (t A : ℝ) : ∃ x : ℝ, x < A ∧ x < B ∧ ∃ n : ℕ,
      continuation F ψ B t = F^[n] (ψ (x : ℂ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t - min A B)
  have hx : t - n < min A B := by linarith
  refine ⟨t - n, hx.trans_le (min_le_left _ _), hx.trans_le (min_le_right _ _), n, ?_⟩
  convert continuation_eq he (ξ := (t : ℂ)) (n := n) ?_ using 1
  · simp only [ofReal_sub, ofReal_natCast]
  · simp only [sub_re, ofReal_re, natCast_re]
    exact hx.trans_le (min_le_right _ _)

end Submission.Obl.repelling_equator_orbit_meets_basin
