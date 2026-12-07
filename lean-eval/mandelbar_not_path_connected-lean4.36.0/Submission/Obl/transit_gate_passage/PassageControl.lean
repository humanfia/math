import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.OrbitErrors

/-!
# A local criterion for finite passage

A channel with positive coordinate speed, bounded spatial width, and error
controlled by spatial progress gives a finite landing and a uniform bound on
every translation error, including two further iterates.
-/

open Function Complex

namespace Submission.Obl.transit_gate_passage

/-- Local conditions on a channel. No iterate or landing time occurs in these hypotheses. -/
structure PassageControl (F χ : ℂ → ℂ) (w : ℂ) (T budget : ℝ) where
  channel : Set ℂ
  position : ℂ → ℝ
  lower : ℝ
  upper : ℝ
  C : ℝ
  C_nonneg : 0 ≤ C
  budget_bound : C * (upper - lower) ≤ budget
  start_mem : w ∈ channel
  start_re : (χ w).re < T
  position_lower : ∀ v ∈ channel, lower ≤ position v
  position_upper : ∀ v ∈ channel, position v ≤ upper
  step : ∀ v ∈ channel, (χ v).re < T + 4 →
    F v ∈ channel ∧ ‖χ (F v) - χ v - 1‖ ≤ 1 / 4 ∧
      ‖χ (F v) - χ v - 1‖ ≤ C * (position (F v) - position v)

private theorem step_re_bounds {a b : ℂ} (h : ‖b - a - 1‖ ≤ 1 / 4) :
    a.re + 3 / 4 ≤ b.re ∧ b.re ≤ a.re + 5 / 4 := by
  have hi := (Complex.abs_re_le_norm (b - a - 1)).trans h
  simp only [Complex.sub_re, Complex.one_re] at hi
  rcases abs_le.mp hi with ⟨hl, hu⟩
  constructor <;> linarith

/-- Passage through a controlled channel with two steps beyond the first landing. -/
theorem PassageControl.passage {F χ : ℂ → ℂ} {w : ℂ} {T budget : ℝ}
    (h : PassageControl F χ w T budget) :
    ∃ N : ℕ, 0 < N ∧ T ≤ (χ (F^[N] w)).re ∧ (χ (F^[N] w)).re < T + 5 / 4 ∧
      (∀ n ≤ N + 2, F^[n] w ∈ h.channel) ∧
      ∀ n ≤ N + 2, ‖χ (F^[n] w) - (χ w + (n : ℂ))‖ ≤ budget := by
  have hmem : ∀ n : ℕ, (∀ k < n, (χ (F^[k] w)).re < T) → F^[n] w ∈ h.channel := by
    intro n
    induction n with
    | zero => intro _; simpa using h.start_mem
    | succ n ih =>
      intro hn
      have hi := ih (fun k hk => hn k (by omega))
      have hre := hn n (by omega)
      simpa only [iterate_succ_apply'] using (h.step _ hi (by linarith)).1
  obtain ⟨N, hN0, hNlo, hNhi, hbefore⟩ :=
    exists_first_crossing (x := fun n => (χ (F^[n] w)).re) (h := 3 / 4) (B := 5 / 4)
      (by norm_num) (by simpa using h.start_re) (fun n hn => by
        have hi := hmem n (fun k hk => hn k hk.le)
        have hn' := hn n le_rfl
        have hs := step_re_bounds (h.step _ hi (by linarith)).2.1
        simpa only [iterate_succ_apply'] using hs)
  have hNm : F^[N] w ∈ h.channel := hmem N hbefore
  have hNstep := h.step _ hNm (by linarith : (χ (F^[N] w)).re < T + 4)
  have hN1m : F^[N + 1] w ∈ h.channel := by
    simpa only [iterate_succ_apply'] using hNstep.1
  have hN1hi : (χ (F^[N + 1] w)).re < T + 5 / 2 := by
    have hb := (step_re_bounds hNstep.2.1).2
    rw [iterate_succ_apply']
    linarith
  have hN1step := h.step _ hN1m (by linarith : (χ (F^[N + 1] w)).re < T + 4)
  have hN2m : F^[N + 2] w ∈ h.channel := by
    simpa only [show N + 2 = (N + 1) + 1 by omega, iterate_succ_apply'] using hN1step.1
  have hprefix : ∀ n ≤ N + 2, F^[n] w ∈ h.channel := by
    intro n hn
    rcases lt_trichotomy n N with hlt | heq | hgt
    · exact hmem n (fun k hk => hbefore k (hk.trans hlt))
    · simpa only [heq] using hNm
    · have heq : n = N + 1 ∨ n = N + 2 := by omega
      rcases heq with rfl | rfl
      · exact hN1m
      · exact hN2m
  have hrestr : ∀ n < N + 2, (χ (F^[n] w)).re < T + 4 := by
    intro n hn
    by_cases hlt : n < N
    · have := hbefore n hlt
      linarith
    · have heq : n = N ∨ n = N + 1 := by omega
      rcases heq with rfl | rfl <;> linarith
  refine ⟨N, hN0, hNlo, hNhi, hprefix, ?_⟩
  intro n hn
  have he := norm_translation_error_le_spatial_progress
    (Z := fun k => χ (F^[k] w)) (x := fun k => h.position (F^[k] w))
    (N := n) (C := h.C) (fun k hk => by
      have hk' : k < N + 2 := hk.trans_le hn
      have hs := (h.step _ (hprefix k hk'.le) (hrestr k hk')).2.2
      simpa only [iterate_succ_apply'] using hs)
  simp only [iterate_zero, id_eq] at he
  apply he.trans
  apply le_trans _ h.budget_bound
  apply mul_le_mul_of_nonneg_left _ h.C_nonneg
  exact sub_le_sub (h.position_upper _ (hprefix n hn)) (h.position_lower _ h.start_mem)

end Submission.Obl.transit_gate_passage
