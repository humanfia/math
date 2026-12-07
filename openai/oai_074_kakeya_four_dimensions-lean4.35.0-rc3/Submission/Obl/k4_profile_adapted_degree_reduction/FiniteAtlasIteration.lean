import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Finite clipped progress permits ANY final exit at every stage,
including a quadratic atlas reached before the terminal beta. -/
theorem finite_stage_progress {Stage : ℕ → Type*}
    (Good : (n : ℕ) → Stage n → Prop) (beta : (n : ℕ) → Stage n → ℝ)
    (Exit : Prop) {target increment : ℝ} (htarget : 0 ≤ target) (hinc : 0 < increment)
    (count : ℕ) (hcount : target ≤ (count : ℝ)*increment)
    (hterminal : ∀ n, n ≤ count → ∀ x, Good n x → target ≤ beta n x → Exit)
    (hstep : ∀ n, n < count → ∀ x, Good n x → beta n x < target →
      Exit ∨ ∃ y, Good (n+1) y ∧ min target (beta n x+increment) ≤ beta (n+1) y)
    (initial : Stage 0) (hgood : Good 0 initial) (hzero : 0 ≤ beta 0 initial) : Exit := by
  classical
  by_contra hnot
  have hchain : ∀ n, n ≤ count → ∃ x, Good n x ∧ min target ((n : ℝ)*increment) ≤ beta n x := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ⟨initial,hgood,by simpa only [Nat.cast_zero,zero_mul,min_eq_right htarget] using hzero⟩
    | succ n ih =>
        intro hn
        obtain ⟨x,hx,hbeta⟩ := ih (by omega)
        have hless : beta n x < target := lt_of_not_ge (fun h => hnot (hterminal n (by omega) x hx h))
        have hnprogress : (n : ℝ)*increment ≤ beta n x := by
          by_cases ht : target ≤ (n : ℝ)*increment
          · rw [min_eq_left ht] at hbeta
            exact False.elim ((not_le_of_gt hless) hbeta)
          · simpa only [min_eq_right (le_of_not_ge ht)] using hbeta
        rcases hstep n (by omega) x hx hless with he | ⟨y,hy,hincrease⟩
        · exact False.elim (hnot he)
        · refine ⟨y,hy,le_trans ?_ hincrease⟩
          apply min_le_min le_rfl
          push_cast
          linarith
  obtain ⟨x,hx,hbeta⟩ := hchain count le_rfl
  rw [min_eq_left hcount] at hbeta
  exact hnot (hterminal count le_rfl x hx hbeta)

/-- Apply finite clipped progress to literal original atlases with
PREASSIGNED stage formats and stage slacks. The final exit can include
wi, cd, or the literal q2 atlas at any intermediate stage. -/
theorem finite_original_atlas_iteration
    {Nk L : ℝ} {W C m q : ℕ} {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Ln}
    {E H : Fin W → Set Ev} {B : Fin W → ℝ} {s r nw : ℕ → ℝ} {T : ℕ → ℕ}
    {gain κ e increment : ℝ} {Mf Df : ℕ → ℕ} {α : ℕ → ℝ}
    {lev j : Fin C → ℕ} {γ : Fin C → Fin W} {R : Fin C → Po}
    {A : Fin C → Set Ln} {F : Fin C → Set Ev} (Exit : Prop)
    (hgain : 0 ≤ gain) (hinc : 0 < increment) (count : ℕ) (hcount : gain ≤ (count : ℝ)*increment)
    (hterminal : ∀ n, n ≤ count → ∀ d : AtlasData W C,
      d.Valid Nk L W ω ν E B m s r T nw gain κ (Mf n) (Df n) q (α n) e C lev γ j R A F H →
      gain ≤ d.β → Exit)
    (hstep : ∀ n, n < count → ∀ d : AtlasData W C,
      d.Valid Nk L W ω ν E B m s r T nw gain κ (Mf n) (Df n) q (α n) e C lev γ j R A F H →
      d.β < gain → Exit ∨ ∃ d' : AtlasData W C,
        d'.Valid Nk L W ω ν E B m s r T nw gain κ (Mf (n+1)) (Df (n+1)) q (α (n+1)) e C lev γ j R A F H ∧
          min gain (d.β+increment) ≤ d'.β)
    (initial : AtlasData W C)
    (hi : initial.Valid Nk L W ω ν E B m s r T nw gain κ (Mf 0) (Df 0) q (α 0) e C lev γ j R A F H) : Exit :=
  finite_stage_progress (Stage := fun _ => AtlasData W C)
    (fun n d => d.Valid Nk L W ω ν E B m s r T nw gain κ (Mf n) (Df n) q (α n) e C lev γ j R A F H)
    (fun _ d => d.β) Exit hgain hinc count hcount hterminal hstep initial hi hi.2.2.2.1.le

end Submission.Obl.k4_profile_adapted_degree_reduction
