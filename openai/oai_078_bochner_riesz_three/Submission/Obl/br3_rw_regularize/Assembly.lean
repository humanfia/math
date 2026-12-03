import Submission.Obl.br3_rw_regularize.Grid

namespace Submission.Obl.br3_rw_regularize

theorem retention_real {a b K : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hK : r * (K : ℝ) ≤ 1) (h : a ≤ K * b) : r * (a : ℝ) ≤ (b : ℝ) := by
  have hab : (a : ℝ) ≤ (K : ℝ) * (b : ℝ) := by exact_mod_cast h
  calc
    r * (a : ℝ) ≤ r * ((K : ℝ) * (b : ℝ)) := mul_le_mul_of_nonneg_left hab hr
    _ = (r * (K : ℝ)) * (b : ℝ) := by ring
    _ ≤ 1 * (b : ℝ) := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg b)
    _ = (b : ℝ) := one_mul _

theorem regularize_at_scale (ε ρ : ℝ) (N n : ℕ) (hρ : 0 < ρ)
    (hscale : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hloss : ρ ^ ε * ((9 : ℝ) * (2 * ((2 * N + 1 : ℕ) : ℝ) ^ 2) ^ n) ≤ 1)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hPnon : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧
      (∀ y ∈ P, (T x).card ≤ 2 * (T y).card) ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')) :
    ∃ (Q : Finset Plane) (U : Plane → Finset Plane) (m : ℕ),
      Q ⊆ P ∧ Q.Nonempty ∧ ρ ^ ε * (P.card : ℝ) ≤ Q.card ∧ 0 < m ∧
      (∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m ∧ ρ ^ ε * ((T x).card : ℝ) ≤ m) ∧
      (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
        (Q.filter (fun z => blockGrid N k z = blockGrid N k x)).card =
          (Q.filter (fun z => blockGrid N k z = blockGrid N k y)).card) ∧
      (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ U x, ∀ l' ∈ U y,
        ((U x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
          ((U y).filter (fun z => blockGrid N k z = blockGrid N k l')).card) := by
  classical
  have hPT := blockGrid_tree_conditions N n ρ hρ hscale P hPbox hPsep
  have hTT : ∀ x ∈ P, TreeConditions (2 * N) n 9 (blockGrid N) (T x) := by
    intro x hx
    exact blockGrid_tree_conditions N n ρ hρ hscale (T x)
      (hT x hx).2.2.1 (hT x hx).2.2.2
  obtain ⟨Q, U, m, hQP, hQnon, hQret, hm, hU, hQreg, hUreg⟩ :=
    simultaneous_tree (2 * N) n 9 (blockGrid N) P T hPnon hPT
      (fun x hx => (hT x hx).1) hTT
  have hK : ρ ^ ε * ((9 * (2 * (2 * N + 1) ^ 2) ^ n : ℕ) : ℝ) ≤ 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hloss
  have hr : 0 ≤ ρ ^ ε := Real.rpow_nonneg hρ.le ε
  refine ⟨Q, U, m, hQP, hQnon, retention_real hr hK hQret, hm, ?_, hQreg, hUreg⟩
  intro x hx
  exact ⟨(hU x hx).1, (hU x hx).2.1, retention_real hr hK (hU x hx).2.2⟩

end Submission.Obl.br3_rw_regularize
