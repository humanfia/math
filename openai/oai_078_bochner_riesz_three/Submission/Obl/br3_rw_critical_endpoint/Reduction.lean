import Mathlib
import ChallengeDeps
import Submission.Obl.br3_eps_global_normalization

namespace Submission.Obl.br3_rw_critical_endpoint

/-!
The sparse-to-general reduction in this tree's split of o077 (x0300/x0327)
used the sampler of x0114. This version imports its accepted frozen statement,
o089, instead of retaining a local copy of the sampling proof. The sparse
critical conclusion is an explicit hypothesis until its geometric proof is
accepted.
-/

theorem endpoint_of_sparse (hSparse : ∀ s α : ℝ, 0 < s → s < 1 → 0 < α → ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (P.card : ℝ) ≤ ρ ^ (-(2 - s) - η) → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (2 - s) * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (m : ℝ) ≤ ρ ^ (-s - η) → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-1 + α) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∀ s α : ℝ, 0 < s → s < 1 → 0 < α → ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (2 - s) * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-1 + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  intro s α hs hs1 hα
  obtain ⟨κ, D₀, c, hκ, hD₀, hc, hcritical⟩ :=
    hSparse
      s (α / 2) hs hs1 (by positivity)
  obtain ⟨η, D, hη, hD, hnormalize⟩ :=
    Submission.br3_eps_global_normalization s (2 - s) κ (α / 2)
      hs (by linarith) (by linarith) (by linarith) hκ (by positivity)
  refine ⟨η, min D D₀, c, hη, lt_min hD hD₀, hc, ?_⟩
  intro ρ hρ hρ₀ P hP hPb hPs hPn m T hm hT
  obtain ⟨Q, n, V, hQ, hQP, hn, hQcap, hncap, hQnc, hV, hratio⟩ :=
    hnormalize ρ hρ (lt_min_iff.mp hρ₀).1 P hP hPb hPs hPn m T hm (by
      intro x hx
      exact ⟨(hT x hx).1, (hT x hx).2.1,
        (hT x hx).2.2.1, (hT x hx).2.2.2.1⟩)
  have hcrit : c * ρ ^ (-1 + α / 2) * (n : ℝ) ≤ ((Q.biUnion V).card : ℝ) := by
    apply hcritical ρ hρ (lt_min_iff.mp hρ₀).2 Q hQ hQcap
      (fun x hx => hPb x (hQP hx))
      (fun x hx y hy hxy => hPs x (hQP hx) y (hQP hy) hxy) hQnc n V hn hncap
    intro x hx
    have hxP := hQP hx
    have hVsub := (hV x hx).1
    exact ⟨(hV x hx).2.1,
      fun l hl => (hT x hxP).2.1 l (hVsub hl),
      fun l hl l' hl' hne => (hT x hxP).2.2.1 l (hVsub hl) l' (hVsub hl') hne,
      (hV x hx).2.2,
      fun l hl => (hT x hxP).2.2.2.2 l (hVsub hl)⟩
  have hpow : ρ ^ (α / 2) * ρ ^ (-1 + α / 2) = ρ ^ (-1 + α) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hchain : (c * ρ ^ (-1 + α) * (m : ℝ)) * (n : ℝ) ≤
      ((P.biUnion T).card : ℝ) * (n : ℝ) := by
    calc
      _ = ρ ^ (α / 2) * (c * ρ ^ (-1 + α / 2) * (n : ℝ)) * (m : ℝ) := by
        rw [← hpow]
        ring
      _ ≤ ρ ^ (α / 2) * ((Q.biUnion V).card : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcrit (Real.rpow_nonneg hρ.le _)) (Nat.cast_nonneg m)
      _ ≤ _ := hratio
  exact le_of_mul_le_mul_right hchain (Nat.cast_pos.mpr hn)

end Submission.Obl.br3_rw_critical_endpoint
