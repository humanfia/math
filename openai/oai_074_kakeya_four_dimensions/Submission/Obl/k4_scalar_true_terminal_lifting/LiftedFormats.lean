import Submission.Obl.k4_scalar_true_terminal_lifting.Poly
import Submission.Obl.k4_scalar_true_terminal_lifting.Theta

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Set MvPolynomial
open k4_scalar_linear_critical_extremizers.Split

theorem assignment_pullback_format
    (θ : (ℕ × (Fin 5 → ℝ)) → (ℕ × (Fin 5 → ℝ)))
    (Q : Fin 5 → MvPolynomial (Fin 5) ℝ) (hQ : ∀ e, (Q e).totalDegree ≤ 2)
    (hidx : ∀ l, (θ l).1 = l.1)
    (hcoef : ∀ l e, (θ l).2 e = eval l.2 (Q e))
    {A₀ A₁ : Set (ℕ × (Fin 5 → ℝ))} {R₀ R₁ : ℝ} {D₀ D₁ : ℕ}
    (hR₁ : 1 ≤ R₁) (hA₀ : ∀ z, Format 5 R₀ D₀ {a | (z, a) ∈ A₀})
    (hA₁ : ∀ z, Format 5 R₁ D₁ {a | (z, a) ∈ A₁}) (z : ℕ) :
    Format 5 (R₀ + R₁) (max D₀ (D₁ * 2)) {a | (z, a) ∈ A₀ ∩ θ ⁻¹' A₁} := by
  have hθ (a : Fin 5 → ℝ) : θ (z, a) = (z, fun e => eval a (Q e)) :=
    Prod.ext (hidx _) (funext (hcoef _))
  have hpre : Format 5 R₁ (D₁ * 2) {a | θ (z, a) ∈ A₁} := by
    apply Format.congr (Format.preimage (hA₁ z) hR₁ Q hQ)
    ext a
    change (z, fun e => eval a (Q e)) ∈ A₁ ↔ θ (z, a) ∈ A₁
    rw [hθ]
  have hinter := Format.inter (Format.mono (hA₀ z) le_rfl (le_max_left _ _))
    (Format.mono hpre le_rfl (le_max_right _ _))
  exact Format.congr hinter (by ext a; rfl)

theorem selection_pullback_format
    (θ : (ℕ × (Fin 5 → ℝ)) → (ℕ × (Fin 5 → ℝ))) (t₀ dt : ℝ)
    (Ψ : Fin 6 → MvPolynomial (Fin 6) ℝ) (hΨ : ∀ e, (Ψ e).totalDegree ≤ 2)
    (hidx : ∀ l, (θ l).1 = l.1)
    (hcoord : ∀ (z : ℕ) (a : Fin 6 → ℝ),
      (fun e : Fin 5 => eval a (Ψ e.castSucc)) = (θ (z, fun e => a e.castSucc)).2 ∧
        eval a (Ψ 5) = (a 5 - t₀) / dt)
    {C₀ C₁ : Set ((ℕ × (Fin 5 → ℝ)) × ℝ)} {R₀ R₁ : ℝ} {D₀ D₁ : ℕ}
    (hR₁ : 1 ≤ R₁)
    (hC₀ : ∀ z, Format 6 R₀ D₀ {a | ((z, fun e => a e.castSucc), a 5) ∈ C₀})
    (hC₁ : ∀ z, Format 6 R₁ D₁ {a | ((z, fun e => a e.castSucc), a 5) ∈ C₁})
    (z : ℕ) :
    Format 6 (R₀ + R₁) (max D₀ (D₁ * 2))
      {a | ((z, fun e => a e.castSucc), a 5) ∈ C₀ ∩
        (fun q => (θ q.1, (q.2 - t₀) / dt)) ⁻¹' C₁} := by
  have hstate (a : Fin 6 → ℝ) :
      ((z, fun e : Fin 5 => eval a (Ψ e.castSucc)), eval a (Ψ 5)) =
        (θ (z, fun e => a e.castSucc), (a 5 - t₀) / dt) :=
    Prod.ext (Prod.ext (hidx (z, fun e : Fin 5 => a e.castSucc)).symm
      (hcoord z a).1) (hcoord z a).2
  have hpre : Format 6 R₁ (D₁ * 2)
      {a : Fin 6 → ℝ | (θ (z, fun e => a e.castSucc), (a 5 - t₀) / dt) ∈ C₁} := by
    apply Format.congr (Format.preimage (hC₁ z) hR₁ Ψ hΨ)
    ext a
    change ((z, fun e : Fin 5 => eval a (Ψ e.castSucc)), eval a (Ψ 5)) ∈ C₁ ↔ _
    rw [hstate]
    rfl
  have hinter := Format.inter (Format.mono (hC₀ z) le_rfl (le_max_left _ _))
    (Format.mono hpre le_rfl (le_max_right _ _))
  exact Format.congr hinter (by ext a; rfl)

/-- The literal normalization identities give the required polynomial maps
for both trajectory and selected-incidence format pullback. -/
theorem normalization_pullback_formats
    (θ : (ℕ × (Fin 5 → ℝ)) → (ℕ × (Fin 5 → ℝ)))
    (t₀ dt u v J s : ℝ) (P : MvPolynomial (Fin 2) ℝ)
    (hdt : dt ≠ 0) (hP : P.totalDegree ≤ 2) (hidx : ∀ l, (θ l).1 = l.1)
    (hy : ∀ l t, y (θ l) ((t - t₀) / dt) = (y l t - u - t * v) / J)
    (hx : ∀ l t, x (θ l) ((t - t₀) / dt) = (x l t - eval ![t, y l t] P) / s)
    {A₀ A₁ : Set (ℕ × (Fin 5 → ℝ))}
    {C₀ C₁ : Set ((ℕ × (Fin 5 → ℝ)) × ℝ)} {R₀ R₁ : ℝ} {D₀ D₁ : ℕ}
    (hR₁ : 1 ≤ R₁) (hA₀ : ∀ z, Format 5 R₀ D₀ {a | (z, a) ∈ A₀})
    (hA₁ : ∀ z, Format 5 R₁ D₁ {a | (z, a) ∈ A₁})
    (hC₀ : ∀ z, Format 6 R₀ D₀ {a | ((z, fun e => a e.castSucc), a 5) ∈ C₀})
    (hC₁ : ∀ z, Format 6 R₁ D₁ {a | ((z, fun e => a e.castSucc), a 5) ∈ C₁}) :
    (∀ z, Format 5 (R₀ + R₁) (max D₀ (D₁ * 2)) {a | (z, a) ∈ A₀ ∩ θ ⁻¹' A₁}) ∧
      ∀ z, Format 6 (R₀ + R₁) (max D₀ (D₁ * 2))
        {a | ((z, fun e => a e.castSucc), a 5) ∈ C₀ ∩
          (fun q => (θ q.1, (q.2 - t₀) / dt)) ⁻¹' C₁} := by
  obtain ⟨Q, hQ, hcoef⟩ := theta_poly θ t₀ dt u v J s P hdt hP hy hx
  obtain ⟨Ψ, hΨ, hcoord⟩ := theta_poly6 θ t₀ dt u v J s P hdt hP hy hx
  exact ⟨assignment_pullback_format θ Q hQ hidx hcoef hR₁ hA₀ hA₁,
    selection_pullback_format θ t₀ dt Ψ hΨ hidx hcoord hR₁ hC₀ hC₁⟩

end Submission.Obl.k4_scalar_true_terminal_lifting
