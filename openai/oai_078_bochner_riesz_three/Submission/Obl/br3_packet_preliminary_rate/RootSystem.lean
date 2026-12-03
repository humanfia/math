import Submission.Obl.br3_packet_preliminary_rate.Systems
import Submission.Obl.br3_packet_preliminary_rate.RootBoundLift

namespace Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

open scoped BigOperators

/-- The system endpoint score has exactly the finite-table convention. -/
theorem scoreNat_eq_frozenScore (S : PacketSystem) (γ : ℝ) {k : ℕ}
    (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) :
    S.scoreNat γ p D = frozenScore p S.mass
      (fun j => apWeight γ (D j).b (D j).a) S.ℓ := rfl

/-- Root bounds can be used on finite refined aperture alphabets, with
admissibility required only at positive table entries. -/
theorem RootBoundedS.frozenScore_le {S : PacketSystem} {γ K : ℝ}
    (h : S.RootBoundedS γ K) (hHP : 0 ≤ S.HP)
    {D : Type*} [Fintype D] (q : Fin S.n → D → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hprob : ∑ i, ∑ j, q i j = 1)
    (U : D → (E2 →ₗᵢ[ℝ] E2)) (z w : D → E2) (b a : D → ℝ)
    (hdepth : ∀ i j, 0 < q i j → 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2)
    (hsupport : ∀ i j, 0 < q i j → S.co i ≠ 0 ∧
      InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
      InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) :
    frozenScore q (fun i => ‖S.co i‖ ^ 2) (fun j => apWeight γ (b j) (a j)) S.ℓ ≤ K * S.ℓ := by
  apply root_bound_of_support_depths S.ε S.HP γ S.ℓ (K * S.ℓ) hHP
    S.V S.X S.co InRect ?_ q hq hprob U z w b a hdepth hsupport
  intro k q U z w b a hq hprob hdepth hsupport
  exact h.1 k q U z w b a hq hprob hdepth hsupport

end PacketSystem

end Submission.Obl.br3_packet_preliminary_rate
