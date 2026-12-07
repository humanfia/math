/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/FrozenCases.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The literal closed type of o164, parametrized only by its final lower
parameter-domain premise. The R and B hypothesis domains are unchanged. -/
def RawCaseStatement (admissible : ℝ → ℝ → ℝ → Prop) : Prop := (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun R B : ℝ → ℝ → ℝ → Prop => (∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ, k ≤ s → s ≤ 1-k → s+k ≤ d → d ≤ 2-s → R s d (s+e)) → (∀ s : ℝ, 0 < s → s < 1 → R s (2-s) 1) → (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ρ K : ℝ, 0 < ρ → 2 ≤ K → K*ρ ≤ 1 → ∀ P L : Finset E, (∀ S ∈ ({P,L} : Finset (Finset E)), (∀ x ∈ S, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) → (P.sum fun x => ((L.filter (fun l => |u x 1-u l 0*u x 0-u l 1| ≤ ρ)).card : ℝ)) ≤ K₀*K^2*Real.sqrt ((P.card : ℝ)*L.card/ρ) + K₀/K* (P.sum fun x => ((L.filter (fun l => |u x 1-u l 0*u x 0-u l 1| ≤ K*ρ)).card : ℝ))) → ∀ κ γ : ℝ, 0 < κ → 0 < γ → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d ≤ 2-s → R s d ((d+s)/2-γ)) → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → ∃ e : ℝ, 0 < e ∧ B s d ((d+s)/2-γ+e)) → ∀ s d θ : ℝ, κ ≤ s → s ≤ 1-κ → admissible κ s d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → 0 < θ → ∃ τ e η : ℝ, 0 < τ ∧ τ ≤ min θ γ / 100 ∧ 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → E → Fin 2 → ℤ, (∀ (k : ℕ) (x : E) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*u x i⌋) → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∃ k : ℕ, k ≤ n ∧ ρ^(-θ)*((2:ℝ)^(N*k))^d < ((P.image (q k)).card : ℝ)) → (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P, ((P.image (q b)).card : ℝ)*(((T x).image (q (b-a))).card : ℝ) ≤ ρ^(-τ)*((2:ℝ)^(N*(b-a)))^2*((P.image (q a)).card : ℝ)*(((T x).image (q 0)).card : ℝ)) → (∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P, ((P.image (q a)).card : ℝ)*(((T x).image (q (b-a))).card : ℝ) ≤ ρ^(-τ)*((P.image (q b)).card : ℝ)*(((T x).image (q 0)).card : ℝ)) → c*ρ^(-((d+s)/2-γ+e))*m ≤ ((P.biUnion T).card : ℝ)) (fun s d b : ℝ => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → c*ρ^(-b+α)*m ≤ ((P.biUnion T).card : ℝ)) (fun s d b : ℝ => ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → E → Fin 2 → ℤ, (∀ (k : ℕ) (x : E) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*u x i⌋) → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤ ρ^(-ψ)*((2:ℝ)^(N*k))^d) → c*ρ^(-b)*m ≤ ((P.biUnion T).card : ℝ))) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^s*(T x).card) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i)

/-- Exhaustive parameter cases can be proved separately without changing the
configuration, the paired caps, or the order of the output constants. -/
theorem rawCaseStatement_of_cases
    (p q r : ℝ → ℝ → ℝ → Prop)
    (hcover : ∀ κ s d : ℝ, p κ s d → q κ s d ∨ r κ s d)
    (hq : RawCaseStatement q) (hr : RawCaseStatement r) : RawCaseStatement p := by
  intro hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hsd hd hgap hγs hθ
  rcases hcover κ s d hsd with hcase | hcase
  · exact hq hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hcase hd hgap hγs hθ
  · exact hr hε hend hHL κ γ hκ hγ hR hB s d θ hs hs1 hcase hd hgap hγs hθ

/-- Strict inequality and equality give the exact original frozen type. -/
theorem rawMainStatement_of_interior_and_boundary
    (hi : RawCaseStatement (fun κ s d => s + κ < d))
    (hb : RawCaseStatement (fun κ s d => s + κ = d)) :
    RawCaseStatement (fun κ s d => s + κ ≤ d) :=
  rawCaseStatement_of_cases _ _ _ (fun _ _ _ h => lt_or_eq_of_le h) hi hb

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
