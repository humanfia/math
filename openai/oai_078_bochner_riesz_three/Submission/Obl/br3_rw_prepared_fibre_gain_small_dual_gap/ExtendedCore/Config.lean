-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/Config.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this same LOT obligation o202, x0754 commit ac5dbc8; the structural pruning import is now accepted o203.
import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev coord (x : Plane) (i : Fin 2) : ℝ := x i

abbrev Cfg : ℝ → ℝ → ℝ → ℝ → Finset Plane → ℕ → (Plane → Finset Plane) → Prop :=
  fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |coord x 0| ≤ 1 ∧ |coord x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |coord l 0| ≤ 1 ∧ |coord l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^s*(T x).card) ∧ (∀ l ∈ T x, |coord x 1-coord l 0*coord x 0-coord l 1| ≤ ρ))

abbrev Inc : ℝ → ℝ → ℝ → Prop :=
  fun s d b : ℝ => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T → c*ρ^(-b+α)*m ≤ ((P.biUnion T).card : ℝ)

abbrev Ahl : ℝ → ℝ → ℝ → Prop :=
  fun s d b : ℝ => ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T → (∀ x ∈ P, ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ρ^η*r^d*P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ)) → (∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ρ^η*r^s*m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ)) → c*ρ^(-b)*m ≤ ((P.biUnion T).card : ℝ)

def EpsilonFamily : Prop :=
  (∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ, k ≤ s → s ≤ 1-k → s+k ≤ d → d ≤ 2-s → Inc s d (s+e))

def EndpointFamily : Prop :=
  (∀ s : ℝ, 0 < s → s < 1 → Inc s (2-s) 1)

def HighLow : Prop :=
  (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ρ K : ℝ, 0 < ρ → 2 ≤ K → K*ρ ≤ 1 → ∀ P L : Finset Plane, (∀ S ∈ ({P,L} : Finset (Finset Plane)), (∀ x ∈ S, |coord x 0| ≤ 1 ∧ |coord x 1| ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) → (P.sum fun x => ((L.filter (fun l => |coord x 1-coord l 0*coord x 0-coord l 1| ≤ ρ)).card : ℝ)) ≤ K₀*K^2*Real.sqrt ((P.card : ℝ)*L.card/ρ) + K₀/K* (P.sum fun x => ((L.filter (fun l => |coord x 1-coord l 0*coord x 0-coord l 1| ≤ K*ρ)).card : ℝ)))

def CoreR (κ γ : ℝ) : Prop :=
  (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d ≤ 2-s → Inc s d ((d+s)/2-γ))

def CoreA (κ γ : ℝ) : Prop :=
  (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → ∃ e : ℝ, 0 < e ∧ Ahl s d ((d+s)/2-γ+e))

def Prepared (ρ ε s d t : ℝ) (N n : ℕ)
    (q : ℕ → Plane → Fin 2 → ℤ) (P : Finset Plane) (m : ℕ)
    (T G : Plane → Finset Plane) : Prop :=
  (∀ x ∈ P, G x ⊆ T x) ∧ ((P.card : ℝ)*m)/2 ≤ (P.sum fun x => ((G x).card : ℝ)) ∧ (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 → (P.sum fun x => (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ ρ^(-ε)*r^(s+t)*P.card*m) ∧ (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ, (((T x₀).image (q k)).card : ℝ)*(P.sum fun x => (((G x).filter (fun l => q k l=b)).card : ℝ)) ≤ ρ^(-ε)*((2:ℝ)^(N*k))^(-t)*P.card*m) ∧ (∀ (b : Fin 2 → ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => (∃ l ∈ G x, q n l=b) ∧ dist x z ≤ r)).card : ℝ) ≤ ρ^(-ε)*r^(d-t)*ρ^t*P.card)

def PreparedGain (s d γ θ : ℝ) : Prop :=
  ∃ ε e η : ℝ, 0 < ε ∧ 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → Plane → Fin 2 → ℤ, (∀ (k : ℕ) (x : Plane) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*coord x i⌋) → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤ ρ^(-ε)*((2:ℝ)^(N*k))^d) → (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧ ρ^(-θ)*((2:ℝ)^(N*k))^s < (((T x).image (q k)).card : ℝ)) → ∀ G : Plane → Finset Plane, Prepared ρ ε s d ((d+s)/2-γ) N n q P m T G → c*ρ^(-(((d+s)/2-γ)+e))*m ≤ ((P.biUnion T).card : ℝ)

def ChosenGain (s d γ θ : ℝ) : Prop :=
  ∃ ψ e η : ℝ, 0 < ψ ∧ ψ ≤ θ ∧ 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → Plane → Fin 2 → ℤ, (∀ (k : ℕ) (x : Plane) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*coord x i⌋) → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤ ρ^(-ψ)*((2:ℝ)^(N*k))^d) → (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧ ρ^(-θ)*((2:ℝ)^(N*k))^s < (((T x).image (q k)).card : ℝ)) → c*ρ^(-(((d+s)/2-γ)+e))*m ≤ ((P.biUnion T).card : ℝ)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore
