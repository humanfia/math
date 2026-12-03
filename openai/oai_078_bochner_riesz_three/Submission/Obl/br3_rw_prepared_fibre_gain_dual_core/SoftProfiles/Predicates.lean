/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/Predicates.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ActualHomogeneous
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoftCore

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open scoped BigOperators
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Configuration := Submission.Lib.BR3TwoSided.Configuration
abbrev Rate := Submission.Lib.BR3TwoSided.Rate

/-- The exact frozen joint population-pruning input o203. -/
def JointPruningInput : Prop := by
  classical
  exact (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun R : ℝ → ℝ → ℝ → Prop => ∀ s d t : ℝ, 0 < s → s < 1 → s < t → t < d → d < 2 → t < 1 → R s d t → ∀ ε : ℝ, 0 < ε → ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → E → Fin 2 → ℤ, (∀ (k : ℕ) (x : E) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*u x i⌋) → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤ ρ^(-ψ)*((2:ℝ)^(N*k))^d) → ∃ G : E → Finset E, (∀ x ∈ P, G x ⊆ T x) ∧ ((P.card : ℝ)*m)/2 ≤ (P.sum fun x => ((G x).card : ℝ)) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (P.sum fun x => (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ ρ^(-ε)*r^(s+t)*P.card*m) ∧ (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ, (((T x₀).image (q k)).card : ℝ)*(P.sum fun x => (((G x).filter (fun l => q k l=b)).card : ℝ)) ≤ ρ^(-ε)*((2:ℝ)^(N*k))^(-t)*P.card*m) ∧ (∀ (b : Fin 2 → ℤ) (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => (∃ l ∈ G x, q n l=b) ∧ dist x z ≤ r)).card : ℝ) ≤ ρ^(-ε)*r^(d-t)*ρ^t*P.card)) (fun s d b : ℝ => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → c*ρ^(-b+α)*m ≤ ((P.biUnion T).card : ℝ))) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^s*(T x).card) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i)

/-- The exact frozen prepared gain input o204, on its supplied dual core. -/
def CorePreparedInput : Prop := by
  classical
  exact (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun R A : ℝ → ℝ → ℝ → Prop => (∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ, k ≤ s → s ≤ 1-k → s+k ≤ d → d ≤ 2-s → R s d (s+e)) → (∀ s : ℝ, 0 < s → s < 1 → R s (2-s) 1) → (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ρ K : ℝ, 0 < ρ → 2 ≤ K → K*ρ ≤ 1 → ∀ P L : Finset E, (∀ S ∈ ({P,L} : Finset (Finset E)), (∀ x ∈ S, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) → (P.sum fun x => ((L.filter (fun l => |u x 1-u l 0*u x 0-u l 1| ≤ ρ)).card : ℝ)) ≤ K₀*K^2*Real.sqrt ((P.card : ℝ)*L.card/ρ) + K₀/K* (P.sum fun x => ((L.filter (fun l => |u x 1-u l 0*u x 0-u l 1| ≤ K*ρ)).card : ℝ))) → ∀ κ γ : ℝ, 0 < κ → 0 < γ → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d ≤ 2-s → R s d ((d+s)/2-γ)) → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → ∃ e : ℝ, 0 < e ∧ A s d ((d+s)/2-γ+e)) → ∀ s d θ : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → 0 < θ → κ ≤ d-((d+s)/2-γ) → κ ≤ s-2*γ → ∃ ε e η : ℝ, 0 < ε ∧ 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → E → Fin 2 → ℤ, (∀ (k : ℕ) (x : E) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*u x i⌋) → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤ ρ^(-ε)*((2:ℝ)^(N*k))^d) → (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧ ρ^(-θ)*((2:ℝ)^(N*k))^s < (((T x).image (q k)).card : ℝ)) → ∀ G : E → Finset E, ((∀ x ∈ P, G x ⊆ T x) ∧ ((P.card : ℝ)*m)/2 ≤ (P.sum fun x => ((G x).card : ℝ)) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (P.sum fun x => (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤ ρ^(-ε)*r^(s+((d+s)/2-γ))*P.card*m) ∧ (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ, (((T x₀).image (q k)).card : ℝ)*(P.sum fun x => (((G x).filter (fun l => q k l=b)).card : ℝ)) ≤ ρ^(-ε)*((2:ℝ)^(N*k))^(-((d+s)/2-γ))*P.card*m) ∧ (∀ (b : Fin 2 → ℤ) (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => (∃ l ∈ G x, q n l=b) ∧ dist x z ≤ r)).card : ℝ) ≤ ρ^(-ε)*r^(d-((d+s)/2-γ))*ρ^((d+s)/2-γ)*P.card)) → c*ρ^(-(((d+s)/2-γ)+e))*m ≤ ((P.biUnion T).card : ℝ)) (fun s d b : ℝ => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → c*ρ^(-b+α)*m ≤ ((P.biUnion T).card : ℝ)) (fun s d b : ℝ => ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (∀ x ∈ P, ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ρ^η*r^d*P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ)) → (∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ρ^η*r^s*m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ)) → c*ρ^(-b)*m ≤ ((P.biUnion T).card : ℝ))) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^s*(T x).card) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i)

/-- Every condition refers to the original assigned graph and populations. -/
def Prepared (ρ ε s d t : ℝ) (N n : ℕ) (q : ℕ → Plane → Fin 2 → ℤ)
    (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane) : Prop :=
  (∀ x ∈ P, G x ⊆ T x) ∧
  ((P.card : ℝ) * m) / 2 ≤ P.sum (fun x => ((G x).card : ℝ)) ∧
  (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    P.sum (fun x => (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
      ρ ^ (-ε) * r ^ (s + t) * P.card * m) ∧
  (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ,
    (((T x₀).image (q k)).card : ℝ) *
        P.sum (fun x => (((G x).filter (fun l => q k l = b)).card : ℝ)) ≤
      ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (-t) * P.card * m) ∧
  (∀ (b : Fin 2 → ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => (∃ l ∈ G x, q n l = b) ∧ dist x z ≤ r)).card : ℝ) ≤
      ρ ^ (-ε) * r ^ (d - t) * ρ ^ t * P.card)

/-- A controlled point profile, with all losses fixed before the block length. -/
def ControlledPower (s d b : ℝ) : Prop :=
  ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
    ∀ q : ℕ → Plane → Fin 2 → ℤ,
      (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T →
      (P.card : ℝ) ≤ ρ ^ (-d - η) → (m : ℝ) ≤ ρ ^ (-s - η) →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => q k z = q k x)).card =
          (P.filter (fun z => q k z = q k y)).card) →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        ((T x).filter (fun z => q k z = q k l)).card =
          ((T y).filter (fun z => q k z = q k l')).card) →
      (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
        ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d) →
      c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

/-- A prepared-graph gain at one pair and one prescribed fibre excess. -/
def PreparedPower (s d t θ : ℝ) : Prop :=
  ∃ ε e η : ℝ, 0 < ε ∧ 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
    ∀ q : ℕ → Plane → Fin 2 → ℤ,
      (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T →
      (P.card : ℝ) ≤ ρ ^ (-d - η) → (m : ℝ) ≤ ρ ^ (-s - η) →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => q k z = q k x)).card =
          (P.filter (fun z => q k z = q k y)).card) →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
        ((T x).filter (fun z => q k z = q k l)).card =
          ((T y).filter (fun z => q k z = q k l')).card) →
      (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
        ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ d) →
      (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧
        ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s < (((T x).image (q k)).card : ℝ)) →
      ∀ G : Plane → Finset Plane, Prepared ρ ε s d t N n q P m T G →
        c * ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ)

def GlobalControlledGain (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ ControlledPower s d ((d + s) / 2 - γ + e)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
