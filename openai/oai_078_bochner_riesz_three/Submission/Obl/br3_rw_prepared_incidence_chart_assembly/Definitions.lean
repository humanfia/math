import Submission.Lib.BR3Incidence
import Submission.Obl.br3_rw_original_marginal_robust_completion.Interfaces
import Submission.Obl.br3_discrete_high_low.Packing
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Geometry

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)


noncomputable def vertex (σ : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![(σ * x 0 + 1) / 2, (x 1 + 1) / 2]

noncomputable def tag (δ : ℝ) (l : Plane) : ℕ := (⌊|l 0| / δ⌋ : ℤ).toNat

noncomputable def slope (δ : ℝ) (k : ℕ) : ℝ := δ * k

def Upper (δ η d : ℝ) (P : Finset Plane) : Prop := by
  classical
  exact ∀ z R, δ ≤ R → R ≤ 1 →
    ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ δ ^ (-η) * R ^ d * P.card

def Source (δ η s d : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧ (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y) ∧ Upper δ η d P ∧ 0 < m ∧
  ∀ x ∈ P, (T x).card = m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') ∧
    Upper δ η s (T x) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ)

def Points (d ε r σ : ℝ) (P Q : Finset Plane) : Prop := by
  classical
  exact Q ⊆ P ∧ (99 / 100 : ℝ) * P.card ≤ (Q.card : ℝ) ∧
    (∀ z R, r ≤ R → R ≤ 1 →
      ((Q.filter (fun x => dist (vertex σ x) z ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * R ^ d * Q.card) ∧
    ∀ (i : Fin 2 → ℤ) z R, r * r ≤ R → R ≤ r →
      ((Q.filter (fun x => (fun j => ⌊vertex σ x j / r⌋) = i ∧
        dist (vertex σ x) z ≤ R)).card : ℝ) ≤
      (r * r) ^ (-ε) * (R / r) ^ d *
        (Q.filter (fun x => (fun j => ⌊vertex σ x j / r⌋) = i)).card

def Angles (s ε r : ℝ) (T V : Finset Plane) : Prop := by
  classical
  let a := fun l => slope (r * r) (tag (r * r) l)
  exact V ⊆ T ∧ (99 / 100 : ℝ) * T.card ≤ (V.card : ℝ) ∧
    (∀ z R, r ≤ R → R ≤ 1 →
      ((V.filter (fun l => |a l - z| ≤ R)).card : ℝ) ≤
        (r * r) ^ (-ε) * R ^ s * V.card) ∧
    ∀ (i : ℤ) z R, r * r ≤ R → R ≤ r →
      ((V.filter (fun l => ⌊a l / r⌋ = i ∧ |a l - z| ≤ R)).card : ℝ) ≤
      (r * r) ^ (-ε) * (R / r) ^ s * (V.filter (fun l => ⌊a l / r⌋ = i)).card

def Lines (b ε r : ℝ) (P : Finset Plane) (m : ℕ)
    (T W : Plane → Finset Plane) : Prop := by
  classical
  exact (∀ x ∈ P, W x ⊆ T x) ∧
    (1 / 2 : ℝ) * P.card * m ≤ ∑ x ∈ P, ((W x).card : ℝ) ∧
    ∀ l ∈ P.biUnion W, ∀ z R, r ≤ R → R ≤ 1 →
      ((P.filter (fun x => l ∈ W x ∧ |x 0 - z| ≤ R)).card : ℝ) ≤
      (r * r) ^ (-ε) * R ^ b * (P.filter (fun x => l ∈ W x)).card

abbrev Chart := br3_rw_original_marginal_robust_completion.Chart
abbrev NC := br3_rw_original_marginal_robust_completion.NC

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
