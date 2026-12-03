import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.FiniteCollision
import Submission.Lib.BR3Incidence
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Predicates.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0618; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def spatialLabel (a : ℝ) (x : Plane) (j : Fin 2) : ℤ := ⌊x j / a⌋

noncomputable def slopeLabel (h : ℝ) (l : Plane) : ℤ := ⌊l 0 / h⌋

def Upper (ρ η a : ℝ) (S : Finset Plane) : Prop := by
  classical
  exact ∀ z r, ρ ≤ r → r ≤ 1 →
    ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ a * S.card

def Lower (ρ η a : ℝ) (S : Finset Plane) : Prop := by
  classical
  exact ∀ x ∈ S, ∀ r, ρ ≤ r → r ≤ 1 →
    ρ ^ η * r ^ a * S.card ≤ ((S.filter (fun y => dist y x ≤ r)).card : ℝ)

def Configuration (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop :=
  P.Nonempty ∧
  (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧
  Upper ρ η d P ∧ 0 < m ∧
  (∀ x ∈ P, (T x).card = m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    Upper ρ η s (T x) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))

def IncidenceRate (s d t : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ P m T,
      Configuration ρ η s d P m T →
      c * ρ ^ (-t + α) * m ≤ ((P.biUnion T).card : ℝ)

def FixedGain (s d t : ℝ) : Prop :=
  ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ P m T,
      Configuration ρ η s d P m T → Lower ρ η d P →
      (∀ x ∈ P, Lower ρ η s (T x)) →
      ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ)

/-- An actual two-sided source, with the prescribed union-to-row upper bound. -/
def BadSource (ρ e η s d t : ℝ) (P : Finset Plane) (m : ℕ)
    (T : Plane → Finset Plane) : Prop :=
  Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
    (∀ x ∈ P, Lower ρ η s (T x)) ∧
    ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e)) * m

def SourceFamily (s d t : ℝ) : Prop :=
  ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T, BadSource ρ e η s d t P m T

def SpatialCollisionAt (s d t ζ : ℝ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧
    ∀ e η D : ℝ, 0 < e → 0 < η → 0 < D →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < D ∧ ρ < 1 ∧ ∃ P m T,
        Configuration ρ η s d P m T ∧ Lower ρ η d P ∧
        (∀ x ∈ P, Lower ρ η s (T x)) ∧
        ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e)) * m ∧
        ∃ b : ℝ, β ≤ b ∧ b ≤ 1 / 2 ∧
          ρ ^ (b * (s + ζ)) ≤
            conditionalCollision P m T (slopeLabel (ρ ^ b)) (spatialLabel (ρ ^ (1 - b)))

def SpatialCollisionFamily (s d t : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → SpatialCollisionAt s d t ζ

def EpsilonFamily : Prop :=
  ∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, k ≤ s → s ≤ 1 - k → s + k ≤ d → d ≤ 2 - s →
      IncidenceRate s d (s + e)

def EndpointFamily : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → IncidenceRate s (2 - s) 1

def WindowRate (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    IncidenceRate s d ((d + s) / 2 - γ)

theorem Configuration.toIncidence {ρ η s d : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (h : Configuration ρ η s d P m T) :
    Submission.Lib.BR3Incidence.Configuration ρ η s d m P T := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact_mod_cast (h.2.2.2.2.2 x hx).1.ge
  · intro x hx
    rw [show ((T x).card : ℝ) = m by exact_mod_cast (h.2.2.2.2.2 x hx).1]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.2.1
  · exact fun x hx => (h.2.2.2.2.2 x hx).2.2.2.2

/-- Negating the fixed-gain predicate supplies both lower populations directly. -/
theorem not_fixedGain_iff_sourceFamily (s d t : ℝ) :
    ¬ FixedGain s d t ↔ SourceFamily s d t := by
  classical
  constructor
  · intro h e η D he hη hD
    by_contra hbad
    apply h
    refine ⟨e, η, D, he, hη, hD, ?_⟩
    intro ρ hρ hρD hρ1 P m T hC hL hLT
    exact le_of_not_gt (fun hlt => hbad ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hL, hLT, hlt⟩)
  · intro hsource ⟨e, η, D, he, hη, hD, hgain⟩
    obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hL, hLT, hbad⟩ :=
      hsource e η D he hη hD
    exact (not_lt_of_ge (hgain ρ hρ hρD hρ1 P m T hC hL hLT)) hbad

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
