module

public import Poincare.Geometrization.Chapter03.FiniteNets

@[expose] public section

/-!
# GC blueprint, Chapter 3: a positive Lipschitz envelope

This is the source item between MC02 and compact Gromov--Hausdorff distance.
It formalizes the exact pointwise compatibility criterion for the existence
of a positive Lipschitz function squeezed between prescribed lower and upper
bounds.
-/

open Set
open scoped NNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- **Positive Lipschitz envelope criterion (MG02).**

For positive functions `ℓ,u`, a positive `C`-Lipschitz function between them
exists exactly when every lower value, transported with slope `C`, lies below
every corresponding upper value.  The construction is
`r q = sup_p (ℓ p - C * d(p,q))` and works for the empty space as well. -/
theorem exists_positive_lipschitz_envelope_iff
    {X : Type*} [PseudoMetricSpace X] {C : ℝ} (hC : 0 < C)
    (ℓ u : X → ℝ) (hℓ : ∀ x, 0 < ℓ x) (_hu : ∀ x, 0 < u x) :
    (∃ r : X → ℝ,
      LipschitzWith ⟨C, hC.le⟩ r ∧
        (∀ x, 0 < r x) ∧ (∀ x, ℓ x ≤ r x) ∧ ∀ x, r x ≤ u x) ↔
      ∀ p q, ℓ p - C * dist p q ≤ u q := by
  constructor
  · rintro ⟨r, hr_lip, _hrpos, hℓr, hru⟩ p q
    have hrpq : dist (r p) (r q) ≤ C * dist p q := by
      have := hr_lip.dist_le_mul p q
      change dist (r p) (r q) ≤ C * dist p q at this
      exact this
    have hr_diff : r p - r q ≤ C * dist p q := by
      rw [Real.dist_eq] at hrpq
      exact (le_abs_self (r p - r q)).trans hrpq
    linarith [hℓr p, hru q]
  · intro hcompat
    let values (q : X) : Set ℝ := Set.range fun p ↦ ℓ p - C * dist p q
    have hvalues_nonempty (q : X) : (values q).Nonempty := by
      exact ⟨ℓ q - C * dist q q, ⟨q, rfl⟩⟩
    have hvalues_bdd (q : X) : BddAbove (values q) := by
      refine ⟨u q, ?_⟩
      rintro z ⟨p, rfl⟩
      exact hcompat p q
    let r : X → ℝ := fun q ↦ sSup (values q)
    have hℓr (q : X) : ℓ q ≤ r q := by
      have hmem : ℓ q - C * dist q q ∈ values q :=
        ⟨q, rfl⟩
      have := le_csSup (hvalues_bdd q) hmem
      simpa [r] using this
    have hru (q : X) : r q ≤ u q := by
      apply csSup_le (hvalues_nonempty q)
      rintro z ⟨p, rfl⟩
      exact hcompat p q
    have hr_transport (q q' : X) : r q ≤ r q' + C * dist q q' := by
      apply csSup_le (hvalues_nonempty q)
      rintro z ⟨p, rfl⟩
      have hp_le : ℓ p - C * dist p q' ≤ r q' := by
        apply le_csSup (hvalues_bdd q')
        exact ⟨p, rfl⟩
      have htriangle : dist p q' ≤ dist p q + dist q q' := dist_triangle _ _ _
      dsimp only [r]
      nlinarith
    have hr_lip : LipschitzWith ⟨C, hC.le⟩ r := by
      apply LipschitzWith.of_dist_le_mul
      intro q q'
      change dist (r q) (r q') ≤ C * dist q q'
      rw [Real.dist_eq, abs_le]
      have hforward := hr_transport q q'
      have hback := hr_transport q' q
      rw [dist_comm q' q] at hback
      constructor
      · linarith
      · linarith
    exact ⟨r, hr_lip, fun q ↦ (hℓ q).trans_le (hℓr q), hℓr, hru⟩

end

end Poincare.Geometrization.Chapter03
