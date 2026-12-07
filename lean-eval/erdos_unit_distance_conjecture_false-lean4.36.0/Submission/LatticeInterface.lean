import Submission.LatticeWindow

/-!
# Arithmetic-lattice interface for the unit-distance construction

This module packages the checked lattice averaging and geometric projection
behind the intrinsic properties that the number-field construction must
supply: a full lattice, exponentially many coordinatewise-unit vectors, a
  norm lower bound for nonzero lattice vectors, and injectivity of the first
coordinate.
-/

open scoped Classical

namespace Submission.LatticeInterface

open Submission.LatticeWindow

/-- The exact challenge follows from a family of arithmetic lattices with the
properties delivered by the ideal-class/tower construction. -/
theorem erdos_unit_distance_of_lattice_data
    {γ D : ℝ} (hγ : 0 < γ) (hD : 1 ≤ D)
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (L : Submodule ℤ (Fin (d + 1) → ℂ)),
        ∃ hdisc : DiscreteTopology L,
        @IsZLattice ℝ _ (Fin (d + 1) → ℂ) _ _ L hdisc ∧
        ∃ U : Finset L,
          (N : ℝ) ≤ Real.exp (γ * (d + 1) / 2) ∧
          2 ≤ Real.exp (γ * (d + 1) / 4) ∧
          Real.exp (γ * (d + 1)) ≤ U.card ∧
          (∀ u ∈ U, ∀ i, ‖(u : Fin (d + 1) → ℂ) i‖ = 1) ∧
          (∀ z : L, z ≠ 0 → D⁻¹ ≤ ‖(z : Fin (d + 1) → ℂ)‖) ∧
          ∀ z : L, (z : Fin (d + 1) → ℂ) 0 = 0 → z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  have hR : 0 ≤ averagingRadius γ :=
    (averagingRadius_gt_half hγ).le.trans' (by norm_num)
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hRD : 1 ≤ 2 * averagingRadius γ * D := by
    have htwoR : 1 < 2 * averagingRadius γ := by
      nlinarith [averagingRadius_gt_half hγ]
    calc
      1 ≤ 2 * averagingRadius γ := htwoR.le
      _ ≤ 2 * averagingRadius γ * D := by
        nlinarith [mul_le_mul_of_nonneg_left hD (by positivity :
          0 ≤ 2 * averagingRadius γ)]
  apply Submission.Geometry.erdos_unit_distance_of_minkowski_separated_data
    hγ hR hDpos hRD
  intro N
  obtain ⟨d, L, hdisc, hzlat, U, hNexp, habsorb, hUcard, hU, hsep, hinj⟩ :=
    hdata N
  let _ : DiscreteTopology L := hdisc
  let _ : IsZLattice ℝ L := hzlat
  obtain ⟨X, E, hXpos, hbounded, hXdiff, hedge, hunit⟩ :=
    exists_window_witnesses hγ (Nat.succ_pos d) L U hU (by
      simpa [Nat.cast_add, Nat.cast_one] using hUcard)
  have hEupper : E.card ≤ X.card ^ 2 := by
    calc
      E.card ≤ (Finset.univ : Finset (X × X)).card :=
        Finset.card_le_univ E
      _ = X.card ^ 2 := by simp [pow_two]
  have hXposReal : (0 : ℝ) < X.card := by exact_mod_cast hXpos
  have hEupperReal : (E.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
    exact_mod_cast hEupper
  have hedge' :
      Real.exp (γ * (d + 1) / 2) * (X.card : ℝ) < E.card := by
    simpa [Nat.cast_add, Nat.cast_one] using hedge
  have hexp_lt_card : Real.exp (γ * (d + 1) / 2) < X.card := by
    nlinarith [hedge']
  have hN : N ≤ X.card := by
    have : (N : ℝ) < X.card := hNexp.trans_lt hexp_lt_card
    exact_mod_cast this.le
  have hseparated : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      D⁻¹ ≤ ‖x - y‖ := by
    intro x hx y hy hxy
    let z : L := ⟨x - y, hXdiff x hx y hy⟩
    have hz : z ≠ 0 := by
      intro hz0
      apply hxy
      apply sub_eq_zero.mp
      exact congr_arg Subtype.val hz0
    simpa [z] using hsep z hz
  have hfirstinj : ∀ x ∈ X, ∀ y ∈ X, x 0 = y 0 → x = y := by
    intro x hx y hy hxy
    let z : L := ⟨x - y, hXdiff x hx y hy⟩
    have hzcoord : (z : Fin (d + 1) → ℂ) 0 = 0 := by
      simp [z, Pi.sub_apply, hxy]
    have hz0 := hinj z hzcoord
    apply sub_eq_zero.mp
    exact congr_arg Subtype.val hz0
  refine ⟨d, X, E, hN, habsorb, hbounded, hseparated, hfirstinj, ?_, hunit⟩
  simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hedge.le

end Submission.LatticeInterface
