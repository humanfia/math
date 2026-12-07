import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

/-! Positive-column vanishing lets the finite column filtration descend to its first step. -/

namespace Submission.Obl.hs304_bicomplex_column_zero_homology_surjective

open CategoryTheory
open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [CommRing R]

/-- Every filtered total homology class is represented in column zero. -/
lemma filtration_le_one (K : Bicomplex (R := R))
    (hE : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage K p q)) (n r : ℕ)
    (hr : r ≤ n + 1) : homologyFiltration K n r ≤ homologyFiltration K n 1 := by
  induction r with
  | zero =>
      rw [homologyFiltration_zero]
      exact bot_le
  | succ r ih =>
      cases r with
      | zero => exact le_rfl
      | succ p =>
          have hp : p + 1 ≤ n := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
          intro a ha
          obtain ⟨z, rfl⟩ := ha
          have hz : leadingSecondClass K (p + 1) q z = 0 :=
            (hE (p + 1) q (by omega)).elim _ _
          obtain ⟨low, b, hb⟩ := lower_filtration K (p + 1) q z hz
          have heq : filteredCycleClass K ((p + 1) + q) ((p + 1) + 1) z =
              filteredCycleClass K ((p + 1) + q) (p + 1) low := by
            change cycleClass (total K) ((p + 1) + q) ⟨z.val, z.property.2⟩ =
              cycleClass (total K) ((p + 1) + q) ⟨low.val, low.property.2⟩
            exact (cycleClass_eq_iff _ _ _ _).mpr ⟨b, hb⟩
          rw [heq]
          exact ih (by omega) ⟨low, rfl⟩

/-- A total cycle supported in column zero comes from a cycle in that column. -/
lemma filtered_one_in_image (K : Bicomplex (R := R))
    (j : K.X 0 ⟶ total K)
    (hj : ∀ q : ℕ, j.f q = K.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q))
    (n : ℕ) (z : FilteredCycles K n 1) :
    ∃ y : (K.X 0).homology n,
      (HomologicalComplex.homologyMap j n).hom y = filteredCycleClass K n 1 z := by
  have hv : ((K.X 0).d n (n - 1)).hom (coordinate K n 0 n z.val) = 0 := by
    have h := leading_cycle_condition K 0 n
    rw [Nat.zero_add] at h
    exact h z
  let y : Cycle (K.X 0) n := mkCycle (K.X 0) n (coordinate K n 0 n z.val) hv
  refine ⟨cycleClass (K.X 0) n y, ?_⟩
  rw [homologyMap_cycleClass]
  change cycleClass (total K) n (mapCycles j n y) =
    cycleClass (total K) n ⟨z.val, z.property.2⟩
  congr 1
  apply Subtype.ext
  rw [mapCycles_val, hj]
  change (K.ιTotal (ComplexShape.down ℕ) 0 n n (Nat.zero_add n)).hom
    (coordinate K n 0 n z.val) = z.val
  apply coordinate_ext K n
  intro p q
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = n
    · subst q
      rw [coordinate_inclusion]
    · rw [coordinate_eq_zero_of_degree K n 0 q (by omega)]
      rfl
  · rw [coordinate_inclusion_ne K n 0 n p q (Nat.zero_add n) (by omega),
      z.property.1 p q (by omega)]

end Submission.Obl.hs304_bicomplex_column_zero_homology_surjective

open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence
open Submission.Obl.hs304_bicomplex_column_zero_homology_surjective

theorem Submission.hs304_bicomplex_column_zero_homology_surjective : ∀ D : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ), (∀ p q : ℕ, 0 < p → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology p)) → ∀ j : (D.X 0) ⟶ (HomologicalComplex₂.total D (ComplexShape.down ℕ)), (∀ q : ℕ, j.f q = D.ιTotal (ComplexShape.down ℕ) 0 q q (Nat.zero_add q)) → ∀ n : ℕ, Function.Surjective (HomologicalComplex.homologyMap j n) := by
  intro D hE j hj n a
  have ha : a ∈ homologyFiltration D n (n + 1) := by
    rw [homologyFiltration_top]
    trivial
  have ha' := filtration_le_one D hE n (n + 1) le_rfl ha
  obtain ⟨z, hz⟩ := ha'
  obtain ⟨y, hy⟩ := filtered_one_in_image D j hj n z
  exact ⟨y, hy.trans hz⟩
