module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
import all Submission.Obl.hs304_polyhedral_higher_extension.KExtension

/-!
# Extension above the first nonvanishing homotopy group

A map from a finite polyhedron which is constant on the faces of dimension at most `d + 2` is
nullhomotopic when the homotopy groups of the target vanish above `d + 2`: deform it, one
skeleton at a time, to the constant map (`stage`).
-/

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open scoped unitInterval

noncomputable section

namespace Submission.Obl.hs304_polyhedral_higher_extension

variable {N : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)} {Y : Type} [TopologicalSpace Y]

theorem constOn_of_faces {g : C(K.space, Y)} {y : Y} {j : ℕ}
    (hg : ∀ (s : Finset (Fin N → ℝ)), s ∈ K.faces → s.card ≤ j + 1 → ∀ x : K.space,
      (x : Fin N → ℝ) ∈ convexHull ℝ (s : Set (Fin N → ℝ)) → g x = y) :
    ConstOn g y j := fun k hk f x =>
  hg f.s f.mem (by rw [f.card]; omega) (f.σ x) (f.pt_mem_convexHull x)

theorem faces_of_constOn {g : C(K.space, Y)} {y : Y} {j : ℕ} (hg : ConstOn g y j) :
    ∀ (s : Finset (Fin N → ℝ)), s ∈ K.faces → s.card ≤ j + 1 → ∀ x : K.space,
      (x : Fin N → ℝ) ∈ convexHull ℝ (s : Set (Fin N → ℝ)) → g x = y := by
  intro s hs hcard x hx
  have hne : s.Nonempty := Geometry.SimplicialComplex.nonempty_of_mem_faces hs
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by
    have := hne.card_pos
    omega⟩
  let f : KFace K k := ⟨s, hs, hk⟩
  obtain ⟨a, ha⟩ := f.mem_range_pt hx
  have hxa : x = f.σ a := Subtype.ext ha.symm
  rw [hxa]
  exact hg k (by omega) f a

/-- A map constant on every face is constant. -/
theorem eq_of_constOn_all {g : C(K.space, Y)} {y : Y} {j : ℕ} (hg : ConstOn g y j)
    (hj : ∀ s ∈ K.faces, s.card ≤ j + 1) (x : K.space) : g x = y := by
  obtain ⟨k, f, a, rfl⟩ := exists_σ_eq x
  exact hg k (by have := hj f.s f.mem; rw [f.card] at this; omega) f a

theorem exists_card_bound (hK : K.faces.Finite) : ∃ D : ℕ, ∀ s ∈ K.faces, s.card ≤ D + 1 := by
  obtain ⟨D, hD⟩ := (hK.image Finset.card).bddAbove
  exact ⟨D, fun s hs => (hD ⟨s, hs, rfl⟩).trans (Nat.le_succ D)⟩

/-- Skeleton-by-skeleton deformation to a constant map above a given dimension. -/
theorem homotopic_const_of_constOn (hK : K.faces.Finite) (g : C(K.space, Y)) (y : Y) (n : ℕ)
    (hπ : ∀ m, n < m → Subsingleton (HomotopyGroup.Pi m Y y)) (hg : ConstOn g y n) :
    g.Homotopic (ContinuousMap.const K.space y) := by
  have key : ∀ i : ℕ, ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y (n + i) := by
    intro i
    induction i with
    | zero => exact ⟨g, ContinuousMap.Homotopic.refl g, hg⟩
    | succ i ih =>
      obtain ⟨g', hgg', hg'⟩ := ih
      have := hπ (n + (i + 1)) (by omega)
      obtain ⟨g'', hg'g'', hg''⟩ := stage hK g' y (n + (i + 1))
        (fun k hk f x => hg' k (by omega) f x)
      exact ⟨g'', hgg'.trans hg'g'', hg''⟩
  obtain ⟨D, hD⟩ := exists_card_bound hK
  obtain ⟨g', hgg', hg'⟩ := key D
  have hconst : g' = ContinuousMap.const K.space y := by
    ext x
    exact eq_of_constOn_all hg' (fun s hs => (hD s hs).trans (by omega)) x
  rw [hconst] at hgg'
  exact hgg'

/-- The frozen statement of `o050` (`hs304_polyhedral_higher_extension`). -/
public theorem polyhedral_higher_extension : ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y],
    (∀ (y : Y) (m : ℕ), d + 2 < m → Subsingleton (HomotopyGroup.Pi m Y y)) → ∀ (y : Y) (N : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ g : C(K.space, Y),
    (∀ (s : Finset (Fin N → ℝ)), s ∈ K.faces → s.card ≤ d + 3 → ∀ x : K.space,
      (x : Fin N → ℝ) ∈ convexHull ℝ (s : Set (Fin N → ℝ)) → g x = y) → g.Nullhomotopic := by
  intro d Y _ hπ y N K hK g hg
  exact ⟨y, homotopic_const_of_constOn hK g y (d + 2) (fun m hm => hπ y m hm)
    (constOn_of_faces hg)⟩

end Submission.Obl.hs304_polyhedral_higher_extension
