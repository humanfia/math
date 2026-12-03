module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
import all Submission.Obl.hs304_polyhedral_higher_extension.KExtension
import all Submission.Obl.hs304_polyhedral_higher_extension.HigherExtension

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open Submission.Obl.hs304_polyhedral_higher_extension
open scoped unitInterval

noncomputable section

variable {N : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)}
variable {Y : Type} [TopologicalSpace Y]

/-- Prescribed contractions of the top faces give one global skeletal deformation. -/
theorem stage_of_relative_contractions (hK : K.faces.Finite) (g : C(K.space, Y))
    (y : Y) (j : ℕ)
    (hg : ∀ k, k < j → ∀ (f : KFace K k) (x : FirstHurewicz.Simplex k),
      g (f.σ x) = y)
    (hnull : ∀ f : KFace K j,
      Nonempty ((g.comp f.σ).HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex j) y)
        (simplexBoundary j))) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y j := by
  have hn : ∀ k, k = j → ∀ f : KFace K k,
      Nonempty ((g.comp f.σ).HomotopyRel (ContinuousMap.const (FirstHurewicz.Simplex k) y)
        (simplexBoundary k)) := by
    intro k hk
    subst k
    exact hnull
  let H : ∀ k, k ≤ j → KFace K k → C(I × FirstHurewicz.Simplex k, Y) :=
    fun k hk f => if hkj : k < j then ContinuousMap.const _ y else
      (Classical.choice (hn k (le_antisymm hk (not_lt.mp hkj)) f)).toContinuousMap
  have hH_lt (k : ℕ) (hk : k ≤ j) (hkj : k < j) (f : KFace K k) :
      H k hk f = ContinuousMap.const _ y := by
    simp only [H, dite_eq_left hkj]
  have hH_eq (k : ℕ) (hk : k ≤ j) (hkj : ¬ k < j) (f : KFace K k) :
      H k hk f =
        (Classical.choice (hn k (le_antisymm hk (not_lt.mp hkj)) f)).toContinuousMap := by
    simp only [H, dite_eq_right hkj]
  obtain ⟨G, hG0, hGH⟩ := hep hK g j H
    (fun k hk f x => by
      by_cases hkj : k < j
      · rw [hH_lt k hk hkj f]
        exact (hg k hkj f x).symm
      · rw [hH_eq k hk hkj f]
        exact ContinuousMap.HomotopyWith.apply_zero _ x)
    (fun k hk f i t u => by
      rw [hH_lt k (Nat.le_of_succ_le hk) (by omega) (f.face i)]
      by_cases hkj : k + 1 < j
      · rw [hH_lt (k + 1) hk hkj f]
        rfl
      · rw [hH_eq (k + 1) hk hkj f]
        exact (ContinuousMap.HomotopyRel.eq_fst
          (Classical.choice (hn (k + 1) (le_antisymm hk (not_lt.mp hkj)) f)) t
          (simplexFace_mem_boundary k i u)).trans (by
            change g (f.σ (FirstHurewicz.simplexFace k i u)) = y
            rw [KFace.σ_face]
            exact hg k (by omega) _ u))
  refine ⟨timeSlice G 1, ⟨hepHomotopy g G hG0⟩, fun k hk f x => ?_⟩
  change G (1, f.σ x) = y
  rw [hGH k hk f 1 x]
  by_cases hkj : k < j
  · rw [hH_lt k hk hkj f]
    rfl
  · rw [hH_eq k hk hkj f]
    exact ContinuousMap.HomotopyWith.apply_one _ x

/-- Vanishing through `n` lets one normalize a map through its `n`-skeleton. -/
theorem normalize_through (hK : K.faces.Finite) (g : C(K.space, Y)) (y : Y) (n : ℕ)
    (hπ : ∀ k, k ≤ n → Subsingleton (HomotopyGroup.Pi k Y y)) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y n := by
  induction n with
  | zero =>
      let := hπ 0 le_rfl
      exact stage hK g y 0 (by intro k hk; omega)
  | succ n ih =>
      obtain ⟨g', hgg', hg'⟩ := ih (fun k hk => hπ k (hk.trans (Nat.le_succ n)))
      let := hπ (n + 1) le_rfl
      obtain ⟨g'', hg'g'', hg''⟩ := stage hK g' y (n + 1)
        (fun k hk f x => hg' k (by omega) f x)
      exact ⟨g'', hgg'.trans hg'g'', hg''⟩

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
