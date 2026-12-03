module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
import all Submission.Obl.hs304_polyhedral_higher_extension.KExtension
import all Submission.Obl.hs304_polyhedral_higher_extension.HigherExtension
import all Submission.Obl.hs304_polyhedral_primary_obstruction.ConeGeometry

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_polyhedral_primary_obstruction.Cone

open Mathoverflow1973 SecondHurewicz.SimplyConnected HigherHurewicz.SimplexGeometry
open Submission.Obl.hs304_polyhedral_higher_extension

noncomputable section

theorem simplexFace_lastVertex (n : ℕ) (i : Fin (n + 2)) :
    FirstHurewicz.simplexFace (n + 1) i.castSucc
      (SimplexSet.vertex (S := ℝ) (Fin.last (n + 1))) =
    SimplexSet.vertex (S := ℝ) (Fin.last (n + 2)) := by
  rw [FirstHurewicz.simplexFace_apply, SimplexSet.map_vertex,
    Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]

theorem lastVertex_mem_boundary (n : ℕ) :
    SimplexSet.vertex (S := ℝ) (Fin.last (n + 1)) ∈ simplexBoundary (n + 1) := by
  refine ⟨0, ?_⟩
  have h : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  simp [SimplexSet.vertex, h, Ne.symm h]

/-- Only the last two dimensions of cone data are needed once the lower skeleton is constant. -/
theorem deformation_of_top_cones (d : ℕ) {N : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)} {Y : Type} [TopologicalSpace Y]
    (hK : K.faces.Finite) (g : C(K.space, Y)) (y : Y) (hg : ConstOn g y (d + 1))
    (S : KFace K (d + 1) → BasedSimplex (d + 2) y)
    (T : KFace K (d + 2) → C(FirstHurewicz.Simplex (d + 3), Y))
    (hbase : ∀ (f : KFace K (d + 2)) x,
      T f (FirstHurewicz.simplexFace (d + 2) (Fin.last (d + 3)) x) = g (f.σ x))
    (hside : ∀ (f : KFace K (d + 2)) (i : Fin (d + 3)) x,
      T f (FirstHurewicz.simplexFace (d + 2) i.castSucc x) = (S (f.face i)).val x) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y (d + 2) := by
  classical
  let F : ∀ k, KFace K k → C(FirstHurewicz.Simplex (k + 1), Y) := by
    intro k f
    by_cases htop : k = d + 2
    · subst k
      exact T f
    · by_cases hmid : k = d + 1
      · subst k
        exact (S f).val
      · exact ContinuousMap.const _ y
  have hF_top (f : KFace K (d + 2)) : F (d + 2) f = T f := by simp [F]
  have hF_mid (f : KFace K (d + 1)) : F (d + 1) f = (S f).val := by simp [F]
  have hF_low (k : ℕ) (hk : k < d + 1) (f : KFace K k) :
      F k f = ContinuousMap.const _ y := by
    have ht : k ≠ d + 2 := by omega
    have hm : k ≠ d + 1 := by omega
    simp [F, ht, hm]
  apply deformation_of_cones hK g y (d + 2) (fun k _ => F k)
  · intro k hk f x
    by_cases ht : k = d + 2
    · subst k
      rw [hF_top]
      exact hbase f x
    · by_cases hm : k = d + 1
      · subst k
        rw [hF_mid]
        exact ((S f).property _ (simplexFace_mem_boundary (d + 1) (Fin.last (d + 2)) x)).trans
          (hg (d + 1) le_rfl f x).symm
      · rw [hF_low k (by omega)]
        exact (hg k (by omega) f x).symm
  · intro k hk f i x
    by_cases ht : k = d + 1
    · subst k
      rw [hF_top, hF_mid]
      exact hside f i x
    · by_cases hm : k = d
      · subst k
        rw [hF_mid, hF_low d (by omega)]
        exact (S f).property _ (simplexFace_mem_boundary (d + 1) i.castSucc x)
      · rw [hF_low (k + 1) (by omega), hF_low k (by omega)]
        rfl
  · intro k hk f
    by_cases ht : k = d + 2
    · subst k
      rw [hF_top, ← simplexFace_lastVertex (d + 1) (0 : Fin (d + 3)), hside]
      exact (S (f.face 0)).property _ (lastVertex_mem_boundary (d + 1))
    · by_cases hm : k = d + 1
      · subst k
        rw [hF_mid]
        exact (S f).property _ (lastVertex_mem_boundary (d + 1))
      · rw [hF_low k (by omega)]
        rfl

end

end Submission.Obl.hs304_polyhedral_primary_obstruction.Cone
