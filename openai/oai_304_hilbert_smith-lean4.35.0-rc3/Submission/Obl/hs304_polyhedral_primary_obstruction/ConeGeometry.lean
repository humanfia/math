module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_higher_extension.KGeometry
import all Submission.Obl.hs304_polyhedral_higher_extension.KExtension
import all Submission.Obl.hs304_polyhedral_higher_extension.HigherExtension

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_polyhedral_primary_obstruction.Cone

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open Submission.Obl.hs304_polyhedral_higher_extension
open scoped unitInterval

noncomputable section

/-- The straight cone from the last face to the last vertex. -/
def simplexCone (n : ℕ) : C(I × FirstHurewicz.Simplex n, FirstHurewicz.Simplex (n + 1)) where
  toFun z := ⟨Fin.lastCases (z.1 : ℝ) (fun i => (1 - (z.1 : ℝ)) * z.2 i), by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.lastCases_last] using z.1.property.1
      · simpa only [Fin.lastCases_castSucc] using
          mul_nonneg (sub_nonneg.mpr z.1.property.2) (SimplexSet.zero_le z.2 j)
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [← Finset.mul_sum, SimplexSet.sum_eq_one, mul_one]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
      fun_prop
    · simp only [Fin.lastCases_castSucc]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

theorem simplexCone_castSucc (n : ℕ) (t : I) (x : FirstHurewicz.Simplex n) (i : Fin (n + 1)) :
    simplexCone n (t, x) i.castSucc = (1 - (t : ℝ)) * x i := by
  change Fin.lastCases (motive := fun _ => ℝ) (t : ℝ)
    (fun j : Fin (n + 1) => (1 - (t : ℝ)) * x j) i.castSucc = _
  simp only [Fin.lastCases_castSucc]

theorem simplexCone_last (n : ℕ) (t : I) (x : FirstHurewicz.Simplex n) :
    simplexCone n (t, x) (Fin.last (n + 1)) = (t : ℝ) := by
  change Fin.lastCases (motive := fun _ => ℝ) (t : ℝ)
    (fun j : Fin (n + 1) => (1 - (t : ℝ)) * x j) (Fin.last (n + 1)) = _
  simp only [Fin.lastCases_last]

theorem simplexCone_zero (n : ℕ) (x : FirstHurewicz.Simplex n) :
    simplexCone n (0, x) = FirstHurewicz.simplexFace n (Fin.last (n + 1)) x := by
  apply Subtype.ext
  funext i
  change simplexCone n (0, x) i = FirstHurewicz.simplexFace n (Fin.last (n + 1)) x i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [simplexCone_last, FirstHurewicz.simplexFace_apply_self]
    rfl
  · rw [simplexCone_castSucc, ← Fin.succAbove_last_apply j,
      FirstHurewicz.simplexFace_apply_succAbove]
    simp

theorem simplexCone_one (n : ℕ) (x : FirstHurewicz.Simplex n) :
    simplexCone n (1, x) = SimplexSet.vertex (S := ℝ) (Fin.last (n + 1)) := by
  apply Subtype.ext
  funext i
  change simplexCone n (1, x) i = SimplexSet.vertex (S := ℝ) (Fin.last (n + 1)) i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [simplexCone_last, SimplexSet.vertex]
  · simp [simplexCone_castSucc, SimplexSet.vertex]

/-- Coning commutes with all the side face inclusions. -/
theorem simplexCone_face (n : ℕ) (i : Fin (n + 2)) (t : I) (x : FirstHurewicz.Simplex n) :
    simplexCone (n + 1) (t, FirstHurewicz.simplexFace n i x) =
      FirstHurewicz.simplexFace (n + 1) i.castSucc (simplexCone n (t, x)) := by
  apply Subtype.ext
  funext a
  change simplexCone (n + 1) (t, FirstHurewicz.simplexFace n i x) a =
    FirstHurewicz.simplexFace (n + 1) i.castSucc (simplexCone n (t, x)) a
  by_cases ha : a = i.castSucc
  · subst a
    rw [simplexCone_castSucc, FirstHurewicz.simplexFace_apply_self,
      FirstHurewicz.simplexFace_apply_self, mul_zero]
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
    rw [FirstHurewicz.simplexFace_apply_succAbove]
    refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i), simplexCone_last, simplexCone_last]
    · rw [Fin.castSucc_succAbove_castSucc, simplexCone_castSucc,
        FirstHurewicz.simplexFace_apply_succAbove, simplexCone_castSucc]

end

end Submission.Obl.hs304_polyhedral_primary_obstruction.Cone

namespace Submission.Obl.hs304_polyhedral_primary_obstruction.Cone

open Mathoverflow1973 SecondHurewicz.SimplyConnected
open Submission.Obl.hs304_polyhedral_higher_extension
open scoped unitInterval

noncomputable section

/-- A coherent family of cones through a fixed dimension gives a global skeletal deformation. -/
theorem deformation_of_cones {N : ℕ} {K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)}
    {Y : Type} [TopologicalSpace Y] (hK : K.faces.Finite) (g : C(K.space, Y)) (y : Y)
    (m : ℕ)
    (F : ∀ k, k ≤ m → KFace K k → C(FirstHurewicz.Simplex (k + 1), Y))
    (hbase : ∀ k (hk : k ≤ m) (f : KFace K k) (x : FirstHurewicz.Simplex k),
      F k hk f (FirstHurewicz.simplexFace k (Fin.last (k + 1)) x) = g (f.σ x))
    (hside : ∀ k (hk : k + 1 ≤ m) (f : KFace K (k + 1)) (i : Fin (k + 2))
      (x : FirstHurewicz.Simplex (k + 1)),
      F (k + 1) hk f (FirstHurewicz.simplexFace (k + 1) i.castSucc x) =
        F k (Nat.le_of_succ_le hk) (f.face i) x)
    (hapex : ∀ k (hk : k ≤ m) (f : KFace K k),
      F k hk f (SimplexSet.vertex (S := ℝ) (Fin.last (k + 1))) = y) :
    ∃ g' : C(K.space, Y), g.Homotopic g' ∧ ConstOn g' y m := by
  let H : ∀ k, k ≤ m → KFace K k → C(I × FirstHurewicz.Simplex k, Y) :=
    fun k hk f => (F k hk f).comp (simplexCone k)
  have hzero : ∀ k (hk : k ≤ m) (f : KFace K k) x, H k hk f (0, x) = g (f.σ x) := by
    intro k hk f x
    change F k hk f (simplexCone k (0, x)) = _
    rw [simplexCone_zero]
    exact hbase k hk f x
  have hface : ∀ k (hk : k + 1 ≤ m) (f : KFace K (k + 1)) (i : Fin (k + 2))
      (t : I) (x : FirstHurewicz.Simplex k),
      H (k + 1) hk f (t, FirstHurewicz.simplexFace k i x) =
        H k (Nat.le_of_succ_le hk) (f.face i) (t, x) := by
    intro k hk f i t x
    change F (k + 1) hk f (simplexCone (k + 1) (t, FirstHurewicz.simplexFace k i x)) = _
    rw [simplexCone_face]
    exact hside k hk f i (simplexCone k (t, x))
  obtain ⟨G, hG0, hGH⟩ := hep hK g m H hzero hface
  refine ⟨timeSlice G 1, ⟨hepHomotopy g G hG0⟩, fun k hk f x => ?_⟩
  change G (1, f.σ x) = y
  rw [hGH k hk f 1 x]
  change F k hk f (simplexCone k (1, x)) = y
  rw [simplexCone_one]
  exact hapex k hk f

end

end Submission.Obl.hs304_polyhedral_primary_obstruction.Cone
