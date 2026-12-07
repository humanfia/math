-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/FrozenWord.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordEdges
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.TangleSigns
import Submission.Obl.Piccirillo__leeKnotHomologyDimension.Characters

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open Matrix ColorBundle
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open Submission.Obl.Piccirillo__leeKnotHomologyDimension
open scoped Classical
noncomputable section

/-- Four named arc representatives at each crossing are sufficient to recover
a global coloring and the color of a monochromatic saddle. -/
structure CornerChart (b : KnotBraid) where
  point : Crossing b → Fin 4 → Node b
  detects : ∀ z a : Enhancement b, (∀ j k, color z (point j k) = color a (point j k)) → color z = color a
  saddle : ∀ (a : Enhancement b) j, Monochrome j (color a) → color a (point j 0) = color a (sourceLeft j)

namespace CornerChart
variable {b : KnotBraid} {n : ℕ} (K : CornerChart b) (order : Crossing b ≃ Fin n)

def negative (j : Crossing b) : Bool := decide (b.word[j] < 0)

def leaf (a : Enhancement b) (i : Fin n) : Leaf :=
  let j := order.symm i
  ⟨negative j,a.1 j,fun k => color a (K.point j k)⟩

def sign (s : Resolution b) : ℚ := TangleSigns.markedSign order negative s

theorem sign_sq (s : Resolution b) : sign order s * sign order s = 1 :=
  TangleSigns.marked_sq _ _ _

theorem leaf_colors (z a : Enhancement b) :
    (List.ofFn (K.leaf order z)).map Leaf.corners = (List.ofFn (K.leaf order a)).map Leaf.corners ↔
      color z = color a := by
  simp only [List.map_ofFn,List.ofFn_inj]
  constructor
  · intro eq
    apply K.detects
    intro j k
    have h := congrFun (congrFun eq (order j)) k
    simpa [leaf] using h
  · intro eq
    funext i k
    exact congrFun eq _

private theorem edge_off {z a : Enhancement b} (hc : color a = color z) (j : Fin n) :
    (∀ k ≠ j, K.leaf order z k = K.leaf order a k) ↔
      ∀ k ≠ order.symm j, a.1 k = z.1 k := by
  refine ⟨?_,?_⟩
  · intro h k hk
    have ne : order k ≠ j := fun e => hk (order.eq_symm_apply.mpr e)
    simpa [leaf] using (congrArg Leaf.bit (h (order k) ne)).symm
  · intro h k hk
    have neq := mt order.symm.injective.eq_iff.mp hk
    simp [leaf,h _ neq,hc]

private theorem prefix_sign (a : Enhancement b) (j : Fin n) :
    paritySign (ColoredWord.prefixDegree (K.leaf order a) j) =
      (TangleSigns.scanSign order negative a.1 (order.symm j) : ℂ) := by
  rw [ColoredWord.prefix_degree_counts,TangleSigns.scanSign,Equiv.apply_symm_apply]
  simp only [TangleSigns.before,leaf,Function.comp_apply]
  simp only [neg_one_zpow_eq_ite,Int.even_iff,paritySign]
  split_ifs <;> norm_num

private theorem edge_sign {z a : Enhancement b} {j : Crossing b} (he : cubeEdge j a.1 z.1) :
    (TangleSigns.scanSign order negative a.1 j : ℂ) =
      (sign order z.1 : ℂ) * cubeSign j a.1 * (sign order a.1 : ℂ) := by
  have h := TangleSigns.marked_edge order negative a.1 z.1 j he.1 he.2.1 he.2.2
  have hr : TangleSigns.scanSign order negative a.1 j =
      sign order z.1 * ((-1 : ℚ)^TangleSigns.before a.1 j) * sign order a.1 := by
    calc
      _ = sign order z.1 * (sign order z.1 * TangleSigns.scanSign order negative a.1 j) := by
        rw [← mul_assoc,sign_sq,one_mul]
      _ = _ := by rw [show sign order z.1 * _ = _ from h]; unfold sign; ring
  rw [hr]
  simp [cubeSign,TangleSigns.before]

private theorem term_eq (a z : Enhancement b) (hc : color a = color z) (j : Fin n) :
    ColoredWord.term (K.leaf order z) (K.leaf order a) j =
      (sign order z.1 : ℂ) * (colorWeight (color a) (order.symm j) *
        direction b (order.symm j) z.1 a.1) * (sign order a.1 : ℂ) := by
  by_cases he : cubeEdge (order.symm j) a.1 z.1
  · have off := (K.edge_off order hc j).mpr he.2.2
    have mono : Monochrome (order.symm j) (color a) :=
      monochrome_of_factors he (c := a.2) (v := z.2) (fun _ => rfl) (congrFun hc)
    have hv : (K.leaf order z j).value (K.leaf order a j) =
        2 * scale (color a (sourceLeft (order.symm j))) := by
      rw [show color a (sourceLeft (order.symm j)) = _ from (K.saddle a _ mono).symm]
      simp [Leaf.value,leaf,he.1,he.2.1,hc]
    rw [ColoredWord.term,ite_eq_left off,K.prefix_sign,edge_sign order he,hv]
    simp [colorWeight,mono,direction,he]
    ring
  · simp only [direction,ite_eq_right he,mul_zero,zero_mul]
    by_cases ho : ∀ k ≠ j, K.leaf order z k = K.leaf order a k
    · rw [ColoredWord.term,ite_eq_left ho]
      have hbits : ¬(a.1 (order.symm j) = false ∧ z.1 (order.symm j) = true) :=
        fun h => he ⟨h.1,h.2,(K.edge_off order hc j).mp ho⟩
      have hz : (K.leaf order z j).value (K.leaf order a j) = 0 :=
        ite_eq_right (fun h => hbits h.2.2)
      rw [hz,mul_zero]
    · exact ite_eq_right ho

/-- The ordered list of colored crossings gives exactly the frozen colored
Lee matrix after the sign change normalized at the oriented resolution. -/
theorem value (z a : Enhancement b) :
    ColoredWord.value (List.ofFn (K.leaf order z)) (List.ofFn (K.leaf order a)) =
      (sign order z.1 : ℂ) * coloredMatrix b z a * (sign order a.1 : ℂ) := by
  delta coloredMatrix
  by_cases hc : color a = color z
  · rw [ColoredWord.value_eq_sum,ite_eq_left hc]
    simp only [K.term_eq order a z hc,weightedCube,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
    exact order.symm.sum_comp (fun k : Crossing b => (sign order z.1 : ℂ) *
      (colorWeight (color a) k * direction b k z.1 a.1) * (sign order a.1 : ℂ))
  · have hz : ColoredWord.value (List.ofFn (K.leaf order z)) (List.ofFn (K.leaf order a)) = 0 := by
      by_contra hn
      exact hc ((K.leaf_colors order z a).mp (ColoredWord.colors_eq hn)).symm
    simp only [hz,ite_eq_right hc,mul_zero,zero_mul]

end CornerChart
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
