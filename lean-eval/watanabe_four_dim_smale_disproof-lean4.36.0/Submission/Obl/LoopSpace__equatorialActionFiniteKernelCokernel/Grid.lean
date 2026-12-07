module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.CoherentHomotopies
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Shuffles
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Triangles
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Cups

/-! # Realization of the staircase chains and their cup evaluations -/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Mathoverflow1973 FirstHurewicz SingularMayerVietoris
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SecondHurewicz.SimplyConnected
open Shuffle
open scoped ContinuousMap

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

private def label {n : ℕ} (a b : ℕ) (v : Fin (n+1)) : Fin 3 :=
  if v.val < a then 0 else if v.val < b then 1 else 2

private def rowSimplex (t : BasedTriangle x) (n : ℕ) : Row → SingularSimplex X n
  | none => ContinuousMap.const _ x
  | some (a,b) => t.val.comp (vertexMap (label a b))

private lemma collapsed (t : BasedTriangle x) {n : ℕ} (g : Fin (n+1) → Fin 3)
    (j : Fin 3) (hj : ∀ l, g l ≠ j) : t.val.comp (vertexMap g) = ContinuousMap.const _ x := by
  ext1 s
  apply t.prop
  refine ⟨j, ?_⟩
  change FunOnFinite.linearMap ℝ ℝ g s.val j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp [hj]

private lemma row_canon (t : BasedTriangle x) (n a b : ℕ) :
    rowSimplex t n (canon n a b) = t.val.comp (vertexMap (label a b)) := by
  unfold canon
  split
  · rfl
  · rename_i h
    symm
    by_cases ha : a = 0
    · exact collapsed t _ 0 fun v ↦ by simp [label, ha]; split <;> decide
    by_cases hab : a < b
    · exact collapsed t _ 2 fun v ↦ by
        have : v.val < b := by omega
        simp [label, this]; split <;> decide
    · exact collapsed t _ 1 fun v ↦ by
        dsimp [label]; split_ifs <;> first | decide | omega

private theorem row_face (t : BasedTriangle x) (n : ℕ) (i : Fin (n+2)) (r : Row) :
    (rowSimplex t (n+1) r).comp (simplexFace n i) = rowSimplex t n (faceRow n i.val r) := by
  rcases r with _ | ⟨a,b⟩
  · rfl
  · change (t.val.comp (vertexMap (label a b))).comp (vertexMap i.succAbove) = _
    rw [faceRow, row_canon, ContinuousMap.comp_assoc, vertexMap_comp]
    congr 2
    funext j
    have rel (u : ℕ) : (i.succAbove j).val < u ↔ j.val < (if i.val < u then u-1 else u) := by
      by_cases h : j.castSucc < i
      · rw [Fin.succAbove_of_castSucc_lt _ _ h]
        change j.val < i.val at h
        simp only [Fin.val_castSucc]
        split <;> omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
        change ¬j.val < i.val at h
        simp only [Fin.val_succ]
        split <;> omega
    simp only [Function.comp_apply, label, rel]

private theorem row_block (t : BasedTriangle x) {k : ℕ} (j : Fin k) (r : Row) :
    (rowSimplex t (2*k) r).comp (vertexMap (blockVertex j)) =
      rowSimplex t 2 (blockRow (2*j.val) r) := by
  rcases r with _ | ⟨a,b⟩
  · rfl
  · change (t.val.comp (vertexMap (label a b))).comp _ = _
    rw [blockRow, row_canon, ContinuousMap.comp_assoc, vertexMap_comp]
    congr 2
    funext l
    have rel (u : ℕ) : (blockVertex j l).val < u ↔ l.val < u - 2*j.val := by
      dsimp [blockVertex]; omega
    simp only [Function.comp_apply, label, rel]

private def grid (t : BasedTriangle x) (k n : ℕ) (v : Table) : SingularSimplex (Fin k → X) n :=
  ⟨fun s i ↦ rowSimplex t n (v.getD i.val none) s, continuous_pi fun i ↦ (rowSimplex t n (v.getD i.val none)).continuous⟩

private lemma grid_face (t : BasedTriangle x) (k n : ℕ) (v : Table) (i : Fin (n+2)) :
    (grid t k (n+1) v).comp (simplexFace n i) = grid t k n (v.map (faceRow n i.val)) := by
  ext1 s
  funext l
  change ((rowSimplex t _ _).comp _) s = rowSimplex t n ((v.map (faceRow n i.val)).getD l.val (faceRow n i.val none)) s
  rw [List.getD_map]
  exact ContinuousMap.congr_fun (row_face _ _ _ _) s

private lemma grid_block (t : BasedTriangle x) {k : ℕ} (v : Table) (j : Fin k) :
    (grid t k (2*k) v).comp (vertexMap (blockVertex j)) = grid t k 2 (window v j.val) := by
  ext1 s
  funext l
  change ((rowSimplex t _ _).comp _) s =
    rowSimplex t 2 ((v.map (blockRow (2*j.val))).getD l.val (blockRow (2*j.val) none)) s
  rw [List.getD_map]
  exact ContinuousMap.congr_fun (row_block _ _ _) s

private def topChain (t : BasedTriangle x) (k : ℕ) : Chains (Fin k → X) (2*k) :=
  eval (chains k) (fun v ↦ simplexChain _ _ (grid t k (2*k) v))

private lemma face_sum (t : BasedTriangle x) (k n : ℕ) (v : Table) :
    bd _ n (simplexChain _ _ (grid t k (n+1) v)) =
      eval (faces n v) (fun w ↦ simplexChain _ n (grid t k n w)) := by
  change ((singularComplex _).d _ _) _ = _
  rw [boundary_simplex]
  simp only [grid_face, faces, eval, List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ List.nodup_range]
  rw [List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signed]
  rcases Nat.even_or_odd i.val with he | ho
  · simp [he.neg_one_pow, Nat.even_iff.mp he]
  · simp [ho.neg_one_pow, Nat.odd_iff.mp ho]

private lemma top_cycle (t : BasedTriangle x) (k : ℕ) (hk : k = 2 ∨ k = 3) :
    ((singularComplex _).d (2*k) (2*k-1)).hom (topChain t k) = 0 := by
  have step (n : ℕ) (hc : balanced (subst (chains k) (faces n)) = true) :
      bd _ n (eval (chains k) (fun v ↦ simplexChain _ _ (grid t k (n+1) v))) = 0 := by
    change (bd _ n).toAddMonoidHom _ = 0
    rw [eval_hom, ← eval_zero_of_balanced hc (fun w ↦ simplexChain _ n (grid t k n w)),
      eval_subst]
    exact congrArg (eval (chains k)) (funext (face_sum t k n))
  rcases hk with rfl | rfl
  · exact step 3 square_boundary
  · exact step 5 cube_boundary

private def axisMap (x : X) (k i : ℕ) : C(X, Fin k → X) :=
  ⟨fun y j ↦ if j.val = i then y else x, continuous_pi fun j ↦ by
    by_cases h : j.val = i <;> simp [h, continuous_id', continuous_const]⟩

private lemma grid_axis (t : BasedTriangle x) (k i : ℕ) :
    grid t k 2 (axis k i) = (axisMap x k i).comp t.val := by
  ext1 s
  funext j
  have get : (axis k i).getD j.val none = if j.val = i then some (1,2) else none := by
    simp [axis, List.getD_eq_getElem?_getD]
  change rowSimplex t 2 _ s = if j.val = i then t.val s else x
  rw [get]
  split
  · have hh : (label 1 2 : Fin 3 → Fin 3) = id := by decide
    simp [rowSimplex, hh, vertexMap_id]
  · rfl

private lemma eval_congr {A α : Type} [AddCommGroup A] {l : Terms α} (f g : α → A)
    (h : ∀ z ∈ l, f z.2 = g z.2) : eval l f = eval l g :=
  congrArg List.sum (List.map_congr_left fun a ha ↦ congrArg (signed a.1) (h a ha))

private theorem cup_grid (t : BasedTriangle x) (k : ℕ) (hw : windowsValid k = true)
    (f : C(Fin k → X,Y)) (F : SingularSimplex Y 2 → ℤ) (m : ℤ)
    (haxis : ∀ i, F ((f.comp (axisMap x k i)).comp t.val) = if i < k then m else 0) :
    chainLift Y (2*k) (cupVal k F) (inducedChain f (2*k) (topChain t k)) =
      weight k * m^k := by
  let g := (chainLift Y (2*k) (cupVal k F)).comp (inducedChain f (2*k))
  change g.toAddMonoidHom (eval _ _) = _
  rw [eval_hom]
  have hg (z) (hz : z ∈ chains k) : g (simplexChain _ _ (grid t k (2*k) z.2)) =
      (if complete k z.2 then (1 : ℤ) else 0) * m^k := by
    simp only [g, LinearMap.comp_apply, inducedChain_simplex, chainLift_simplex, cupVal]
    have hj (j : Fin k) :
        atThree F (f.comp (grid t k (2*k) z.2)) (blockVertex j 0) (blockVertex j 1)
          (blockVertex j 2) = if active (window z.2 j.val) < k then m else 0 := by
      have hwin := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hw _ hz) j.val
        (List.mem_range.mpr j.isLt))
      have hv : (![blockVertex j 0,blockVertex j 1,blockVertex j 2] : Fin 3 → _) =
          blockVertex j := by funext i; fin_cases i <;> rfl
      unfold atThree
      rw [hv, ContinuousMap.comp_assoc, grid_block]
      conv_lhs => rw [hwin, grid_axis]
      exact haxis _
    simp_rw [hj]
    by_cases h : ∀ j : Fin k, active (window z.2 j.val) < k
    · have hc : complete k z.2 = true :=
        List.all_eq_true.mpr fun j hj ↦ decide_eq_true (h ⟨j,List.mem_range.mp hj⟩)
      simp [h, hc]
    · obtain ⟨j,hj⟩ := not_forall.mp h
      have hc : complete k z.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        exact hj (of_decide_eq_true (List.all_eq_true.mp ht j.val (List.mem_range.mpr j.isLt)))
      rw [hc, ite_eq_right (by decide), zero_mul]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  rw [eval_congr _ (fun v ↦ (if complete k v then (1 : ℤ) else 0) * m^k) hg]
  exact (eval_hom (AddMonoidHom.mulRight (m^k)) (chains k)
    (fun v ↦ if complete k v then (1 : ℤ) else 0)).symm

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
