-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/SquareFilling.lean, DifferentialGeometry/Topology/Homotopy/CubicalBoundaryFilling.lean, DifferentialGeometry/Topology/Simplex/TetrahedronFill.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Separation.Hausdorff
import Submission.DG.Topology.Homotopy.SquareBoundary
import Submission.DG.Topology.Homotopy.CubicalBoundary
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.TetrahedronJoinQuotient
import Submission.DG.Topology.Simplex.TriangleCubeSphere
import Submission.DG.Topology.Simplex.TetrahedronHomotopyRelation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/SquareFilling.lean ======
section


noncomputable section
open scoped unitInterval
namespace DifferentialGeometry.Topology

private def squareLo (t : unitInterval) : ℝ := max (2 * (t : ℝ) - 1) 0
private def squareHi (t : unitInterval) : ℝ := min (2 * (t : ℝ)) 1

private theorem squareLo_nonneg (t : unitInterval) : 0 ≤ squareLo t := le_max_right _ _
private theorem squareHi_le_one (t : unitInterval) : squareHi t ≤ 1 := min_le_right _ _
private theorem squareLo_le_hi (t : unitInterval) : squareLo t ≤ squareHi t := by
  dsimp [squareLo, squareHi]
  exact max_le (le_min (by linarith) (by linarith [t.property.2]))
    (le_min (by linarith [t.property.1]) zero_le_one)
private theorem squareLo_add_hi (t : unitInterval) : squareLo t + squareHi t = 2 * (t : ℝ) := by
  dsimp [squareLo, squareHi]
  by_cases h : 2 * (t : ℝ) ≤ 1
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    ring

private def squareDiagonalParam : C(unitInterval × unitInterval, unitInterval × unitInterval) where
  toFun p :=
    (⟨squareLo p.2 + (squareHi p.2 - squareLo p.2) * (p.1 : ℝ), by
      constructor
      · nlinarith [squareLo_nonneg p.2, squareLo_le_hi p.2, p.1.property.1]
      · nlinarith [squareLo_le_hi p.2, squareHi_le_one p.2, p.1.property.2]⟩,
    ⟨squareHi p.2 - (squareHi p.2 - squareLo p.2) * (p.1 : ℝ), by
      constructor
      · nlinarith [squareLo_nonneg p.2, squareLo_le_hi p.2, p.1.property.2]
      · nlinarith [squareLo_le_hi p.2, squareHi_le_one p.2, p.1.property.1]⟩)
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;>
      dsimp [squareLo, squareHi] <;> fun_prop

private theorem squareDiagonalParam_sum (p : unitInterval × unitInterval) :
    ((squareDiagonalParam p).1 : ℝ) + ((squareDiagonalParam p).2 : ℝ) = 2 * (p.2 : ℝ) := by
  change squareLo p.2 + (squareHi p.2 - squareLo p.2) * (p.1 : ℝ) +
      (squareHi p.2 - (squareHi p.2 - squareLo p.2) * (p.1 : ℝ)) = _
  linarith [squareLo_add_hi p.2]

private theorem squareDiagonalParam_surjective : Function.Surjective squareDiagonalParam := by
  rintro ⟨x, y⟩
  let t : unitInterval := ⟨((x : ℝ) + (y : ℝ)) / 2,
    by constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]⟩
  have ht : 2 * (t : ℝ) = (x : ℝ) + (y : ℝ) := by dsimp [t]; ring
  have hl : squareLo t ≤ (x : ℝ) := by
    dsimp [squareLo]
    rw [ht]
    exact max_le (by linarith [y.property.2]) x.property.1
  have hu : (x : ℝ) ≤ squareHi t := by
    dsimp [squareHi]
    rw [ht]
    exact le_min (by linarith [y.property.1]) x.property.2
  let d := squareHi t - squareLo t
  have hd : 0 ≤ d := sub_nonneg.mpr (squareLo_le_hi t)
  let r : unitInterval := ⟨((x : ℝ) - squareLo t) / d,
    unitInterval.div_mem (sub_nonneg.mpr hl) hd (by dsimp [d]; linarith)⟩
  have he : d * (r : ℝ) = (x : ℝ) - squareLo t := by
    by_cases hd0 : d = 0
    · have hx : (x : ℝ) - squareLo t = 0 := by dsimp [d] at hd0; linarith
      simp [r, hx]
    · exact mul_div_cancel₀ _ hd0
  refine ⟨(r, t), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change squareLo t + d * (r : ℝ) = (x : ℝ)
    rw [he]
    ring
  · change squareHi t - d * (r : ℝ) = (y : ℝ)
    rw [he]
    linarith [squareLo_add_hi t]

private theorem squareDiagonalParam_width_zero (t : unitInterval)
    (h : squareHi t - squareLo t = 0) : t = 0 ∨ t = 1 := by
  by_cases ht : 2 * (t : ℝ) ≤ 1
  · left
    apply Subtype.ext
    change (t : ℝ) = 0
    simp only [squareLo, squareHi, min_eq_left ht, max_eq_right (by linarith : 2 * (t : ℝ) - 1 ≤ 0)] at h
    linarith
  · right
    apply Subtype.ext
    change (t : ℝ) = 1
    simp only [squareLo, squareHi, min_eq_right (le_of_not_ge ht), max_eq_left (by linarith : 0 ≤ 2 * (t : ℝ) - 1)] at h
    linarith

private theorem squareDiagonalParam_factorsThrough {X : Type*} [TopologicalSpace X]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) :
    Function.FactorsThrough H.toContinuousMap squareDiagonalParam := by
  rintro ⟨r, t⟩ ⟨s, u⟩ h
  have he := congrArg (fun z : unitInterval × unitInterval => (z.1 : ℝ) + (z.2 : ℝ)) h
  rw [squareDiagonalParam_sum, squareDiagonalParam_sum] at he
  have htu : t = u := Subtype.ext (by linarith)
  subst u
  by_cases hw : squareHi t - squareLo t = 0
  · rcases squareDiagonalParam_width_zero t hw with rfl | rfl <;> simp
  · have he := congrArg (fun z : unitInterval × unitInterval => (z.1 : ℝ)) h
    change squareLo t + (squareHi t - squareLo t) * (r : ℝ) =
      squareLo t + (squareHi t - squareLo t) * (s : ℝ) at he
    have hrs : r = s := Subtype.ext (mul_left_cancel₀ hw (add_left_cancel he))
    subst s
    rfl

private def squareHomotopyDesc {X : Type*} [TopologicalSpace X]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) : C(unitInterval × unitInterval, X) :=
  (Topology.IsQuotientMap.of_surjective_continuous squareDiagonalParam_surjective
    squareDiagonalParam.continuous).lift H.toContinuousMap (squareDiagonalParam_factorsThrough H)

private theorem squareHomotopyDesc_apply {X : Type*} [TopologicalSpace X]
    {a b : X} {p q : Path a b} (H : p.Homotopy q) (v : unitInterval × unitInterval) :
    squareHomotopyDesc H (squareDiagonalParam v) = H v := by
  exact congrArg (fun f => f v)
    ((Topology.IsQuotientMap.of_surjective_continuous squareDiagonalParam_surjective
      squareDiagonalParam.continuous).lift_comp H.toContinuousMap (squareDiagonalParam_factorsThrough H))

private def intervalLeftHalf (t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private def intervalRightHalf (t : unitInterval) : unitInterval :=
  ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

private theorem squareDiagonalParam_zero_leftHalf (t : unitInterval) :
    squareDiagonalParam (0, intervalLeftHalf t) = (0, t) := by
  have hlo : squareLo (intervalLeftHalf t) = 0 := by
    dsimp [squareLo, intervalLeftHalf]
    rw [max_eq_right (by linarith [t.property.2])]
  have hhi : squareHi (intervalLeftHalf t) = (t : ℝ) := by
    dsimp [squareHi, intervalLeftHalf]
    rw [min_eq_left (by linarith [t.property.2])]
    ring
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [squareDiagonalParam, hlo, hhi]

private theorem squareDiagonalParam_one_leftHalf (t : unitInterval) :
    squareDiagonalParam (1, intervalLeftHalf t) = (t, 0) := by
  have hlo : squareLo (intervalLeftHalf t) = 0 := by
    dsimp [squareLo, intervalLeftHalf]
    rw [max_eq_right (by linarith [t.property.2])]
  have hhi : squareHi (intervalLeftHalf t) = (t : ℝ) := by
    dsimp [squareHi, intervalLeftHalf]
    rw [min_eq_left (by linarith [t.property.2])]
    ring
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [squareDiagonalParam, hlo, hhi]

private theorem squareDiagonalParam_zero_rightHalf (t : unitInterval) :
    squareDiagonalParam (0, intervalRightHalf t) = (t, 1) := by
  have hlo : squareLo (intervalRightHalf t) = (t : ℝ) := by
    dsimp [squareLo, intervalRightHalf]
    rw [max_eq_left (by linarith [t.property.1])]
    ring
  have hhi : squareHi (intervalRightHalf t) = 1 := by
    dsimp [squareHi, intervalRightHalf]
    rw [min_eq_right (by linarith [t.property.1])]
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [squareDiagonalParam, hlo, hhi]

private theorem squareDiagonalParam_one_rightHalf (t : unitInterval) :
    squareDiagonalParam (1, intervalRightHalf t) = (1, t) := by
  have hlo : squareLo (intervalRightHalf t) = (t : ℝ) := by
    dsimp [squareLo, intervalRightHalf]
    rw [max_eq_left (by linarith [t.property.1])]
    ring
  have hhi : squareHi (intervalRightHalf t) = 1 := by
    dsimp [squareHi, intervalRightHalf]
    rw [min_eq_right (by linarith [t.property.1])]
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [squareDiagonalParam, hlo, hhi]

private theorem path_trans_intervalLeftHalf {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path a b) (q : Path b c) (t : unitInterval) :
    (p.trans q) (intervalLeftHalf t) = p t := by
  rw [← Path.extend_apply, Path.extend_trans_of_le_half p q
    (show (intervalLeftHalf t : ℝ) ≤ 1 / 2 by dsimp [intervalLeftHalf]; linarith [t.property.2])]
  have he : 2 * (intervalLeftHalf t : ℝ) = (t : ℝ) := by dsimp [intervalLeftHalf]; ring
  rw [he, Path.extend_apply]

private theorem path_trans_intervalRightHalf {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path a b) (q : Path b c) (t : unitInterval) :
    (p.trans q) (intervalRightHalf t) = q t := by
  rw [← Path.extend_apply, Path.extend_trans_of_half_le p q
    (show 1 / 2 ≤ (intervalRightHalf t : ℝ) by dsimp [intervalRightHalf]; linarith [t.property.1])]
  have he : 2 * (intervalRightHalf t : ℝ) - 1 = (t : ℝ) := by dsimp [intervalRightHalf]; ring
  rw [he, Path.extend_apply]

theorem exists_square_of_boundary_homotopic {X : Type*} [TopologicalSpace X]
    {a b c d : X} (bottom : Path a b) (top : Path c d)
    (left : Path a c) (right : Path b d)
    (h : (bottom.trans right).Homotopic (left.trans top)) :
    ∃ F : C(unitInterval × unitInterval, X),
      (∀ s, F (0, s) = bottom s) ∧ (∀ s, F (1, s) = top s) ∧
      (∀ t, F (t, 0) = left t) ∧ (∀ t, F (t, 1) = right t) := by
  obtain ⟨H⟩ := h
  refine ⟨squareHomotopyDesc H, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [← squareDiagonalParam_zero_leftHalf s, squareHomotopyDesc_apply, H.apply_zero]
    exact path_trans_intervalLeftHalf bottom right s
  · intro s
    rw [← squareDiagonalParam_one_rightHalf s, squareHomotopyDesc_apply, H.apply_one]
    exact path_trans_intervalRightHalf left top s
  · intro t
    rw [← squareDiagonalParam_one_leftHalf t, squareHomotopyDesc_apply, H.apply_one]
    exact path_trans_intervalLeftHalf left top t
  · intro t
    rw [← squareDiagonalParam_zero_rightHalf t, squareHomotopyDesc_apply, H.apply_zero]
    exact path_trans_intervalRightHalf bottom right t

theorem square_boundary_homotopic_iff {X : Type*} [TopologicalSpace X]
    {a b c d : X} (bottom : Path a b) (top : Path c d)
    (left : Path a c) (right : Path b d) :
    (bottom.trans right).Homotopic (left.trans top) ↔
      ∃ F : C(unitInterval × unitInterval, X),
        (∀ s, F (0, s) = bottom s) ∧ (∀ s, F (1, s) = top s) ∧
        (∀ t, F (t, 0) = left t) ∧ (∀ t, F (t, 1) = right t) := by
  constructor
  · exact exists_square_of_boundary_homotopic bottom top left right
  · rintro ⟨F, hbottom, htop, hleft, hright⟩
    exact square_boundary_homotopic bottom top left right F hbottom htop hleft hright

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SquareFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubicalBoundaryFilling.lean ======
section


noncomputable section
open scoped unitInterval
namespace DifferentialGeometry.Topology
variable {N X : Type*} [TopologicalSpace X] [DecidableEq N] {x : X}

theorem genLoop_transAt_homotopic_of_group_eq [Nonempty N]
    (i : N) (a b c d : GenLoop N X x)
    (h : ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦d⟧ ⟦a⟧ =
      ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦b⟧ ⟦c⟧) :
    GenLoop.Homotopic (GenLoop.transAt i a d) (GenLoop.transAt i c b) := by
  rw [HomotopyGroup.mul_spec (i := i), HomotopyGroup.mul_spec (i := i)] at h
  exact Quotient.exact h

theorem exists_square_of_homotopyGroup_mul_eq_mul [Nonempty N]
    (i : N) (a b c d : GenLoop N X x)
    (h : ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦d⟧ ⟦a⟧ =
      ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦b⟧ ⟦c⟧) :
    ∃ F : C(unitInterval × unitInterval, GenLoop {j : N // j ≠ i} X x),
      (∀ t, F (0, t) = GenLoop.toLoop i a t) ∧
      (∀ t, F (1, t) = GenLoop.toLoop i b t) ∧
      (∀ t, F (t, 0) = GenLoop.toLoop i c t) ∧
      (∀ t, F (t, 1) = GenLoop.toLoop i d t) := by
  apply exists_square_of_boundary_homotopic
  have hloop := GenLoop.homotopicTo i (genLoop_transAt_homotopic_of_group_eq i a b c d h)
  rwa [← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from,
    ← GenLoop.fromLoop_trans_toLoop, GenLoop.to_from] at hloop

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubicalBoundaryFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/TetrahedronFill.lean ======
section


noncomputable section
open scoped unitInterval
open Convexity.StdSimplex

namespace DifferentialGeometry.Topology
variable {X : Type*} [TopologicalSpace X] {x : X}

private abbrev Other := {j : Fin 2 // j ≠ 0}

private theorem other_eq (j : Other) : j = ⟨1, by decide⟩ := by
  apply Subtype.ext
  have h := j.property
  rcases j with ⟨j, hj⟩
  fin_cases j <;> simp_all

private def joinFaceLoop (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) : GenLoop (Fin 2) X x :=
  GenLoop.congr x (Equiv.swap (0 : Fin 2) 1) (Simplex.triangleGenLoop g x hg)

private def joinReverseFaceLoop (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) : GenLoop (Fin 2) X x :=
  ⟨⟨fun v => g (Simplex.triangleJoinReverse (v 1, v 0)), by fun_prop⟩, by
    rintro v ⟨i, hi⟩
    apply hg
    fin_cases i
    · change v 0 = 0 ∨ v 0 = 1 at hi
      rcases hi with h | h
      · refine ⟨1, ?_⟩
        change (1 - (v 1 : ℝ)) * (v 0 : ℝ) = 0
        simp [h]
      · refine ⟨0, ?_⟩
        change (1 - (v 1 : ℝ)) * (1 - (v 0 : ℝ)) = 0
        simp [h]
    · change v 1 = 0 ∨ v 1 = 1 at hi
      rcases hi with h | h
      · refine ⟨2, ?_⟩
        change (v 1 : ℝ) = 0
        simp [h]
      · refine ⟨0, ?_⟩
        change (1 - (v 1 : ℝ)) * (1 - (v 0 : ℝ)) = 0
        simp [h]⟩

private theorem joinReverseFaceLoop_homotopic (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) :
    GenLoop.Homotopic (joinReverseFaceLoop g hg) (Simplex.triangleGenLoop g x hg) := by
  refine ⟨{
    toContinuousMap := (Simplex.triangleJoinReverseHomotopyRel g hg).toContinuousMap.comp
      ⟨fun p => (p.1, p.2 1, p.2 0), by fun_prop⟩
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro v
    exact (Simplex.triangleJoinReverseHomotopyRel g hg).apply_zero (v 1, v 0)
  · intro v
    exact (Simplex.triangleJoinReverseHomotopyRel g hg).apply_one (v 1, v 0)
  · intro t v hv
    have hb : (v 1, v 0) ∈ {p : unitInterval × unitInterval |
        p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1} := by
      obtain ⟨j, hj⟩ := hv
      fin_cases j
      · exact Or.inr (Or.inr hj)
      · rcases hj with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    exact (Simplex.triangleJoinReverseHomotopyRel g hg).eq_fst t hb

private theorem joinFaceLoop_apply (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) (t u : unitInterval) :
    GenLoop.toLoop 0 (joinFaceLoop g hg) u (fun _ : Other => t) =
      g (Simplex.triangleJoin (t, u)) := by
  change g (Simplex.triangleJoin
    ((Cube.insertAt (0 : Fin 2) (u, fun _ : Other => t)) ((Equiv.swap (0 : Fin 2) 1) 0),
      (Cube.insertAt (0 : Fin 2) (u, fun _ : Other => t)) ((Equiv.swap (0 : Fin 2) 1) 1))) = _
  simp

private theorem joinReverseFaceLoop_apply (g : C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ p ∈ Simplex.boundary (Fin 3), g p = x) (t u : unitInterval) :
    GenLoop.toLoop 0 (joinReverseFaceLoop g hg) u (fun _ : Other => t) =
      g (Simplex.triangleJoinReverse (t, u)) := by
  change g (Simplex.triangleJoinReverse
    ((Cube.insertAt (0 : Fin 2) (u, fun _ : Other => t)) 1,
      (Cube.insertAt (0 : Fin 2) (u, fun _ : Other => t)) 0)) = _
  simp

private theorem triangleJoinReverse_surjective : Function.Surjective Simplex.triangleJoinReverse := by
  intro p
  have hsum : p.val 0 + p.val 1 + p.val 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using p.property.2
  let s : unitInterval := ⟨p.val 2, p.property.1 2, by linarith [p.property.1 0, p.property.1 1]⟩
  let t : unitInterval := ⟨p.val 1 / (p.val 0 + p.val 1),
    unitInterval.div_mem (p.property.1 1) (add_nonneg (p.property.1 0) (p.property.1 1))
      (by linarith [p.property.1 0])⟩
  have hst : (1 - (s : ℝ)) * (t : ℝ) = p.val 1 := by
    have hs : 1 - (s : ℝ) = p.val 0 + p.val 1 := by dsimp [s]; linarith
    rw [hs]
    by_cases h : p.val 0 + p.val 1 = 0
    · have hz : p.val 1 = 0 := by linarith [p.property.1 0, p.property.1 1]
      simp [t, hz]
    · exact mul_div_cancel₀ _ h
  refine ⟨(s,t), ?_⟩
  apply Subtype.ext
  funext i
  fin_cases i
  · change (1 - (s : ℝ)) * (1 - (t : ℝ)) = p.val 0
    rw [mul_sub, mul_one, hst]
    dsimp [s]
    linarith
  · exact hst
  · rfl


private def loopFamilyCube (F : C(unitInterval × unitInterval, GenLoop Other X x)) :
    C(unitInterval × unitInterval × unitInterval, X) :=
  ⟨fun p => F (p.2.1, p.2.2) (fun _ : Other => p.1), by fun_prop⟩

private theorem loopFamilyCube_zero (F : C(unitInterval × unitInterval, GenLoop Other X x))
    (t u : unitInterval) : loopFamilyCube F (0,t,u) = x :=
  GenLoop.boundary _ _ ⟨⟨1, by decide⟩, Or.inl rfl⟩

private theorem loopFamilyCube_one (F : C(unitInterval × unitInterval, GenLoop Other X x))
    (t u : unitInterval) : loopFamilyCube F (1,t,u) = x :=
  GenLoop.boundary _ _ ⟨⟨1, by decide⟩, Or.inr rfl⟩

theorem exists_tetrahedron_extension_of_triangleGenLoop_relation
    (g : Fin 4 → C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x)
    (h : let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
      ⟦Simplex.triangleGenLoop (g i) x (hg i)⟧
      q 0 * q 2 = q 1 * q 3) :
    ∃ F : C(coordinateSet ℝ (Fin 4), X),
      ∀ (i : Fin 4) (p : coordinateSet ℝ (Fin 3)),
        F (coordinateMap i.succAbove p) = g i p := by
  let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
    ⟦Simplex.triangleGenLoop (g i) x (hg i)⟧
  change q 0 * q 2 = q 1 * q 3 at h
  have ha (i : Fin 4) : (⟦joinFaceLoop (g i) (hg i)⟧ : HomotopyGroup (Fin 2) X x) = (q i)⁻¹ :=
    homotopyGroup_swap_eq_inv _
  have hb (i : Fin 4) : (⟦joinReverseFaceLoop (g i) (hg i)⟧ : HomotopyGroup (Fin 2) X x) = q i :=
    Quotient.sound (joinReverseFaceLoop_homotopic (g i) (hg i))
  have he : ((· * ·) : _ → _ → HomotopyGroup (Fin 2) X x)
      ⟦joinReverseFaceLoop (g 2) (hg 2)⟧ ⟦joinFaceLoop (g 1) (hg 1)⟧ =
      ((· * ·) : _ → _ → HomotopyGroup (Fin 2) X x)
        ⟦joinFaceLoop (g 0) (hg 0)⟧ ⟦joinReverseFaceLoop (g 3) (hg 3)⟧ := by
    rw [ha, ha, hb, hb]
    have he := congrArg (fun z => (q 0)⁻¹ * z * (q 1)⁻¹) h
    simpa [mul_assoc, mul_comm, mul_left_comm] using he
  obtain ⟨F, hbottom, htop, hleft, hright⟩ :=
    exists_square_of_homotopyGroup_mul_eq_mul 0
      (joinFaceLoop (g 1) (hg 1)) (joinFaceLoop (g 0) (hg 0))
      (joinReverseFaceLoop (g 3) (hg 3)) (joinReverseFaceLoop (g 2) (hg 2)) he
  let G := loopFamilyCube F
  have hzero : ∀ t u v, G (0,t,u) = G (0,t,v) :=
    fun t u v => (loopFamilyCube_zero F t u).trans (loopFamilyCube_zero F t v).symm
  have hone : ∀ t u v, G (1,t,u) = G (1,v,u) :=
    fun t u v => (loopFamilyCube_one F t u).trans (loopFamilyCube_one F v u).symm
  let K := Simplex.tetrahedronJoinDesc G hzero hone
  have hk (p : unitInterval × unitInterval × unitInterval) :
      K (Simplex.tetrahedronJoin p) = G p := Simplex.tetrahedronJoinDesc_apply G hzero hone p
  have h0 (s u : unitInterval) : G (s,1,u) = g 0 (Simplex.triangleJoin (s,u)) := by
    change F (1,u) (fun _ : Other => s) = _
    rw [htop]
    exact joinFaceLoop_apply (g 0) (hg 0) s u
  have h1 (s u : unitInterval) : G (s,0,u) = g 1 (Simplex.triangleJoin (s,u)) := by
    change F (0,u) (fun _ : Other => s) = _
    rw [hbottom]
    exact joinFaceLoop_apply (g 1) (hg 1) s u
  have h2 (s t : unitInterval) : G (s,t,1) = g 2 (Simplex.triangleJoinReverse (s,t)) := by
    change F (t,1) (fun _ : Other => s) = _
    rw [hright]
    exact joinReverseFaceLoop_apply (g 2) (hg 2) s t
  have h3 (s t : unitInterval) : G (s,t,0) = g 3 (Simplex.triangleJoinReverse (s,t)) := by
    change F (t,0) (fun _ : Other => s) = _
    rw [hleft]
    exact joinReverseFaceLoop_apply (g 3) (hg 3) s t
  refine ⟨K, ?_⟩
  intro i p
  fin_cases i
  · obtain ⟨⟨s,u⟩, rfl⟩ := Simplex.triangleJoin_surjective p
    change K (coordinateMap (0 : Fin 4).succAbove (Simplex.triangleJoin (s,u))) = g 0 _
    rw [← Simplex.tetrahedronJoin_middle_one, hk, h0]
  · obtain ⟨⟨s,u⟩, rfl⟩ := Simplex.triangleJoin_surjective p
    change K (coordinateMap (1 : Fin 4).succAbove (Simplex.triangleJoin (s,u))) = g 1 _
    rw [← Simplex.tetrahedronJoin_middle_zero, hk, h1]
  · obtain ⟨⟨s,t⟩, rfl⟩ := triangleJoinReverse_surjective p
    change K (coordinateMap (2 : Fin 4).succAbove (Simplex.triangleJoinReverse (s,t))) = g 2 _
    rw [← Simplex.tetrahedronJoin_last_one, hk, h2]
  · obtain ⟨⟨s,t⟩, rfl⟩ := triangleJoinReverse_surjective p
    change K (coordinateMap (3 : Fin 4).succAbove (Simplex.triangleJoinReverse (s,t))) = g 3 _
    rw [← Simplex.tetrahedronJoin_last_zero, hk, h3]

theorem exists_tetrahedron_extension_iff_triangleGenLoop_relation
    (g : Fin 4 → C(coordinateSet ℝ (Fin 3), X))
    (hg : ∀ i, ∀ p ∈ Simplex.boundary (Fin 3), g i p = x) :
    (∃ F : C(coordinateSet ℝ (Fin 4), X),
      ∀ (i : Fin 4) (p : coordinateSet ℝ (Fin 3)),
        F (coordinateMap i.succAbove p) = g i p) ↔
      (let q : Fin 4 → HomotopyGroup (Fin 2) X x := fun i =>
        ⟦Simplex.triangleGenLoop (g i) x (hg i)⟧;
        q 0 * q 2 = q 1 * q 3) := by
  constructor
  · rintro ⟨F, hF⟩
    have hskel : ∀ p : Simplex.tetrahedronOneSkeleton, F p.val = x := by
      intro p
      obtain ⟨i, q, hq⟩ := Simplex.exists_faceBoundaryIntoTetrahedronOneSkeleton_eq p
      have hmap : coordinateMap i.succAbove q.val = p.val := congrArg Subtype.val hq
      rw [← hmap, hF]
      exact hg i q.val q.property
    have hrel := triangleGenLoop_tetrahedron_face_relation F hskel
    have hgi (i : Fin 4) :
        g i = F.comp ⟨coordinateMap i.succAbove, continuous_coordinateMap i.succAbove⟩ := by
      ext p
      exact (hF i p).symm
    simpa only [hgi] using hrel
  · intro h
    exact exists_tetrahedron_extension_of_triangleGenLoop_relation g hg h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/TetrahedronFill.lean ======
