-- Adapted from: here:o004
import Submission.Lib.RelativeGraphBraiding.EdgeSwing
import Submission.Lib.KirbyIsotopy.Triangle
import Submission.Lib.MarkedHandles
import Submission.Lib.PolygonRounding.RoundFamily

namespace Submission.Lib.RelativeGraphBraiding

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Lib.KnotTrace (Plane)
open TriangleVisibility

noncomputable section

private abbrev project : R3 →ᵃ[ℝ] Plane := horizontal.toLinearMap.toAffineMap

/-- The increasing order of the cut parameters is the order of all spatial points
on the original edge. A cut point in a closed piece must be one of its endpoints. -/
theorem EdgeCuts.vertex_on_piece {ι : Type*} {first last : ι → R3} {a b : R3}
    (C : EdgeCuts first last a b) (hne : a ≠ b) (j : Fin (C.size+1)) (i : Fin C.size)
    (hy : C.point j ∈ segment ℝ (C.point i.castSucc) (C.point i.succ)) :
    j = i.castSucc ∨ j = i.succ := by
  change lineMap a b (C.parameter j) ∈ segment ℝ (lineMap a b _) (lineMap a b _) at hy
  rw [← image_segment ℝ (lineMap a b), segment_eq_Icc (C.increasing.monotone i.castSucc_le_succ)] at hy
  obtain ⟨t,ht,eq⟩ := hy
  obtain rfl := lineMap_injective (k := ℝ) hne eq
  have lo := C.increasing.le_iff_le.mp ht.1
  have hi := C.increasing.le_iff_le.mp ht.2
  change i.val ≤ j.val at lo
  change j.val ≤ i.val+1 at hi
  rcases eq_or_ne j.val i.val with he | he
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Fin.ext (by change j.val = i.val+1; omega))

theorem EdgeCuts.piece_intersection {ι : Type*} {first last : ι → R3} {a b : R3}
    (C : EdgeCuts first last a b) (hne : a ≠ b) {i j : Fin C.size} (ne : j ≠ i) :
    segment ℝ (C.point j.castSucc) (C.point j.succ) ∩ segment ℝ (C.point i.castSucc) (C.point i.succ) ⊆
      {C.point i.castSucc, C.point i.succ} := by
  intro x ⟨hj,hi⟩
  have rep (k : Fin C.size) : segment ℝ (C.point k.castSucc) (C.point k.succ) =
      (lineMap a b) '' Icc (C.parameter k.castSucc) (C.parameter k.succ) := by
    rw [← segment_eq_Icc (C.increasing.monotone k.castSucc_le_succ),image_segment]
    rfl
  obtain ⟨s,hs,rfl⟩ := rep j ▸ hj
  obtain ⟨t,ht,eq⟩ := rep i ▸ hi
  obtain rfl := lineMap_injective (k := ℝ) hne eq
  rcases lt_or_gt_of_ne ne with h | h
  · have hle : j.succ ≤ i.castSucc := h
    have es := le_antisymm (hs.2.trans (C.increasing.monotone hle)) ht.1
    exact Or.inl (congrArg (lineMap a b) es)
  · have hle : i.succ ≤ j.castSucc := h
    have es := le_antisymm ht.2 ((C.increasing.monotone hle).trans hs.1)
    exact Or.inr (congrArg (lineMap a b) es)

private theorem base_disk {a b c : R3} (s t : ℝ)
    (off : signedArea (project a) (project b) (project c) ≠ 0) {x : R3}
    (hx : x ∈ convexHull ℝ ({lineMap a b s,lineMap a b t,c} : Set R3))
    (base : x ∈ segment ℝ a b) : x ∈ segment ℝ (lineMap a b s) (lineMap a b t) := by
  obtain ⟨u,hu,v,_,rfl⟩ := triangle_segments.mp hx
  obtain ⟨w,_,eq⟩ := segment_eq_image_lineMap ℝ a b ▸ base
  let A := (signedArea (project a) (project b)).comp project
  have zero (r : ℝ) : A (lineMap a b r) = 0 := by
    change signedArea (project a) (project b) (project (lineMap a b r)) = 0
    rw [project.apply_lineMap,signedArea_lineMap]
  have hh := congrArg A eq
  rw [zero,A.apply_lineMap,A.apply_lineMap,zero,zero] at hh
  simp only [lineMap_same_apply,lineMap_apply_ring,mul_zero,zero_add,eq_comm (a := (0:ℝ)),mul_eq_zero] at hh
  obtain rfl := hh.resolve_right off
  simpa only [lineMap_apply_zero] using lineMap_mem_segment ℝ (lineMap a b s) (lineMap a b t) hu

private theorem ambient_triangle {u v c : R3}
    (neg : turn (project u) (project v) < 0) (hc : signedArea (project u) (project v) (project c) ≠ 0)
    {S : Set R3} (closed : IsClosed S) (safe : S ∩ convexHull ℝ ({u,v,c} : Set R3) ⊆ {u,v}) :
    ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' segment ℝ u v = segment ℝ u c ∪ segment ℝ v c ∧
      ∀ t, EqOn (Φ.H t) id S := by
  let K := ((turn (project u) (project v))⁻¹ • (turn (project u)).toContinuousLinearMap).comp horizontal
  let A := signedArea (project u) (project v) (project c)
  let H := (A⁻¹ • (turn (project v - project u)).toContinuousLinearMap).comp horizontal
  obtain ⟨Φ,matchSides,fix⟩ := Lib.KirbyIsotopy.triangle_isotopy u v c K H (by
    change _⁻¹ * turn (project u) (horizontal (v-u)) = _
    rw [map_sub,map_sub,show turn (project u) (horizontal u) = 0 from turn_self _,sub_zero]
    exact inv_mul_cancel₀ neg.ne) (by
    change A⁻¹ * turn (project v-project u) (horizontal (v-u)) = _
    rw [map_sub,show turn (project v-project u) (horizontal v-horizontal u) = 0 from turn_self _,mul_zero])
    (by
      change A⁻¹ * turn (project v-project u) (horizontal (c-u)) = _
      rw [map_sub]
      rw [show turn (project v-project u) (horizontal c-horizontal u) = A from (signedArea_apply ..).symm]
      exact inv_mul_cancel₀ hc) closed safe
  exact ⟨Φ,matchSides.trans (congrArg (segment ℝ u c ∪ ·) (segment_symm ℝ c v)),fix⟩

/-- Compose ordered local ambient isotopies. Future source pieces and previously
completed target pieces stay in place while each intermediate move is made. -/
theorem compose_swings {n : ℕ} (A B : Fin n → Set R3) (K : Set R3)
    (step : ∀ i, ∃ Φ : TopAmbientIsotopy, (∀ t, EqOn (Φ.H t) id K) ∧ Φ.H 1 '' A i = B i ∧
      (∀ j, i < j → EqOn (Φ.H 1) id (A j)) ∧ (∀ j, j < i → EqOn (Φ.H 1) id (B j))) :
    ∃ Φ : TopAmbientIsotopy, (∀ t, EqOn (Φ.H t) id K) ∧ ∀ i, Φ.H 1 '' A i = B i := by
  have assembled (k : ℕ) (hk : k ≤ n) : ∃ Φ : TopAmbientIsotopy, (∀ t, EqOn (Φ.H t) id K) ∧
      (∀ j : Fin n, j.val < k → Φ.H 1 '' A j = B j) ∧
      (∀ j : Fin n, k ≤ j.val → EqOn (Φ.H 1) id (A j)) := by
    induction k with
    | zero => exact ⟨Lib.PolygonRounding.identityIsotopy,fun _ _ _ => rfl,by simp,fun _ _ _ _ => rfl⟩
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨F, fixed, done, untouched⟩ := ih (by omega)
      obtain ⟨G, stay, move, future, past⟩ := step i
      refine ⟨Lib.MarkedHandles.compIsotopy G F, fun t x hx => ?_,?_,?_⟩
      · change G.H t (F.H t x) = x
        rw [fixed t hx, id_eq,stay t hx,id_eq]
      · intro j hj
        change (G.H 1 ∘ F.H 1) '' A j = _
        rw [image_comp]
        by_cases old : j.val < k
        · rw [done j old, image_congr (past j old), image_id]
        · have eq : j = i := Fin.ext (by change j.val = k; omega)
          subst j
          rw [image_congr (untouched i le_rfl), image_id, move]
      · intro j hj x hx
        change G.H 1 (F.H 1 x) = x
        rw [untouched j (by omega) hx,id_eq,future j (show i < j from hj) hx,id_eq]
  obtain ⟨Φ,fix,done,_⟩ := assembled n le_rfl
  exact ⟨Φ,fix,fun i => done i i.isLt⟩

/-- Braid a whole negative edge by one ambient isotopy relative to every fixed
obstacle, preserving a neighborhood of any compact obstacle subset off the source edge. Each original subedge has its own two forward sides, and every cut
vertex is fixed throughout. This also works for the common exterior of two
different local saddle resolutions. -/
theorem EdgeCuts.ambient_swing_near {ι : Type*} [Finite ι] {first last : ι → R3} {a b : R3}
    (C : EdgeCuts first last a b) (neg : turn (project a) (project b) < 0)
    (attached : ∀ j, segment ℝ (first j) (last j) ∩ segment ℝ a b ⊆ {a,b})
    {P : Set R3} (hP : IsCompact P) (support : P ⊆ ⋃ j, segment ℝ (first j) (last j))
    (disjoint : Disjoint P (segment ℝ a b))
    (q : Fin C.size → Plane) (forward : C.Forward q) :
    ∃ (c : Fin C.size → R3) (Φ : TopAmbientIsotopy) (U : Set R3),
      IsOpen U ∧ P ⊆ U ∧ (∀ t, EqOn (Φ.H t) id U) ∧ (∀ i, project (c i) = q i) ∧
      (∀ t j, EqOn (Φ.H t) id (segment ℝ (first j) (last j))) ∧
      (∀ t j, Φ.H t (C.point j) = C.point j) ∧ ∀ i : Fin C.size,
      Φ.H 1 '' segment ℝ (C.point i.castSucc) (C.point i.succ) =
        segment ℝ (C.point i.castSucc) (c i) ∪ segment ℝ (C.point i.succ) (c i) := by
  classical
  obtain ⟨c,proj,clear⟩ := C.swing neg q forward
  let A (i : Fin C.size) := segment ℝ (C.point i.castSucc) (C.point i.succ)
  let B (i : Fin C.size) := segment ℝ (C.point i.castSucc) (c i) ∪ segment ℝ (C.point i.succ) (c i)
  let disks := ⋃ i : Fin C.size, convexHull ℝ ({C.point i.castSucc,C.point i.succ,c i} : Set R3)
  have hdisks : IsClosed disks := isClosed_iUnion_of_finite (fun i =>
    ((by simp : ({C.point i.castSucc,C.point i.succ,c i} : Set R3).Finite).isCompact_convexHull ℝ).isClosed)
  have apart : P ⊆ disksᶜ := by
    intro x hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp (support hx)
    exact Set.disjoint_left.mp disjoint hx (C.piece_subset i ((clear i).1 j ⟨hj,hi⟩))
  obtain ⟨δ,hδ,space⟩ := hP.exists_cthickening_subset_open hdisks.isOpen_compl apart
  let K := ((⋃ j, segment ℝ (first j) (last j)) ∪ range C.point) ∪ Metric.cthickening δ P
  have closedSeg (x y : R3) : IsClosed (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (lineMap x y : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional).isClosed
  have hk : IsClosed K := ((isClosed_iUnion_of_finite (fun j => closedSeg _ _)).union
    (finite_range C.point).isClosed).union Metric.isClosed_cthickening
  have ne : project a ≠ project b := by rintro e; rw [e,turn_self] at neg; exact (lt_irrefl 0) neg
  have ne' : a ≠ b := fun h => ne (congrArg project h)
  have off (i) : signedArea (project a) (project b) (project (c i)) ≠ 0 := proj i ▸ C.off_line neg forward i
  obtain ⟨Φ,hK,images⟩ := compose_swings A B K (fun i => by
    let S := (K ∪ ⋃ j : {j // i < j}, A j.val) ∪ ⋃ j : {j // j < i}, B j.val
    have closed : IsClosed S := (hk.union (isClosed_iUnion_of_finite fun _ => closedSeg _ _)).union
      (isClosed_iUnion_of_finite fun _ => (closedSeg _ _).union (closedSeg _ _))
    have localOff : signedArea (project (C.point i.castSucc)) (project (C.point i.succ)) (project (c i)) ≠ 0 := by
      simp only [point,project.apply_lineMap,signedArea_cut]
      exact mul_ne_zero (sub_ne_zero.mpr (C.increasing i.castSucc_lt_succ).ne') (off i)
    have vertex (j : Fin (C.size+1)) (h : C.point j ∈ A i) : C.point j ∈ ({C.point i.castSucc,C.point i.succ} : Set R3) :=
      (C.vertex_on_piece ne' j i h).imp (congrArg C.point) (congrArg C.point)
    obtain ⟨G,move,fix⟩ := ambient_triangle (C.negative_piece neg i) localOff closed (by
      intro x ⟨hx,hdisk⟩
      rcases hx with ((((hx | ⟨j,rfl⟩) | hx) | hx) | hx)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        have h := (clear i).1 j ⟨hj,hdisk⟩
        have atEnd := attached j ⟨hj,C.piece_subset i h⟩
        have start : C.point 0 = a := by simp [point,C.start]
        have finish : C.point (Fin.last C.size) = b := by simp [point,C.finish]
        rcases atEnd with rfl | rfl
        · simpa only [start] using vertex 0 (start.symm ▸ h)
        · simpa only [finish] using vertex (Fin.last _) (finish.symm ▸ h)
      · exact vertex j (base_disk _ _ (off i) hdisk (C.point_mem _))
      · exact (space hx (mem_iUnion.mpr ⟨i,hdisk⟩)).elim
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact C.piece_intersection ne' j.property.ne' ⟨hj,base_disk _ _ (off i) hdisk (C.piece_subset _ hj)⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        have h := (clear i).2 j j.property ⟨hj,hdisk⟩
        rcases hj with hleft | hright
        · obtain rfl := (leg_intersection ne (off j) _ hleft (C.piece_subset i h) rfl).1
          exact vertex j.val.castSucc h
        · obtain rfl := (leg_intersection ne (off j) _ hright (C.piece_subset i h) rfl).1
          exact vertex j.val.succ h)
    exact ⟨G, (fun t x hx => fix t (Or.inl (Or.inl hx))), move,
      (fun j hj x hx => fix 1 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)))),
      (fun j hj x hx => fix 1 (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩)))⟩)
  exact ⟨c,Φ,Metric.thickening δ P,Metric.isOpen_thickening,Metric.self_subset_thickening hδ P,
    (fun t x hx => hK t (Or.inr (Metric.thickening_subset_cthickening _ _ hx))),proj,
    (fun t j x hx => hK t (Or.inl (Or.inl (mem_iUnion.mpr ⟨j,hx⟩)))),
    (fun t j => hK t (Or.inl (Or.inr (mem_range_self j)))),images⟩

/-- Braid a whole negative edge by one ambient isotopy relative to every fixed
obstacle. Each original subedge has its own two forward sides, and every cut
vertex is fixed throughout. This also works for the common exterior of two
different local saddle resolutions. -/
theorem EdgeCuts.ambient_swing {ι : Type*} [Finite ι] {first last : ι → R3} {a b : R3}
    (C : EdgeCuts first last a b) (neg : turn (project a) (project b) < 0)
    (attached : ∀ j, segment ℝ (first j) (last j) ∩ segment ℝ a b ⊆ {a,b})
    (q : Fin C.size → Plane) (forward : C.Forward q) :
    ∃ (c : Fin C.size → R3) (Φ : TopAmbientIsotopy), (∀ i, project (c i) = q i) ∧
      (∀ t j, EqOn (Φ.H t) id (segment ℝ (first j) (last j))) ∧
      (∀ t j, Φ.H t (C.point j) = C.point j) ∧ ∀ i : Fin C.size,
      Φ.H 1 '' segment ℝ (C.point i.castSucc) (C.point i.succ) =
        segment ℝ (C.point i.castSucc) (c i) ∪ segment ℝ (C.point i.succ) (c i) := by
  obtain ⟨c,Φ,_,_,_,_,result⟩ := C.ambient_swing_near neg attached (P := ∅) isCompact_empty
    (empty_subset _) (by simp) q forward
  exact ⟨c,Φ,result⟩

end
end Submission.Lib.RelativeGraphBraiding
