import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeVertexGerm

-- Adapted from o014/x0025, CellStraightening.lean. Only vertices and edges
-- are needed to transport the finite polygonal move graph.
open Set Function Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.RelativeDiskApproximation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph

abbrev regular (h : R3 → R3) : Set R3 := {x | Germ h x}

private theorem germ_of_eventuallyEq {h g : R3 → R3} {x : R3} (hh : Germ h x)
    (agree : g =ᶠ[𝓝 x] h) : Germ g x := by
  obtain ⟨F,near⟩ := hh
  refine ⟨F,?_⟩
  filter_upwards [agree,near] with y eq ⟨L,hL,el⟩
  exact ⟨L,hL,eq.trans el⟩

def SegmentStraightening : Prop :=
  ∀ (a b : R3) (h : R3 ≃ₜ R3) (U : Set R3), a ≠ b → IsOpen U →
    openSegment ℝ a b ⊆ U → Germ h a → Germ h b →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ segment ℝ a b, Germ g x

noncomputable def simplexRim (s : Finset R3) : Set R3 :=
  ⋃ v ∈ s, convexHull ℝ (s.erase v : Set R3)

private abbrev hull (s : Finset R3) := convexHull ℝ (s : Set R3)
private noncomputable def body (s : Finset R3) := hull s \ simplexRim s

private theorem avoids_face (T : SimplicialComplex ℝ R3) {s t : Finset R3}
    (hs : s ∈ T.faces) (ht : t ∈ T.faces) (no : ¬ s ⊆ t) : Disjoint (body s) (hull t) := by
  classical
  obtain ⟨v,vs,vt⟩ := Finset.not_subset.mp no
  refine disjoint_left.mpr fun x hx hy => hx.2 (mem_iUnion₂.mpr ⟨v,vs,?_⟩)
  apply convexHull_mono _ (T.inter_subset_convexHull hs ht ⟨hx.1,hy⟩)
  exact fun y ⟨ys,yt⟩ => Finset.mem_erase.mpr ⟨fun e => vt (e ▸ yt),ys⟩

/-- The relative interior of a simplex misses a subcomplex unless that
subcomplex contains the whole simplex. -/
theorem face_or_disjoint_subcomplex (T M : SimplicialComplex ℝ R3) (inc : M ≤ T)
    {s : Finset R3} (hs : s ∈ T.faces) : convexHull ℝ (s : Set R3) ⊆ M.space ∨
      Disjoint (convexHull ℝ (s : Set R3) \ simplexRim s) M.space := by
  by_cases face : s ∈ M.faces
  · exact Or.inl (M.convexHull_subset_space face)
  · refine Or.inr (disjoint_left.mpr ?_)
    intro x hx xm
    obtain ⟨t,ht,xt⟩ := SimplicialComplex.mem_space_iff.mp xm
    exact disjoint_left.mp (avoids_face T hs (inc ht)
      (fun sub => face (M.down_closed ht sub (T.nonempty_of_mem_faces hs)))) hx xt

private theorem rim_pair (a b : R3) (ne : a ≠ b) : simplexRim {a,b} = {a,b} := by
  classical
  ext x
  simp [simplexRim,ne]

private theorem cell_step (edge : SegmentStraightening)
    (s : Finset R3) (n : 0 < s.card) (card : s.card ≤ 2)
    (h : R3 ≃ₜ R3) {C U : Set R3} (hc : IsCompact C) (hf : EqOn h id Cᶜ)
    (op : IsOpen U) (sub : body s ⊆ U) (rim : simplexRim s ⊆ regular h) :
    ∃ (g : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ U ∧ EqOn g h Dᶜ ∧ hull s ⊆ regular g := by
  classical
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with one|two
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp one
    have inc : p ∈ U := sub (by simp [body,simplexRim,hull])
    obtain ⟨g,D,hd,du,gh,gp⟩ := install_vertex_germ h hc hf op inc
    exact ⟨g,D,hd,du,gh,by simpa [hull,regular] using gp⟩
  · obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp two
    rw [rim_pair _ _ ab] at rim
    have os : openSegment ℝ a b ⊆ U := by
      intro x hx
      apply sub
      rw [body,rim_pair _ _ ab]
      refine ⟨by simpa [hull,convexHull_pair] using openSegment_subset_segment ℝ a b hx,?_⟩
      rintro (rfl|hb)
      · exact ab (left_mem_openSegment_iff.mp hx)
      · exact ab (right_mem_openSegment_iff.mp ((mem_singleton_iff.mp hb) ▸ hx))
    obtain ⟨g,D,hd,du,gh,pl⟩ := edge a b h U ab op os (rim (by simp)) (rim (by simp))
    refine ⟨g,D,hd,du,gh,fun x hx => pl x ?_⟩
    simpa [hull,convexHull_pair] using hx

private def layerSpace (F : Finset (Finset R3)) : Set R3 := ⋃ s ∈ F, hull s

private theorem closed_layer (F : Finset (Finset R3)) : IsClosed (layerSpace F) :=
  (F.finite_toSet.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed

private theorem layer_mem {F : Finset (Finset R3)} {s : Finset R3} (hs : s ∈ F) :
    hull s ⊆ layerSpace F := fun _ hx => mem_iUnion₂.mpr ⟨s,hs,hx⟩

private theorem layer_insert (s : Finset R3) (F : Finset (Finset R3)) :
    layerSpace (insert s F) = hull s ∪ layerSpace F := by classical simp [layerSpace]

/-- Install all faces of one dimension. The part already straightened is
closed and gets an open neighborhood on which its values are preserved. -/
private theorem install_layer (edge : SegmentStraightening)
    (T : SimplicialComplex ℝ R3) (F : Finset (Finset R3)) {n : ℕ} (hn : 0 < n) (bound : n ≤ 2)
    (faces : ∀ s ∈ F, s ∈ T.faces ∧ s.card = n) {A : Set R3} (closed : IsClosed A)
    (meets : ∀ s ∈ F, hull s ⊆ A ∨ Disjoint (body s) A)
    (rims : ∀ s ∈ F, simplexRim s ⊆ A)
    (h : R3 ≃ₜ R3) {C : Set R3} (hc : IsCompact C) (hf : EqOn h id Cᶜ)
    (good : A ⊆ regular h) :
    ∃ (g : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ Aᶜ ∧ EqOn g h Dᶜ ∧
      A ∪ layerSpace F ⊆ regular g := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨h,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,by simpa [layerSpace] using good⟩
  | insert s F fresh ih =>
    obtain ⟨j,L,hl,la,jh,pl⟩ := ih
      (fun t ht => faces t (Finset.mem_insert_of_mem ht))
      (fun t ht => meets t (Finset.mem_insert_of_mem ht))
      (fun t ht => rims t (Finset.mem_insert_of_mem ht))
    have gs := faces s (Finset.mem_insert_self ..)
    rw [layer_insert]
    rcases meets s (Finset.mem_insert_self ..) with inside|disj
    · exact ⟨j,L,hl,la,jh,union_subset (subset_union_left.trans pl)
        (union_subset (inside.trans (subset_union_left.trans pl)) (subset_union_right.trans pl))⟩
    let old := A ∪ layerSpace F
    have avoid : body s ⊆ oldᶜ := by
      rintro x hx (ha|hOld)
      · exact disjoint_left.mp disj hx ha
      · obtain ⟨t,ht,mem⟩ := mem_iUnion₂.mp hOld
        have gt := faces t (Finset.mem_insert_of_mem ht)
        exact disjoint_left.mp (avoids_face T gs.1 gt.1 (fun sub => fresh
          ((Finset.eq_of_subset_of_card_le sub (by rw [gs.2,gt.2])) ▸ ht))) hx mem
    obtain ⟨g,K,hk,ko,gj,gpl⟩ := cell_step edge s (gs.2 ▸ hn) (gs.2 ▸ bound) j
      (hc.union hl) (fun x hx => (jh (fun e => hx (Or.inr e))).trans (hf fun e => hx (Or.inl e)))
      (closed.union (closed_layer F)).isOpen_compl avoid
      ((rims s (Finset.mem_insert_self ..)).trans (subset_union_left.trans pl))
    have keep : old ⊆ regular g := fun x hx => germ_of_eventuallyEq (pl hx)
      ((hk.isClosed.isOpen_compl.eventually_mem (fun k => ko k hx)).mono fun _ y => gj y)
    exact ⟨g,L ∪ K,hl.union hk,union_subset la (ko.trans (compl_subset_compl.mpr subset_union_left)),
      fun x hx => (gj (fun k => hx (Or.inr k))).trans (jh fun l => hx (Or.inl l)),
      union_subset (subset_union_left.trans keep) (union_subset gpl (subset_union_right.trans keep))⟩

private def skeleton (T : SimplicialComplex ℝ R3) (n : ℕ) : Set R3 :=
  {x | ∃ t ∈ T.faces, t.card ≤ n ∧ x ∈ hull t}

private theorem skeleton_closed (T : SimplicialComplex ℝ R3) (fin : T.faces.Finite) (n : ℕ) :
    IsClosed (skeleton T n) := by
  classical
  let F := fin.toFinset.filter (fun t => t.card ≤ n)
  have eq : skeleton T n = layerSpace F := by
    ext x
    simp [skeleton,layerSpace,F,and_assoc]
  exact eq ▸ closed_layer F

private theorem rim_subset_skeleton (T : SimplicialComplex ℝ R3) {s : Finset R3}
    (hs : s ∈ T.faces) {n : ℕ} (card : s.card = n+1) : simplexRim s ⊆ skeleton T n := by
  classical
  intro x hx
  obtain ⟨v,hv,mem⟩ := mem_iUnion₂.mp hx
  have pos : (s.erase v).Nonempty := by
    by_contra! empty
    simp only [empty,Finset.coe_empty,convexHull_empty,mem_empty_iff_false] at mem
  exact ⟨_,T.down_closed hs (Finset.erase_subset ..) pos,
    by rw [Finset.card_erase_of_mem hv,card]; omega,mem⟩

/-- Relative regularization through dimension one. The fixed set can be any closed set whose
intersection with the mesh is a union of faces. -/
theorem straighten_mesh_edges (edge : SegmentStraightening)
    (T : SimplicialComplex ℝ R3) (fin : T.faces.Finite) {A : Set R3} (closed : IsClosed A)
    (adapted : ∀ s ∈ T.faces, s.card ≤ 2 → convexHull ℝ (s : Set R3) ⊆ A ∨
      Disjoint (convexHull ℝ (s : Set R3) \ simplexRim s) A)
    (h : R3 ≃ₜ R3) {C : Set R3} (hc : IsCompact C) (hf : EqOn h id Cᶜ)
    (good : A ⊆ regular h) :
    ∃ (g : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ Aᶜ ∧ EqOn g h Dᶜ ∧
      ∀ s ∈ T.faces, s.card ≤ 2 → convexHull ℝ (s : Set R3) ⊆ regular g := by
  classical
  have go (n : ℕ) (bound : n ≤ 2) :
      ∃ (g : R3 ≃ₜ R3) (D : Set R3), IsCompact D ∧ D ⊆ Aᶜ ∧ EqOn g h Dᶜ ∧
        A ∪ skeleton T n ⊆ regular g := by
    induction n with
    | zero =>
      refine ⟨h,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,union_subset good ?_⟩
      rintro x ⟨s,hs,card,_⟩
      exact (T.nonempty_of_mem_faces hs).card_pos.not_ge card |>.elim
    | succ n ih =>
      obtain ⟨j,L,hl,la,jh,jpl⟩ := ih (by omega)
      let F := fin.toFinset.filter (fun s => s.card = n+1)
      have faces (s) : s ∈ F ↔ s ∈ T.faces ∧ s.card = n+1 := by simp [F]
      have meet (s) (hs : s ∈ F) : hull s ⊆ A ∪ skeleton T n ∨ Disjoint (body s) (A ∪ skeleton T n) := by
        obtain ⟨st,sc⟩ := (faces _).mp hs
        rcases adapted s st (sc ▸ bound) with sa|sa
        · exact Or.inl (sa.trans subset_union_left)
        · refine Or.inr (disjoint_union_right.mpr ⟨sa,disjoint_left.mpr ?_⟩)
          rintro x hx ⟨t,tt,tc,xt⟩
          exact disjoint_left.mp (avoids_face T st tt (fun sub => by
            have := Finset.card_le_card sub; omega)) hx xt
      obtain ⟨g,K,hk,ko,gj,gpl⟩ := install_layer edge T F (Nat.succ_pos n) bound
        (fun s hs => (faces s).mp hs) (closed.union (skeleton_closed T fin n)) meet
        (fun s hs => (rim_subset_skeleton T ((faces s).mp hs).1 ((faces s).mp hs).2).trans subset_union_right)
        j (hc.union hl) (fun x hx => (jh (fun l => hx (Or.inr l))).trans (hf fun c => hx (Or.inl c))) jpl
      refine ⟨g,L ∪ K,hl.union hk,union_subset la (ko.trans (compl_subset_compl.mpr subset_union_left)),
        fun x hx => (gj (fun k => hx (Or.inr k))).trans (jh fun l => hx (Or.inl l)),?_⟩
      rintro x (xa|⟨s,st,sc,xs⟩)
      · exact gpl (Or.inl (Or.inl xa))
      · rcases Nat.lt_or_ge s.card (n+1) with lt|ge
        · exact gpl (Or.inl (Or.inr ⟨s,st,by omega,xs⟩))
        · exact gpl (Or.inr (layer_mem ((faces s).mpr ⟨st,sc.antisymm ge⟩) xs))
  obtain ⟨g,D,hd,da,gh,pl⟩ := go 2 le_rfl
  exact ⟨g,D,hd,da,gh,fun s st sc x xs => pl (Or.inr ⟨s,st,sc,xs⟩)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph
