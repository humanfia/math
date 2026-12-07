-- Adapted from this LOT tree, root (x0440), 5ccee48a, Submission/Obl/Root/RectangleContinuation.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PeriodicSheet
import Mathlib.Topology.UrysohnsLemma

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.RectangleContinuation

open Set Metric Topology
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PeriodicSheet

abbrev Square := unitInterval × unitInterval

theorem square_fixed (f : C(Square,Square)) : ∃ p, f p = p := by
  let cap : C(Plane,Square) := ⟨fun z => (clamp z.1,clamp z.2),by fun_prop⟩
  let inc : C(Square,Plane) := ⟨fun p => (p.1.val,p.2.val),by fun_prop⟩
  have section_eq (p : Square) : cap (inc p) = p :=
    Prod.ext (Set.projIcc_of_mem zero_le_one p.1.property) (Set.projIcc_of_mem zero_le_one p.2.property)
  obtain ⟨z,h⟩ := fixed_of_compact_image (inc.comp (f.comp cap)) inc
    (fun z => ⟨f (cap z),rfl⟩)
  exact ⟨cap z,(section_eq _).symm.trans (congrArg cap h)⟩

/-- The two-dimensional intermediate value theorem, with weak signs on the
four edges of the parameter square. -/
theorem miranda (X Y : C(Square,ℝ)) (left : ∀ t, 0 ≤ X (0,t)) (right : ∀ t, X (1,t) ≤ 0)
    (bottom : ∀ t, 0 ≤ Y (t,0)) (top : ∀ t, Y (t,1) ≤ 0) : ∃ p, X p = 0 ∧ Y p = 0 := by
  let f : C(Square,Square) := ⟨fun p => (clamp (p.1.val+X p),clamp (p.2.val+Y p)),by fun_prop⟩
  obtain ⟨⟨s,t⟩,eq⟩ := square_fixed f
  refine ⟨(s,t),clamp_fixed s _ (congrArg (fun p : Square => p.1.val) eq) ?_ ?_,
    clamp_fixed t _ (congrArg (fun p : Square => p.2.val) eq) ?_ ?_⟩
  · rintro rfl; exact left _
  · rintro rfl; exact right _
  · rintro rfl; exact bottom _
  · rintro rfl; exact top _

private theorem finite_clopen_neighborhood {X : Type*} [TopologicalSpace X] {A B : Set X}
    (ha : IsCompact A)
    (localCover : ∀ x ∈ A, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ Disjoint U B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  choose U op contains avoids using fun x : A => localCover x.val x.property
  obtain ⟨N,covers⟩ := ha.elim_finite_subcover U (fun x => (op x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,contains _⟩)
  exact ⟨_,N.finite_toSet.isClopen_biUnion (fun i _ => op i),covers,
    Set.disjoint_left.mpr fun x hx hB => by
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
      exact Set.disjoint_left.mp (avoids i) hi hB⟩

/-- Separate two compact sets when no connected component meets both. -/
theorem separate_components {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A B : Set X} (ha : IsCompact A) (hb : IsCompact B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, y ∉ connectedComponent x) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  apply finite_clopen_neighborhood ha
  intro x hx
  have localSep (y : X) (hy : y ∈ B) : ∃ V : Set X, IsClopen V ∧ y ∈ V ∧ Disjoint V {x} := by
    have h := sep x hx y hy
    rw [connectedComponent_eq_iInter_isClopen] at h
    simp only [mem_iInter,not_forall] at h
    obtain ⟨⟨C,hC,hxC⟩,hyC⟩ := h
    exact ⟨Cᶜ,hC.compl,hyC,Set.disjoint_singleton_right.mpr (not_not_intro hxC)⟩
  obtain ⟨V,hV,sub,avoid⟩ := finite_clopen_neighborhood hb localSep
  exact ⟨Vᶜ,hV.compl,Set.disjoint_singleton_right.mp avoid,
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₁ (sub h₂)⟩

/-- The zero set of a continuous sign-changing family contains a compact
connected subset running all the way from the left edge to the right edge. -/
theorem crossing_zero_set (f : C(Square,ℝ)) (bottom : ∀ t, 0 ≤ f (t,0)) (top : ∀ t, f (t,1) ≤ 0) :
    ∃ C : Set Square, IsCompact C ∧ IsConnected C ∧ (∀ p ∈ C, f p = 0) ∧
      (∃ t, (0,t) ∈ C) ∧ ∃ t, (1,t) ∈ C := by
  classical
  let Z : Set Square := {p | f p = 0}
  have closed : IsClosed Z := isClosed_eq f.continuous continuous_const
  let : CompactSpace Z := isCompact_iff_compactSpace.mp closed.isCompact
  let L : Set Square := {p | p.1 = 0}
  let R : Set Square := {p | p.1 = 1}
  have cL : IsClosed L := isClosed_eq continuous_fst continuous_const
  have cR : IsClosed R := isClosed_eq continuous_fst continuous_const
  let A : Set Z := Subtype.val ⁻¹' L
  let B : Set Z := Subtype.val ⁻¹' R
  by_cases cross : ∃ x ∈ A, ∃ y ∈ B, y ∈ connectedComponent x
  · obtain ⟨x,hx,y,hy,conn⟩ := cross
    let C := Subtype.val '' connectedComponent x
    refine ⟨C,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨z,_,rfl⟩; exact z.property
    · refine ⟨x.val.2,x,mem_connectedComponent,Prod.ext ?_ rfl⟩
      exact hx
    · refine ⟨y.val.2,y,conn,Prod.ext ?_ rfl⟩
      exact hy
  · have never (x : Z) (hx : x ∈ A) (y : Z) (hy : y ∈ B) : y ∉ connectedComponent x :=
      fun h => cross ⟨x,hx,y,hy,h⟩
    obtain ⟨U,cl,aa,bb⟩ := separate_components (cL.preimage continuous_subtype_val).isCompact
      (cR.preimage continuous_subtype_val).isCompact never
    let left := L ∪ Subtype.val '' U
    let right := R ∪ Subtype.val '' Uᶜ
    have hleft : IsClosed left := cL.union (cl.isClosed.isCompact.image continuous_subtype_val).isClosed
    have hright : IsClosed right := cR.union (cl.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
    have sep : Disjoint left right := by
      refine Set.disjoint_left.mpr ?_
      intro p hl hr
      rcases hl with hl | ⟨z,hz,rfl⟩
      · rcases hr with hr | ⟨z,hz,rfl⟩
        · exact (zero_ne_one : (0 : unitInterval) ≠ 1) ((show p.1 = 0 from hl).symm.trans hr)
        · exact hz (aa hl)
      · rcases hr with hr | ⟨v,hv,eq⟩
        · exact Set.disjoint_left.mp bb hz hr
        · exact hv ((Subtype.ext eq : v = z) ▸ hz)
    obtain ⟨g,hg₀,hg₁,_⟩ := exists_continuous_zero_one_of_isClosed hleft hright sep
    let test : C(Square,ℝ) := ⟨fun p => 1 - 2*g p,by fun_prop⟩
    have pos {p : Square} (h : p ∈ left) : test p = 1 := by
      change 1-2*g p = 1
      rw [show g p = 0 from hg₀ h]
      norm_num
    have neg {p : Square} (h : p ∈ right) : test p = -1 := by
      change 1-2*g p = -1
      rw [show g p = 1 from hg₁ h]
      norm_num
    have west (t : unitInterval) : 0 ≤ test (0,t) := by
      rw [pos (p := (0,t)) (Or.inl rfl)]
      norm_num
    have east (t : unitInterval) : test (1,t) ≤ 0 := by
      rw [neg (p := (1,t)) (Or.inl rfl)]
      norm_num
    obtain ⟨p,zero,value⟩ := miranda test f west east bottom top
    let z : Z := ⟨p,value⟩
    by_cases inU : z ∈ U
    · have := pos (Or.inr (mem_image_of_mem Subtype.val inU))
      change test p = 1 at this
      linarith
    · have := neg (Or.inr (mem_image_of_mem Subtype.val (show z ∈ Uᶜ from inU)))
      change test p = -1 at this
      linarith

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.RectangleContinuation
