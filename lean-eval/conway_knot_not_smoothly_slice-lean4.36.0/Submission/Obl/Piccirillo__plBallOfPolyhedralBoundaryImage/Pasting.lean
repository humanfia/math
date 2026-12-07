-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/Pasting.lean.
import Mathlib

open Set Topology

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Quotient maps with the same fibers identify their targets, with prescribed
values on all representatives. -/
theorem homeomorph_of_fibers {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : C(X,Y)) (r : C(X,Z)) (hp : IsQuotientMap p) (hr : IsQuotientMap r)
    (h : ∀ x y, p x = p y ↔ r x = r y) : ∃ e : Y ≃ₜ Z, ∀ x, e (p x) = r x := by
  let v := Homeomorph.Quotient.congrRight (r := Setoid.ker p) (r' := Setoid.ker r) h
  refine ⟨(hp.homeomorph.symm.trans v).trans hr.homeomorph, fun x => ?_⟩
  have he : hp.homeomorph.symm (p x) = Quotient.mk (Setoid.ker p) x := hp.homeomorph.symm_apply_eq.mpr rfl
  change hr.homeomorph (v (hp.homeomorph.symm (p x))) = r x
  rw [he]
  rfl

/-- A finite family of compact charts whose identifications agree descends to
a homeomorphism of their unions. -/
theorem paste_compact_family {ι X Y : Type*} [Finite ι] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] (D : ι → Set X) (P : ι → Set Y)
    (hc : ∀ i, IsCompact (D i)) (d : ∀ i, D i ≃ₜ P i)
    (h : ∀ i j (x : D i) (y : D j), x.val = y.val ↔ (d i x).val = (d j y).val) :
    ∃ q : (⋃ i, D i : Set X) ≃ₜ (⋃ i, P i : Set Y), ∀ i (x : D i),
      (q ⟨x.val, mem_iUnion_of_mem i x.2⟩).val = (d i x).val := by
  let _ (i : ι) : CompactSpace (D i) := isCompact_iff_compactSpace.mp (hc i)
  let p : C((i : ι) × D i, ⋃ i, D i) :=
    ⟨fun z => inclusion (subset_iUnion D z.1) z.2, continuous_sigma fun _ => continuous_inclusion _⟩
  let r : C((i : ι) × D i, ⋃ i, P i) :=
    ⟨fun z => inclusion (subset_iUnion P z.1) (d z.1 z.2),
      continuous_sigma fun i => (continuous_inclusion (subset_iUnion P i)).comp (d i).continuous⟩
  have hp : Function.Surjective p := by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨⟨i,⟨x,hi⟩⟩, rfl⟩
  have hr : Function.Surjective r := by
    rintro ⟨y,hy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    let z : P i := ⟨y,hi⟩
    exact ⟨⟨i,(d i).symm z⟩, congrArg (inclusion (subset_iUnion P i)) ((d i).apply_symm_apply z)⟩
  obtain ⟨q,hq⟩ := homeomorph_of_fibers p r (.of_surjective_continuous hp p.continuous)
    (.of_surjective_continuous hr r.continuous) (fun x y => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact h x.1 y.1 x.2 y.2)
  exact ⟨q, fun i x => congrArg Subtype.val (hq ⟨i,x⟩)⟩

/-- Glue two charts of compact sets that identify the same points on the overlap.
The resulting homeomorphism has exactly the original values on each piece. -/
theorem paste_compact_charts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {D E : Set X} {P Q : Set Y}
    (hD : IsCompact D) (hE : IsCompact E) (d : D ≃ₜ P) (e : E ≃ₜ Q)
    (hde : ∀ (x : D) (y : E), x.val = y.val ↔ (d x).val = (e y).val) :
    ∃ q : (D ∪ E : Set X) ≃ₜ (P ∪ Q : Set Y),
      (∀ x : D, (q ⟨x.val, Or.inl x.2⟩).val = (d x).val) ∧
      (∀ y : E, (q ⟨y.val, Or.inr y.2⟩).val = (e y).val) := by
  let i₀ : D → (D ∪ E : Set X) := inclusion subset_union_left
  let i₁ : E → (D ∪ E : Set X) := inclusion subset_union_right
  let j₀ : P → (P ∪ Q : Set Y) := inclusion subset_union_left
  let j₁ : Q → (P ∪ Q : Set Y) := inclusion subset_union_right
  let p : C(D ⊕ E, (D ∪ E : Set X)) :=
    ⟨Sum.elim i₀ i₁, (continuous_inclusion _).sumElim (continuous_inclusion _)⟩
  let r : C(D ⊕ E, (P ∪ Q : Set Y)) :=
    ⟨Sum.elim (j₀ ∘ d) (j₁ ∘ e), ((continuous_inclusion _).comp d.continuous).sumElim
      ((continuous_inclusion _).comp e.continuous)⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
  have hp : Function.Surjective p := by
    rintro ⟨x,hx|hx⟩
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  have hr : Function.Surjective r := by
    rintro ⟨y,hy|hy⟩
    · exact ⟨Sum.inl (d.symm ⟨y,hy⟩), congrArg j₀ (d.apply_symm_apply _)⟩
    · exact ⟨Sum.inr (e.symm ⟨y,hy⟩), congrArg j₁ (e.apply_symm_apply _)⟩
  have hrel (a b : D ⊕ E) : p a = p b ↔ r a = r b := by
    simp only [Subtype.ext_iff]
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        change x.val = y.val ↔ (d x).val = (d y).val
        exact Subtype.coe_injective.eq_iff.trans (d.injective.eq_iff.symm.trans Subtype.ext_iff)
      | inr y => exact hde x y
    | inr x =>
      cases b with
      | inl y => exact eq_comm.trans ((hde y x).trans eq_comm)
      | inr y =>
        change x.val = y.val ↔ (e x).val = (e y).val
        exact Subtype.coe_injective.eq_iff.trans (e.injective.eq_iff.symm.trans Subtype.ext_iff)
  obtain ⟨q,hq⟩ := homeomorph_of_fibers p r (.of_surjective_continuous hp p.continuous)
    (.of_surjective_continuous hr r.continuous) hrel
  exact ⟨q, fun x => congrArg Subtype.val (hq (.inl x)), fun y => congrArg Subtype.val (hq (.inr y))⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
