-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/JordanBoundaries.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamCrossing

open Set Classical
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanPieces

variable {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)

theorem Partition.inside_sub {J : Set Plane} (mem : J ∈ d.rims) : inside J ⊆ inside C :=
  fun _ hx => (d.cover.subset (mem_iUnion₂.mpr ⟨J,mem,hx⟩)).1

theorem Partition.body_sub {J : Set Plane} (mem : J ∈ d.rims) (cur : IsJordanCurve C) :
    J ∪ inside J ⊆ C ∪ inside C := by
  have cl := closure_mono (d.inside_sub mem)
  rw [(IsRegionOf.inside J).closure_eq (jordan_curve_theorem (d.jordan J mem)),
    (IsRegionOf.inside C).closure_eq (jordan_curve_theorem cur),union_comm (inside J),
    union_comm (inside C)] at cl
  exact cl

/-- Even at a slit endpoint, a tile containing the point contains the
entire slit. The multiplicity there is exactly two. -/
theorem Partition.full_cut_of_point {P : Set Plane} {p q : Plane} (proper : IsCrosscut C P p q)
    (mem : P ∈ cuts) (apart : ∀ Q ∈ cuts, Q ≠ P → Disjoint P Q) {x : Plane} (hx : x ∈ P)
    {J : Set Plane} (member : J ∈ d.rims) (hit : x ∈ J) : P ⊆ J := by
  obtain ⟨L,l,R,r,ne,pL,pR,_⟩ := d.cut_sides proper mem apart
  have cut : cuts.filter (x ∈ ·) = {P} := by
    ext Q
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => by_contra (fun nq => Set.disjoint_left.mp (apart Q h.1 nq) hx h.2),
      fun e => e ▸ ⟨mem,hx⟩⟩
  have cardinal : (d.rims.filter (x ∈ ·)).card = 2 := by
    change multiplicity d.rims x = 2
    rw [d.boundary]
    unfold multiplicity
    rw [cut]
    by_cases h : x ∈ C <;> simp [h]
  have eq : ({L,R} : Finset (Set Plane)) = d.rims.filter (x ∈ ·) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨l,pL hx⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨r,pR hx⟩)⟩
    · rw [cardinal,Finset.card_pair ne]
  have hJ : J ∈ ({L,R} : Finset (Set Plane)) := eq.symm ▸ Finset.mem_filter.mpr ⟨member,hit⟩
  rcases Finset.mem_insert.mp hJ with same | same
  · exact same.symm ▸ pL
  · exact (Finset.mem_singleton.mp same).symm ▸ pR

theorem Partition.unique_rim_at {x : Plane} (rim : x ∈ C) (clear : ∀ Q ∈ cuts, x ∉ Q) :
    ∃! J : d.rims, x ∈ J.val := by
  have cnt : multiplicity cuts x = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr clear)
  have one : (d.rims.filter (x ∈ ·)).card = 1 := by
    change multiplicity d.rims x = 1
    simp [d.boundary,rim,cnt]
  obtain ⟨J,eq⟩ := Finset.card_eq_one.mp one
  have spec := Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self J)
  exact ⟨⟨J,spec.1⟩,spec.2,fun v hit => Subtype.ext
    (Finset.mem_singleton.mp (eq ▸ Finset.mem_filter.mpr ⟨v.property,hit⟩))⟩

/-- Every proper subdisk of a cut disk has some slit in its rim. -/
theorem Partition.equals_rim_or_cut (cur : IsJordanCurve C)
    (proper : ∀ Q ∈ cuts, ∃ p q, IsCrosscut C Q p q)
    (apart : ∀ P ∈ cuts, ∀ Q ∈ cuts, Q ≠ P → Disjoint P Q) {J : Set Plane} (member : J ∈ d.rims) :
    J = C ∨ ∃ P ∈ cuts, P ⊆ J := by
  by_cases sl : ∃ P ∈ cuts, P ⊆ J
  · exact Or.inr sl
  apply Or.inl
  have sub : J ⊆ C := by
    intro x hx
    by_contra off
    have cnt : multiplicity cuts x = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro P hP xp
      obtain ⟨p,q,a⟩ := proper P hP
      exact sl ⟨P,hP,d.full_cut_of_point a hP (apart P hP) xp member hx⟩
    have pos : 0 < multiplicity d.rims x :=
      Finset.card_pos.mpr ⟨J,Finset.mem_filter.mpr ⟨member,hx⟩⟩
    simp [d.boundary,off,cnt] at pos
  have j := jordan_curve_theorem (d.jordan J member)
  have c := jordan_curve_theorem cur
  obtain ⟨z,hz⟩ := j.isConnected_inside.nonempty
  have covers : inside C ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    exact fun x hx hit => inside_subset_compl hx (sub hit)
  have same := subset_antisymm (d.inside_sub member)
    (c.isConnected_inside.isPreconnected.subset_left_of_subset_union j.isOpen_inside j.isOpen_outside
      disjoint_inside_outside covers ⟨z,d.inside_sub member hz,hz⟩)
  exact j.frontier_inside.symm.trans ((congrArg frontier same).trans c.frontier_inside)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanPieces
