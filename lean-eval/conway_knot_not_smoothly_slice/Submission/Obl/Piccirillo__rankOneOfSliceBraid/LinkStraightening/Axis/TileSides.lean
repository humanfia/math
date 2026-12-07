-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TileSides.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.MatchedArc

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

/-- A prescribed subarc of a Jordan boundary is one of the two arcs obtained
by cutting at its ends. -/
theorem complement_arc {J P : Set Plane} {p q : Plane} (jord : IsJordanCurve J)
    (arc : IsArcBetween P p q) (sub : P ⊆ J) : ∃ A, IsCutPair J p q P A := by
  obtain ⟨A,B,s⟩ := exists_isCutPair jord (sub arc.left_mem) (sub arc.right_mem) arc.ne
  let D := ({p,q} : Set Plane)
  have sides : P \ D ⊆ A ∪ B := s.union_eq ▸ sdiff_subset.trans sub
  have both : (P \ D) ∩ (A ∩ B) = ∅ := by rw [s.inter_eq]; exact sdiff_inter_self
  have connected := arc.isPreconnected_diff
  have one : P \ D ⊆ A ∨ P \ D ⊆ B :=
    isPreconnected_iff_subset_of_disjoint_closed.mp connected A B s.fst.isArc.isClosed
      s.snd.isArc.isClosed sides both
  have incl {K : Set Plane} (side : IsArcBetween K p q) (h : P \ D ⊆ K) : P ⊆ K := by
    intro x hx
    by_cases d : x ∈ D
    · rcases d with rfl | hq
      · exact side.left_mem
      · exact (mem_singleton_iff.mp hq) ▸ side.right_mem
    · exact h ⟨hx,d⟩
  rcases one with ha | hb
  · have eq := IsArcBetween.eq_of_subset_arc arc s.fst s.fst (incl s.fst ha) Subset.rfl
    exact ⟨B,eq ▸ s⟩
  · have eq := IsArcBetween.eq_of_subset_arc arc s.snd s.snd (incl s.snd hb) Subset.rfl
    exact ⟨A,eq ▸ s.symm⟩

structure Tile where
  chart : R3 ≃ₜ Plane × ℝ
  curve : Set Plane
  jordan : IsJordanCurve curve

namespace Tile

noncomputable def rim (D : Tile) := sheet D.chart '' D.curve
noncomputable def body (D : Tile) := sheet D.chart '' (D.curve ∪ inside D.curve)

theorem rim_subset (D : Tile) : D.rim ⊆ D.body := image_mono subset_union_left

theorem continuous_sheet (D : Tile) : Continuous (sheet D.chart) :=
  D.chart.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem rim_closed (D : Tile) : IsClosed D.rim :=
  (D.jordan.isCompact.image D.continuous_sheet).isClosed

/-- An arc on a tile along which another tile can be glued. `O` is the arc
with its two ends removed. -/
def HasSide (D : Tile) (S O : Set R3) : Prop := ∃ (P : Set Plane) (p q : Plane),
  IsArcBetween P p q ∧ P ⊆ D.curve ∧ S = sheet D.chart '' P ∧
    O = S \ {sheet D.chart p,sheet D.chart q}

theorem side_geometry {D : Tile} {S O : Set R3} (side : D.HasSide S O) :
    S ⊆ D.rim ∧ O ⊆ S ∧ IsClosed (D.rim \ O) ∧
    ∀ {Q : Set R3}, IsClosed Q → Q ∩ D.body ⊆ S \ O →
      ∃ e : R3 ≃ₜ R3, EqOn e id Q ∧ e '' S = D.rim \ O := by
  obtain ⟨P,p,q,hP,sub,rfl,rfl⟩ := side
  obtain ⟨A,pair⟩ := complement_arc D.jordan hP sub
  let f := sheet D.chart
  have inj : Function.Injective f := fun x y eq => congrArg Prod.fst (D.chart.symm.injective eq)
  have ends : f '' ({p,q} : Set Plane) = {f p,f q} := image_pair f p q
  have other : D.rim \ ((f '' P) \ {f p,f q}) = f '' A := by
    change f '' D.curve \ _ = _
    rw [← ends,← image_sdiff inj,← image_sdiff inj]
    apply congrArg (f '' ·)
    rw [← pair.union_eq,← pair.inter_eq]
    ext x
    simp only [mem_union,mem_inter_iff,mem_sdiff]
    tauto
  refine ⟨image_mono sub,sdiff_subset,other ▸ (pair.snd.isArc.isCompact.image D.continuous_sheet).isClosed,?_⟩
  intro Q closed obs
  have meet : Q ∩ f '' ((P ∪ A) ∪ inside (P ∪ A)) ⊆ {f p,f q} := by
    rw [pair.union_eq]
    intro x hx
    by_contra h
    have h' := obs hx
    exact h'.2 ⟨h'.1,h⟩
  obtain ⟨e,fix,_,_,image⟩ := exchange D.chart hP pair.snd.reverse (fun z hPz hAz => by
    have := pair.inter_eq.subset (show z ∈ P ∩ A from ⟨hPz,hAz⟩)
    simpa only [mem_insert_iff,mem_singleton_iff] using this) closed meet
  exact ⟨e,fix,image.trans other.symm⟩

end Tile
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileExchange
