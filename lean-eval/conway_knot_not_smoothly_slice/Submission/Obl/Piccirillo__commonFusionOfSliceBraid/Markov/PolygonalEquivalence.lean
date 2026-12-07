import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ExpansionClock
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory Lib.PolygonalMoves Lib.OrientedPolygonMoves Lib.OrientedBraidClosure
open Lib.RibbonBoundary (carries_id carries_comp)
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier component_subset loop_range)
open Piccirillo__rectangularLinkOfGridReading (finitePL_refl finitePL_symm finitePL_trans)

abbrev PolygonalEquivalence (L M : Set PLKnot) : Prop :=
  ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M

theorem polygonal_refl (L : Set PLKnot) : PolygonalEquivalence L L := by
  exact ⟨Homeomorph.refl _,finitePL_refl,fun P hp => ⟨P,hp,carries_id _⟩,fun P hp => ⟨P,hp,carries_id _⟩⟩

theorem inverse_carries_link {f : R3 ≃ₜ R3} {L M : Set PLKnot} (h : CarriesLink f L M) : CarriesLink f.symm M L := by
  have inv {u v : ℝ → R3} (k : Carries f u v) : Carries f.symm v u := by
    obtain ⟨s,sp,eq⟩ := k
    refine ⟨s.symm,fun t => s.injective (by simp [sp]),fun t => f.symm_apply_eq.mpr ?_⟩
    simpa using (eq (s.symm t)).symm
  exact ⟨fun Q hQ => (h.2 Q hQ).imp (fun _ k => ⟨k.1,inv k.2⟩),
    fun P hP => (h.1 P hP).imp (fun _ k => ⟨k.1,inv k.2⟩)⟩

theorem compose_carries_link {f g : R3 → R3} {L M N : Set PLKnot} (h : CarriesLink f L M)
    (k : CarriesLink g M N) : CarriesLink (g ∘ f) L N := by
  constructor
  · intro P hp
    obtain ⟨Q,hq,eq⟩ := h.1 P hp
    obtain ⟨R,hr,eq'⟩ := k.1 Q hq
    exact ⟨R,hr,carries_comp eq eq'⟩
  · intro R hr
    obtain ⟨Q,hq,eq'⟩ := k.2 R hr
    obtain ⟨P,hp,eq⟩ := h.2 Q hq
    exact ⟨P,hp,carries_comp eq eq'⟩

theorem polygonal_symm {L M : Set PLKnot} (e : PolygonalEquivalence L M) : PolygonalEquivalence M L := by
  obtain ⟨g,pl,c⟩ := e
  exact ⟨g.symm,finitePL_symm pl,inverse_carries_link c⟩

theorem polygonal_trans {L M N : Set PLKnot} (e : PolygonalEquivalence L M) (d : PolygonalEquivalence M N) :
    PolygonalEquivalence L N := by
  obtain ⟨f,pf,c⟩ := e
  obtain ⟨g,pg,k⟩ := d
  exact ⟨f.trans g,finitePL_trans pf pg,compose_carries_link (f := f) (g := g) c k⟩

theorem polygonal_of_step {L M : Set PLKnot} (h : Step L M) : PolygonalEquivalence L M := by
  cases h with
  | reparam _ _ c => exact ⟨Homeomorph.refl _,finitePL_refl,c⟩
  | expand S P Q _ _ hP hQ tri clear =>
    obtain ⟨comp,poly⟩ := compact_cut_segments (carrier_segments (hP.1.subset (subset_insert P S)))
    have disj : Disjoint (convexHull ℝ {v | v ∈ Q.vertices.take 3}) (carrier S) := by
      apply disjoint_left.mpr
      intro x hd hx
      obtain ⟨R,hr,hx⟩ := mem_iUnion₂.mp hx
      exact disjoint_left.mp (clear R hr) hd hx
    obtain ⟨g,pl,fix,c⟩ := finitePL_expansion_clock (hQ.2.1 Q (mem_insert ..)) tri comp poly disj
    have stationary (R : PLKnot) (hr : R ∈ S) : Carries g (loop R) (loop R) :=
      ⟨OrderIso.refl _,fun _ => rfl,fun t => fix (component_subset hr ((loop_range R) ▸ mem_range_self t))⟩
    refine ⟨g,pl,?_,?_⟩
    · rintro R (rfl | hr)
      · exact ⟨Q,mem_insert ..,c⟩
      · exact ⟨R,mem_insert_of_mem _ hr,stationary R hr⟩
    · rintro R (rfl | hr)
      · exact ⟨P,mem_insert ..,c⟩
      · exact ⟨R,mem_insert_of_mem _ hr,stationary R hr⟩

/-- Oriented polygonal moves have finite PL realizations, including degenerate
triangle expansions and the independent positive clocks of a reparametrization. -/
theorem polygonal_of_triangle_chain {L M : Set PLKnot} (h : Relation.EqvGen Step L M) : PolygonalEquivalence L M := by
  induction h with
  | rel _ _ step => exact polygonal_of_step step
  | refl L => exact polygonal_refl L
  | symm _ _ _ h => exact polygonal_symm h
  | trans _ _ _ _ _ h k => exact polygonal_trans h k

theorem polygonal_iff_triangle_chain {L M : Set PLKnot} (hL : IsLink L) (hM : IsLink M) :
    PolygonalEquivalence L M ↔ Relation.EqvGen Step L M := by
  refine ⟨?_,polygonal_of_triangle_chain⟩
  rintro ⟨g,pl,carry⟩
  exact Piccirillo.triangleMovesOfFinitePLLinkMap L M g hL hM pl carry

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
