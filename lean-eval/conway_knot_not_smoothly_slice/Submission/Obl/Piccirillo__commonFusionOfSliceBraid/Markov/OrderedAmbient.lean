import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.OrientedMotion
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.ComponentMatching
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonalMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (loop_range loop_periodic simple_loop)
open Piccirillo__inscribedPolygonRoundings (parameter_continuous parameter_edgeTime)
open scoped Topology unitInterval
noncomputable section

theorem continuous_pl (P : PLKnot) : Continuous (plCurve P.vertices) := by
  have h := (parameter_continuous P).comp (continuous_id.mul_const (Piccirillo__inscribedPolygonRoundings.period/P.vertices.length))
  simpa only [comp_def,id_eq,parameter_edgeTime] using h

theorem continuous_loop (P : PLKnot) : Continuous (loop P) :=
  (continuous_pl P).comp (continuous_id.mul_const _)

/-- A continuous family of injections carrying polygon links through locally
ordered arcs determines a finite PL identification from its endpoint action. -/
theorem finitePL_of_ordered_maps (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (F : I → R3 → R3) (cf : Continuous (uncurry F)) (inj : ∀ a, Injective (F a))
    (start : ∀ P ∈ L, ∀ t, F 0 (loop P t) = loop P t) (carry : CarriesLink (F 1) L M)
    (ord : ∀ P ∈ L, LocallyOrdered (fun (a : I) s => F a (loop P s))) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ CarriesLink h L M := by
  classical
  let := hL.1.fintype
  obtain ⟨q,onEnd⟩ := component_equivalence hL hM (inj 1) carry
  let f (t : I) (P : L) (s : ℝ) := F t (loop P s)
  have hc (P : L) : Continuous (fun w : I × ℝ => f w.1 P w.2) := cf.comp
    (continuous_fst.prodMk ((continuous_loop P).comp continuous_snd))
  have per (a : I) (P : L) : Periodic (f a P) 1 := fun t => congrArg (F a) (loop_periodic _ t)
  have simple (a : I) (P : L) : InjOn (f a P) (Ico 0 1) :=
    (inj a).injOn.comp ((simple_loop _).1 (hL.2.1 P P.2)) (mapsTo_univ ..)
  have dis (a : I) (P R : L) (ne : P ≠ R) : Disjoint (range (f a P)) (range (f a R)) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,eq⟩
    have e := inj a eq
    have h : Disjoint P.val.image R.val.image := hL.2.2 P.property R.property (fun h => ne (Subtype.ext h))
    rw [←loop_range,←loop_range] at h
    exact disjoint_left.mp h (mem_range_self s) ⟨t,e⟩
  have atStart (P : L) : Carries id (f 0 P) (loop P) :=
    ⟨OrderIso.refl _,fun _ => rfl,fun t => start P P.2 t⟩
  apply carriesLink_of_match q
  exact finitePL_of_ordered_motion f hc per simple dis (fun P => ord P P.2)
    Subtype.val (fun P => (q P).val) atStart onEnd

/-- Replace an oriented ambient identification of polygon links that passes
through locally ordered arcs by a single compactly supported finite PL map. -/
theorem finitePL_of_ordered_ambient (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (H : TopAmbientIsotopy) (carry : CarriesLink (H.H 1) L M)
    (ord : ∀ P ∈ L, LocallyOrdered (fun (a : I) s => H.H a (loop P s))) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ CarriesLink h L M := by
  apply finitePL_of_ordered_maps L M hL hM (fun t => H.H t) _ _ _ carry ord
  · exact H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact fun t => (show LeftInverse (H.Hinv t) (H.H t) from H.inv_left t).injective
  · intro P _ t
    change H.H 0 _ = _
    rw [H.start]
    rfl

theorem triangle_moves_of_ordered_ambient (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (H : TopAmbientIsotopy) (carry : CarriesLink (H.H 1) L M)
    (ord : ∀ P ∈ L, LocallyOrdered (fun (a : I) s => H.H a (loop P s))) :
    Relation.EqvGen Step L M := by
  obtain ⟨g,pl,match_⟩ := finitePL_of_ordered_ambient L M hL hM H carry ord
  exact Piccirillo.triangleMovesOfFinitePLLinkMap L M g hL hM pl match_

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
