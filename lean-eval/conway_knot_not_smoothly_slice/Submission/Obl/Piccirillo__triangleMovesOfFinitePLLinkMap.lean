import Mathlib
import ChallengeDeps
import Submission.Lib.OrientedPolygonMoves
import Submission.Lib.PolygonalMoves
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.LinkSweep
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.LinkStrip

/-!
Choose a short translation with an embedded strip on the whole link. Sweep
the strip both in the source and through the piecewise affine homeomorphism.
After enough steps the translated link lies outside the support, where the
two directed presentations agree.
-/

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set
open Submission.Lib.PolygonalMoves Submission.Lib.OrientedPolygonMoves
open Submission.Lib.PolygonPresentations Submission.Lib.OrientedBraidClosure

private theorem fixed_translate {L : Set PLKnot} (hL : L.Finite)
    {f : R3 ≃ₜ R3} (hf : FinitePL f) {v : R3} (hv : v ≠ 0) :
    ∃ n : ℕ, EqOn f id (carrier (translate ((n:ℝ) • v) '' L)) := by
  obtain ⟨T,_,hfix⟩ := hf
  let K := ⋃ c ∈ T, convexHull ℝ (range c)
  have hK : IsCompact K := T.finite_toSet.isCompact_biUnion fun c _ =>
    (finite_range c).isCompact_convexHull ℝ
  have hbound : Bornology.IsBounded (carrier L) :=
    (Bornology.isBounded_biUnion hL).2 fun P _ =>
      (P.vertices.finite_toSet.isCompact_convexHull ℝ).isBounded.subset (polygon_subset_convexHull P)
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball (0:R3)
  obtain ⟨s,hs⟩ := hbound.subset_ball (0:R3)
  obtain ⟨n,hn⟩ := exists_nat_gt ((r+s)/‖v‖)
  have hn' := (div_lt_iff₀ (norm_pos_iff.mpr hv)).mp hn
  refine ⟨n,?_⟩
  rw [carrier_translated]
  rintro _ ⟨x,hx,rfl⟩
  apply hfix
  intro c hc hc'
  have hk : (n:ℝ) • v + x ∈ K := mem_iUnion₂.mpr ⟨c,hc,hc'⟩
  have h₁ : ‖x‖ < s := by simpa using hs hx
  have h₂ : ‖(n:ℝ) • v + x‖ < r := by simpa using hr hk
  have h := norm_sub_le ((n:ℝ) • v + x) x
  simp only [add_sub_cancel_right,norm_smul,Real.norm_natCast] at h
  linarith

private theorem Realization.endpoint {f : R3 ≃ₜ R3} (F : Realization f) {L M : Set PLKnot}
    (hL : IsLink L) (hM : IsLink M) (h : CarriesLink f L M) :
    F.linkClass L = Quot.mk Step M := by
  refine Quot.sound (Step.reparam (F.link hL) hM ?_)
  constructor
  · rintro _ ⟨P,hp,rfl⟩
    obtain ⟨Q,hq,k⟩ := h.1 P hp
    exact ⟨Q,hq,carries_cancel (F.oriented P) k⟩
  · intro Q hq
    obtain ⟨P,hp,k⟩ := h.2 Q hq
    exact ⟨_,⟨P,hp,rfl⟩,carries_cancel (F.oriented P) k⟩

private theorem carries_fixed {f : R3 ≃ₜ R3} {L : Set PLKnot} (h : EqOn f id (carrier L)) :
    CarriesLink f L L := by
  have same (P : PLKnot) (hp : P ∈ L) : Carries f (loop P) (loop P) :=
    ⟨OrderIso.refl _,fun _ => rfl,fun t => h (component_subset hp (loop_range P ▸ mem_range_self t))⟩
  exact ⟨fun P hp => ⟨P,hp,same P hp⟩,fun P hp => ⟨P,hp,same P hp⟩⟩

private theorem ident_PL : FinitePL (Homeomorph.refl R3) := ⟨∅,by simp,fun _ _ => rfl⟩

end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
open Submission.Lib.OrientedPolygonMoves

theorem Submission.Piccirillo.triangleMovesOfFinitePLLinkMap :
    ∀ (L M : Set LeanEval.KnotTheory.PLKnot) (g : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3),
      Submission.Lib.OrientedPolygonMoves.IsLink L → Submission.Lib.OrientedPolygonMoves.IsLink M →
      Submission.Lib.PolygonalMoves.FinitePL g → Submission.Lib.OrientedPolygonMoves.CarriesLink g L M →
      Relation.EqvGen Submission.Lib.OrientedPolygonMoves.Step L M := by
  intro L M g hL hM hg h
  obtain ⟨v,hv,hi⟩ := exists_link_translation_strip L hL.1
  obtain ⟨n,hn⟩ := fixed_translate hL.1 hg hv
  let D := Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.translate ((n:ℝ) • v) '' L
  have hD : IsLink D := link_translated hL _
  let F := Realization.ofPL g hg
  have src := iterated_translation identRealization ident_PL hL hi n
  have tgt := iterated_translation F hg hL hi n
  apply Quot.eqvGen_exact
  calc
    Quot.mk Step L = Quot.mk Step D := by
      simpa [Realization.linkClass,identRealization,D] using src
    _ = F.linkClass D := (F.endpoint hD hD (carries_fixed hn)).symm
    _ = F.linkClass L := tgt.symm
    _ = Quot.mk Step M := F.endpoint hL hM h
