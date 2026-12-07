-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Engulfment.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SimplexAttachments
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse
import Submission.Lib.PolyhedralPairs

open Set Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

/-- An ambient PL chart puts a compact set strictly inside a tetrahedron whose
closed preimage lies in the prescribed neighborhood. -/
def EngulfedIn (S W : Set R3) : Prop :=
  ∃ (b : AffineBasis (Fin 4) ℝ R3) (e : R3 ≃ₜ R3), AffineCharts e ∧
    S ⊆ e ⁻¹' interior (solid b) ∧ e ⁻¹' solid b ⊆ W

theorem engulf_point {W : Set R3} (hW : IsOpen W) {x : R3} (hx : x ∈ W) :
    EngulfedIn {x} W := by
  obtain ⟨b,hin,hsub⟩ := exists_mem_interior_convexHull_affineBasis (hW.mem_nhds hx)
  let c : Fin (Module.finrank ℝ R3 + 1) ≃ Fin 4 := finCongr (by simp [R3])
  refine ⟨b.reindex c,Homeomorph.refl _,AffineCharts.refl,?_,?_⟩
  · simpa [solid,AffineBasis.coe_reindex,EquivLike.range_comp] using hin
  · simpa [solid,AffineBasis.coe_reindex,EquivLike.range_comp] using hsub

private theorem affineCharts_of_forward (u : R3 ≃ₜ R3) (hf : Formulas u) : AffineCharts u := by
  obtain ⟨F,hF⟩ := hf
  let d := u.image (univ : Set R3)
  obtain ⟨G,hG⟩ := inverse_formulas_of_closed_source d isClosed_univ (by simp) F
    (fun x => hF x.val)
  refine ⟨⟨F,hF⟩,G,fun y => ?_⟩
  exact hG ⟨y,⟨u.symm y,mem_univ _,u.apply_symm_apply y⟩⟩

/-- An elementary simplex expansion preserves engulfment in an open set.
The compression fixes the previously engulfed set pointwise. -/
theorem engulf_simplex_attachment {W S : Set R3} (hW : IsOpen W) (hS : IsClosed S)
    (old : EngulfedIn S W) (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4))
    (ne : I.Nonempty) (sub : I ⊆ J) (proper : (J \ I).Nonempty)
    (contact : simplexFace b J ∩ S = attachingFacets b J I)
    (inside : simplexFace b J \ S ⊆ W) : EngulfedIn (S ∪ simplexFace b J) W := by
  obtain ⟨t,e,fe,hs,hw⟩ := old
  let O := e ⁻¹' interior (solid t)
  have ho : IsOpen O := isOpen_interior.preimage e.continuous
  have hbase : attachingFacets b J I ⊆ O := fun x hx => hs (contact ▸ hx).2
  have hmove : simplexFace b J \ attachingFacets b J I ⊆ W \ S := by
    intro x hx
    have hn : x ∉ S := fun h => hx.2 (contact ▸ ⟨hx.1,h⟩)
    exact ⟨inside ⟨hx.1,hn⟩,hn⟩
  obtain ⟨u,K,_,hK,fix,fu,move⟩ := compress_simplex_to_facets b J I ne sub proper
    (hW.sdiff hS) ho hbase hmove
  refine ⟨t,u.trans e,(affineCharts_of_forward u fu).trans fe,?_,?_⟩
  · intro x hx
    rcases hx with hx | hx
    · change u x ∈ O
      simpa only [fix (fun hk => (hK hk).2 hx),id_eq] using hs hx
    · exact (move hx).2
  · intro x hx
    by_contra hn
    have he : u x = x := fix (fun hk => hn (hK hk).1)
    exact hn (hw (he ▸ (show u x ∈ e ⁻¹' solid t from hx)))

/-- Every nonempty simplex inside an open three-dimensional set is engulfed
there, including when it is a lower-dimensional face. -/
theorem engulf_simplex_face (b : AffineBasis (Fin 4) ℝ R3) (J : Finset (Fin 4))
    {W : Set R3} (hW : IsOpen W) (ne : J.Nonempty) (inside : simplexFace b J ⊆ W) :
    EngulfedIn (simplexFace b J) W := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    obtain ⟨j,hj⟩ := ne
    by_cases other : (J.erase j).Nonempty
    · let A := simplexFace b (J.erase j)
      have sub : A ⊆ simplexFace b J := convexHull_mono (image_mono (Finset.erase_subset ..))
      have closed : IsClosed A := (((J.erase j).finite_toSet.image b).isCompact_convexHull ℝ).isClosed
      have old : EngulfedIn A W := ih (J.erase j) (Finset.erase_ssubset hj) other (sub.trans inside)
      have contact : simplexFace b J ∩ A = attachingFacets b J {j} := by
        delta attachingFacets
        simp [inter_eq_right.mpr sub,A]
      have proper : (J \ {j}).Nonempty := by simpa only [Finset.sdiff_singleton_eq_erase] using other
      have e := engulf_simplex_attachment hW closed old b J {j} (Finset.singleton_nonempty _)
        (Finset.singleton_subset_iff.mpr hj) proper contact (sdiff_subset.trans inside)
      rwa [union_eq_right.mpr sub] at e
    · have eq : J = {j} := by
        rw [← Finset.insert_erase hj,Finset.not_nonempty_iff_eq_empty.mp other]
        rfl
      subst J
      delta simplexFace at inside ⊢
      simp at inside ⊢
      exact engulf_point hW inside

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
