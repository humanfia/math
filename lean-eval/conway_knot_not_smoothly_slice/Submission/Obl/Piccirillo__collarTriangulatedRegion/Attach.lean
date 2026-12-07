import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Submission.Lib.PolyhedralRegions
import Submission.Lib.TorusChartGluing

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralRegions

/-- Add the vertical interval of height h(x) at each frontier point. -/
def raised (E : Set R3) (h : R3 → ℝ) : Set (R3 × ℝ) :=
  E ×ˢ {0} ∪ {p | p.1 ∈ frontier E ∧ p.2 ∈ Icc 0 (h p.1)}

/-- A coordinate change in one extra dimension identifying a region with that region
with a product attached along the whole frontier. -/
structure Unfolding (E : Set R3) where
  chart : (R3 × ℝ) ≃ₜ (R3 × ℝ)
  formulas : AffineCharts chart
  image_base : chart '' (E ×ˢ ({0} : Set ℝ)) = raised E (fun _ => 1)
  top_edge : ∀ x ∈ frontier E, chart (x, 0) = (x, 1)

private theorem map_raised (H : R3 ≃ₜ R3) (E : Set R3) :
    (H.prodCongr (Homeomorph.refl ℝ)) '' raised E (fun _ => 1) =
      raised (H '' E) (fun _ => 1) := by
  ext ⟨y,t⟩
  rw [Homeomorph.image_eq_preimage_symm]
  change (H.symm y ∈ E ∧ t = 0 ∨ H.symm y ∈ frontier E ∧ t ∈ Icc 0 1) ↔
    (y ∈ H '' E ∧ t = 0 ∨ y ∈ frontier (H '' E) ∧ t ∈ Icc 0 1)
  rw [← H.image_frontier, H.image_eq_preimage_symm, H.image_eq_preimage_symm]
  rfl

private theorem paste_base {E : Set R3} (hc : IsClosed E)
    (W : (R3 × ℝ) ≃ₜ (R3 × ℝ)) (hi : W '' (E ×ˢ ({0} : Set ℝ)) = E ×ˢ {0})
    (hb : ∀ p ∈ frontier E, W (p,0) = (p,0)) :
    ∃ g : R3 ≃ₜ R3, (∀ x ∈ E, g x = (W (x,0)).1) ∧ EqOn g id (interior E)ᶜ := by
  have h {e : (R3 × ℝ) ≃ₜ (R3 × ℝ)} (he : e '' (E ×ˢ ({0} : Set ℝ)) = E ×ˢ {0})
      (x : E) : (e (x.val,0)).1 ∈ E ∧ (e (x.val,0)).2 = 0 := by
    change e (x.val, 0) ∈ E ×ˢ {0}
    rw [← he]
    exact mem_image_of_mem e ⟨x.2, rfl⟩
  have hi' : W.symm '' (E ×ˢ ({0} : Set ℝ)) = E ×ˢ {0} := by
    rw [W.symm.image_eq_preimage_symm, Homeomorph.symm_symm, ← hi, W.injective.preimage_image]
    exact hi.symm
  let a : E ≃ₜ E := {
    toFun := fun x => ⟨_, (h hi x).1⟩
    invFun := fun x => ⟨_, (h hi' x).1⟩
    left_inv := fun x => Subtype.ext (by
      change (W.symm ((W (x.val,0)).1,0)).1 = x.val
      rw [show ((W (x.val,0)).1, (0 : ℝ)) = W (x.val,0) from Prod.ext rfl (h hi x).2.symm, W.symm_apply_apply])
    right_inv := fun x => Subtype.ext (by
      change (W ((W.symm (x.val,0)).1,0)).1 = x.val
      rw [show ((W.symm (x.val,0)).1, (0 : ℝ)) = W.symm (x.val,0) from Prod.ext rfl (h hi' x).2.symm, W.apply_symm_apply])
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    continuous_invFun := Continuous.subtype_mk (by fun_prop) _ }
  have ha (x : E) (hx : x.val ∈ frontier E) : a x = x :=
    Subtype.ext (congrArg Prod.fst (hb _ hx))
  obtain ⟨g, hg, hout⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region hc a ha
  refine ⟨g, fun x hx => hg ⟨x,hx⟩, fun x hx => ?_⟩
  by_cases he : x ∈ E
  · have hxf : x ∈ frontier E := ⟨subset_closure he,hx⟩
    exact (hg ⟨x,he⟩).trans (congrArg Subtype.val (ha ⟨x,he⟩ hxf))
  · exact hout he

/-- Conjugating by the two collars puts the given trace on an entire strip. The
unprescribed interior is carried along on the bottom face of that strip. -/
theorem collar_of_unfoldings {E : Set R3} (H : R3 ≃ₜ R3) (hc : IsCompact E)
    (hr : closure (interior E) = E) (hcut : HasCutPlanes (frontier E))
    (P : Unfolding E) (Q : Unfolding (H '' E))
    (htrace : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier E, ∃ A ∈ F, H x = A x) :
    ∃ J : R3 ≃ₜ R3, EqOn J H (interior E)ᶜ ∧ ∀ K : Set R3, IsCompact K → K ⊆ interior E →
      ∃ C : Set R3, C ⊆ E \ K ∧ closure (E \ C) ⊆ interior E ∧ AffineCoverOn J C := by
  classical
  let M := H.prodCongr (Homeomorph.refl ℝ)
  let D := (P.chart.trans M).trans Q.chart.symm
  let W := D.trans M.symm
  have hi : W '' (E ×ˢ ({0} : Set ℝ)) = E ×ˢ {0} := by
    have hprod : M '' (E ×ˢ ({0} : Set ℝ)) = (H '' E) ×ˢ {0} := by
      change Prod.map H id '' _ = _
      rw [prodMap_image_prod, image_id]
    change (M.symm ∘ Q.chart.symm ∘ M ∘ P.chart) '' _ = _
    rw [image_comp, image_comp, image_comp, P.image_base,
      show M '' _ = _ from map_raised H E, ← Q.image_base, Q.chart.symm.image_eq_preimage_symm,
      Homeomorph.symm_symm, Q.chart.injective.preimage_image, ← hprod,
      M.symm.image_eq_preimage_symm, Homeomorph.symm_symm, M.injective.preimage_image]
  have htop (p : R3) (hp : p ∈ frontier E) : D (p,0) = (H p,0) := by
    have hq := mem_image_of_mem H hp
    rw [H.image_frontier] at hq
    change Q.chart.symm (M (P.chart (p,0))) = _
    rw [P.top_edge p hp, Homeomorph.symm_apply_eq]
    exact (Q.top_edge _ hq).symm
  obtain ⟨g, hg, hgo⟩ := paste_base hc.isClosed W hi fun p hp => by
    change M.symm (D (p,0)) = _
    rw [htop _ hp]
    exact Prod.ext (H.symm_apply_apply p) rfl
  let J := g.trans H
  have hex (x : R3) (hx : x ∈ E) : J x = (D (x,0)).1 := by
    change H (g x) = _
    rw [hg _ hx]
    exact H.apply_symm_apply _
  refine ⟨J, fun p hp => congrArg H (hgo hp), ?_⟩
  apply collarCover_of_boundary_formulas hc hr hcut J.continuous.continuousOn
  obtain ⟨F,hF⟩ := htrace
  let b (x : R3) : R3 := if x ∈ frontier E then H x else 0
  have fb : Formulas b := by
    refine ⟨insert (AffineMap.const ℝ R3 0) F, fun x => ?_⟩
    by_cases hx : x ∈ frontier E
    · obtain ⟨A, ha, he⟩ := hF x hx
      exact ⟨A, Finset.mem_insert_of_mem ha, by simpa [b,hx] using he⟩
    · exact ⟨_, Finset.mem_insert_self _ _, by simp [b,hx]⟩
  let v (x : R3) := P.chart (x, (0 : ℝ))
  have fv : Formulas v := P.formulas.forward.comp (Formulas.id.pair (Formulas.const 0))
  have fw : Formulas (fun x : R3 => (Q.chart.symm (b (v x).1, (v x).2)).1) :=
    (Q.formulas.backward.comp ((fb.comp fv.fst).pair fv.snd)).fst
  obtain ⟨G,hG⟩ := fw
  intro p hp
  let V := {x : R3 | 0 < (v x).2}
  have hV : IsOpen V := isOpen_lt continuous_const (by dsimp [v]; fun_prop)
  refine ⟨V,G,hV, ?_, fun y hy => ?_⟩
  · change 0 < (P.chart (p,0)).2
    rw [P.top_edge p hp]
    norm_num
  have hv : v y ∈ raised E (fun _ => 1) :=
    P.image_base ▸ mem_image_of_mem P.chart (show (y,(0 : ℝ)) ∈ E ×ˢ {0} from ⟨hy.1,rfl⟩)
  have hfront : (v y).1 ∈ frontier E :=
    (hv.resolve_left (fun h => (ne_of_gt hy.2) h.2)).1
  obtain ⟨A,ha,he⟩ := hG y
  refine ⟨A, ha, (hex _ hy.1).trans ?_⟩
  change (Q.chart.symm (H (v y).1, (v y).2)).1 = _
  simpa only [b, ite_eq_left hfront] using he

end Submission.Obl.Piccirillo__collarTriangulatedRegion
