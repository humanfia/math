import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianCollar

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Metric Filter Function AffineMap LeanEval.KnotTheory
open scoped Topology

/-- Radial contraction from an interior point embeds the closed band on a compact
part of the boundary of a convex body. -/
theorem radial_band_embedding {B S : Set R3} (closed : IsClosed B) (convex : Convex ℝ B)
    (comp : IsCompact S) (edge : S ⊆ frontier B) {c : R3} (center : c ∈ interior B)
    {r : ℝ} (pos : 0 < r) (h : R3 ≃ₜ R3) :
    Topology.IsClosedEmbedding (fun u : Icc r (1 : ℝ) × S => h (lineMap c u.2.val u.1.val)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp comp
  have disjoint_rays {s t : ℝ} (hs : 0 < s) (lt : s < t) {x y : R3}
      (hx : x ∈ S) (hy : y ∈ S) (eq : lineMap c x s = lineMap c y t) : False := by
    have ht := hs.trans lt
    have a : lineMap c x (s/t) = y := by
      apply (homothety_injective c ht.ne')
      simp only [homothety_eq_lineMap, lineMap_lineMap_right]
      rwa [show t * (s / t) = s by field_simp]
    have inside := convex.openSegment_interior_self_subset_interior center
      (closed.frontier_subset (edge hx)) (lineMap_mem_openSegment ℝ c x
        ⟨div_pos hs ht, (div_lt_one ht).mpr lt⟩)
    exact (edge hy).2 (a ▸ inside)
  apply Continuous.isClosedEmbedding
  · apply h.continuous.comp
    simp only [lineMap_apply_module']
    fun_prop
  · rintro ⟨s,x⟩ ⟨t,y⟩ same
    have eq : lineMap c x.val s.val = lineMap c y.val t.val := h.injective same
    have hs := pos.trans_le s.property.1
    have ht := pos.trans_le t.property.1
    have st : s = t := Subtype.ext (le_antisymm
      (le_of_not_gt (fun lt => disjoint_rays ht lt y.property x.property eq.symm))
      (le_of_not_gt (fun lt => disjoint_rays hs lt x.property y.property eq)))
    subst t
    exact Prod.ext rfl (Subtype.ext (homothety_injective c hs.ne' eq))

/-- The local affine formulas on the marked tetrahedral rim describe an embedded
closed annulus, with every level a simple polygon and its open side inside the solid. -/
theorem embedded_meridian_annulus (t : Fin 4 → R3) (ind : AffineIndependent ℝ t)
    (D : Set R3) (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2, t 3} : Set R3))
    (h : R3 ≃ₜ R3) (nearby : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ (c : R3) (r : ℝ) (F : Finset (R3 →ᵃ[ℝ] R3)),
      c ∈ D ∩ interior (solid t) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      Topology.IsClosedEmbedding (fun u : Icc r (1 : ℝ) × ↥(D ∩ frontier (solid t)) =>
        h (lineMap c u.2.val u.1.val)) ∧
      ∀ s ∈ Icc r 1,
        (∃ P : PLKnot, P.IsSimple ∧ P.image = (fun x => h (lineMap c x s)) '' (D ∩ frontier (solid t))) ∧
        ∀ x ∈ D ∩ frontier (solid t), lineMap c x s ∈ D ∧
          (∃ L ∈ F, h (lineMap c x s) = L (lineMap c x s)) ∧
          (s < 1 → h (lineMap c x s) ∈ h '' interior (solid t)) := by
  obtain ⟨c,r,F,hc,hr,band⟩ := meridian_polygon_band t ind D mid h nearby
  have hd : IsCompact D :=
    mid ▸ (((finite_singleton (t 3)).insert (t 2)).insert _).isCompact_convexHull ℝ
  refine ⟨c,r,F,hc,hr,?_,band⟩
  exact radial_band_embedding ((finite_range t).isCompact_convexHull ℝ).isClosed
    (convex_convexHull ℝ (range t)) (hd.inter_right isClosed_frontier)
    inter_subset_right hc.2 hr.1 h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
