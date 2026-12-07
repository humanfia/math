import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianAnnulus

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function AffineMap LeanEval.KnotTheory

/-- The image of an intermediate concentric open solid contains the entire
smaller closed solid and avoids every outer boundary level. -/
theorem open_solid_between_radial_levels {B : Set R3} (convex : Convex ℝ B)
    {c : R3} (center : c ∈ interior B) {r b : ℝ} (pos : 0 < r) (rb : r < b) (b1 : b < 1)
    (h : R3 ≃ₜ R3) :
    ∃ k : R3 ≃ₜ R3, (∀ x, k x = h (lineMap c x b)) ∧
      k '' interior B ⊆ h '' interior B ∧
      (∀ x ∈ B, h (lineMap c x r) ∈ k '' interior B) ∧
      ∀ t, b ≤ t → ∀ x ∈ frontier B, h (lineMap c x t) ∉ k '' interior B := by
  have bp := pos.trans rb
  let k := ((AffineEquiv.homothetyUnitsMulHom c (Units.mk0 b bp.ne')).toContinuousAffineEquiv.toHomeomorph).trans h
  have formula (x : R3) : k x = h (lineMap c x b) := congrArg h (homothety_eq_lineMap c b x)
  have inside {x : R3} (hx : x ∈ B) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
      lineMap c x s ∈ interior B :=
    convex.openSegment_interior_self_subset_interior center hx (lineMap_mem_openSegment ℝ c x hs)
  refine ⟨k,formula,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact formula x ▸ mem_image_of_mem h (inside (interior_subset hx) ⟨bp,b1⟩)
  · intro x hx
    refine ⟨lineMap c x (r/b),inside hx ⟨div_pos pos bp,(div_lt_one bp).mpr rb⟩,?_⟩
    rw [formula,lineMap_lineMap_right,show b * (r/b) = r by field_simp]
  · rintro t bt x hx ⟨y,hy,eq⟩
    have ht := bp.trans_le bt
    have eq' := h.injective ((formula y).symm.trans eq)
    rcases bt.eq_or_lt with rfl | blt
    · have yx : y = x := homothety_injective c bp.ne' eq'
      exact hx.2 (yx ▸ hy)
    · have hit : lineMap c y (b/t) = x := by
        apply homothety_injective c ht.ne'
        simp only [homothety_eq_lineMap,lineMap_lineMap_right]
        rwa [show t * (b/t) = b by field_simp]
      exact hx.2 (hit ▸ inside (interior_subset hy) ⟨div_pos bp ht,(div_lt_one ht).mpr blt⟩)

/-- The triangular midsection is contained in the closed tetrahedron. -/
theorem meridian_subset_solid (t : Fin 4 → R3) :
    convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) ⊆ solid t := by
  have v (i : Fin 4) : t i ∈ solid t := subset_convexHull ℝ (range t) (mem_range_self i)
  have cv : Convex ℝ (solid t) := convex_convexHull .. 
  apply convexHull_min _ cv
  exact insert_subset (cv.midpoint_mem (v 0) (v 1)) (insert_subset (v 2) (singleton_subset_iff.mpr (v 3)))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
