-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Inward.lean.
import Submission.Lib.PolyhedralPairs
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Clearance
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

open Set Function LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
open Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm (homeomorph_of_displacement)
open scoped NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- A small ambient PL displacement moves points of the solid into its interior wherever
the cutoff is positive. It fixes every zero of the cutoff, including prescribed rim points.
The displacement transfers a clipped part of each barycentric weight to the centroid. -/
theorem inward_by_cutoff (b : AffineBasis (Fin 4) ℝ R3) (β : R3 → ℝ) {k : ℝ≥0}
    (hβ : LipschitzWith k β) (Fβ : Formulas β) (β₀ : ∀ x, 0 ≤ β x) :
    ∃ g : R3 ≃ₜ R3, Formulas g ∧ (∀ x, β x = 0 → g x = x) ∧
      ∀ x ∈ solid b, 0 < β x → g x ∈ interior (solid b) := by
  let c := Finset.univ.centroid ℝ b
  let u (i : Fin 4) (x : R3) := min (β x) (max 0 (b.coord i x))
  let V (x : R3) := ∑ i, u i x • (c - b i)
  have uf (i) : Formulas (u i) := Fβ.min ((Formulas.const 0).max (Formulas.affine (b.coord i)))
  let A (i : Fin 4) := (LinearMap.toSpanSingleton ℝ R3 (c - b i)).toContinuousLinearMap
  have af (i : Fin 4) : Formulas (fun x => u i x • (c - b i)) :=
    (Formulas.affine (A i).toLinearMap.toAffineMap).comp (uf i)
  have VF : Formulas V := by
    change Formulas (fun x => ∑ i, u i x • (c-b i))
    simp only [Fin.sum_univ_four]
    exact (((af 0).add (af 1)).add (af 2)).add (af 3)
  have hl (i : Fin 4) : ∃ M, LipschitzWith M (fun x => u i x • (c-b i)) := by
    obtain ⟨n,hn⟩ := affine_lipschitz (b.coord i)
    exact ⟨_,(A i).lipschitzWith.comp (hβ.min ((LipschitzWith.const 0).max hn))⟩
  choose M hM using hl
  let L := M 0 + M 1 + M 2 + M 3
  have VL : LipschitzWith L V := by
    change LipschitzWith L (fun x => ∑ i, u i x • (c-b i))
    simp only [Fin.sum_univ_four]
    exact (((hM 0).add (hM 1)).add (hM 2)).add (hM 3)
  let ε : ℝ := 1 / (2*((L:ℝ)+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*((L:ℝ)+1))).2
    linarith [L.coe_nonneg]
  have hL : ε * L ≤ 1/2 := by
    calc ε * L ≤ ε * (L + 1 : ℝ) := by gcongr; linarith
         _ = 1/2 := by dsimp [ε]; field_simp
  have hlip : LipschitzWith (1/2 : ℝ≥0) (fun x => ε • V x) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    calc
      dist (ε • V x) (ε • V y) = ε * dist (V x) (V y) := by
        rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
      _ ≤ ε * (L * dist x y) := mul_le_mul_of_nonneg_left (VL.dist_le_mul x y) hε.le
      _ = (ε * L) * dist x y := (mul_assoc ..).symm
      _ ≤ (1/2:ℝ) * dist x y := mul_le_mul_of_nonneg_right hL dist_nonneg
  obtain ⟨g,hg⟩ := homeomorph_of_displacement _ hlip
  refine ⟨g,(Formulas.id.add (VF.smul ε)).select (Formulas.const 0) (fun x => Or.inl (hg x)),?_,?_⟩
  · intro x hx
    have hz (i) : u i x = 0 := by simp [u,hx]
    simp [hg,V,hz]
  · intro x hx hpos
    have hw : ∀ i, 0 ≤ b.coord i x := (congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).mp hx
    have hup (i) : 0 ≤ u i x := le_min (β₀ x) (le_max_left ..)
    have hub (i) : u i x ≤ b.coord i x := (min_le_right ..).trans_eq (max_eq_right (hw i))
    have hu_sum : 0 < ∑ i, u i x := by
      have he : ∃ j, 0 < b.coord j x := by
        by_contra! he
        have hz (i) := le_antisymm (he i) (hw i)
        have hs := b.sum_coord_apply_eq_one x
        simp [hz] at hs
      obtain ⟨j,hj⟩ := he
      exact Finset.sum_pos' (fun i _ => hup i) ⟨j,Finset.mem_univ _,lt_min hpos (lt_of_lt_of_le hj (le_max_right ..))⟩
    apply (congrArg (g x ∈ ·) b.interior_convexHull).mpr
    intro j
    have hc (i : Fin 4) : (b.coord j).linear (c-b i) = (4:ℝ)⁻¹ - (if j = i then 1 else 0) := by
      rw [show (b.coord j).linear (c-b i) = b.coord j c - b.coord j (b i) from (b.coord j).linear_apply_vsub c (b i),
        b.coord_apply,b.coord_apply_centroid (Finset.mem_univ j)]
      norm_num
    have hv : (b.coord j).linear (V x) = (∑ i, u i x) * (4:ℝ)⁻¹ - u j x := by
      simp only [V,map_sum,map_smul,hc,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
      simp [mul_ite]
    rw [hg,add_comm,show b.coord j (ε • V x + x) =
      (b.coord j).linear (ε • V x) + b.coord j x from (b.coord j).map_vadd x _,map_smul,hv,smul_eq_mul]
    nlinarith [mul_pos hε hu_sum,mul_nonneg (sub_nonneg.mpr hε') (hup j),hub j]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
