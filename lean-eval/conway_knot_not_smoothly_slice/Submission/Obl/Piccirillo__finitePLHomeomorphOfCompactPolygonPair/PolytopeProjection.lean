import Mathlib
import ChallengeDeps

open LeanEval.KnotTheory Set Function EuclideanGeometry
open scoped RealInnerProductSpace Pointwise

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The nearest-point projection to the affine span, in ambient coordinates.
The empty span is assigned a constant map for finite enumeration. -/
private noncomputable def spanProjection (S : Finset R3) : R3 →ᵃ[ℝ] R3 := by
  classical
  by_cases hS : S.Nonempty
  · let A := affineSpan ℝ (S : Set R3)
    let : Nonempty A := ((affineSpan_nonempty ℝ).mpr hS).to_subtype
    exact A.subtype.comp (orthogonalProjection A).toAffineMap
  · exact AffineMap.const ℝ R3 0

/-- At a nearest point, each vertex with positive barycentric weight lies
in the supporting hyperplane perpendicular to the displacement. -/
private theorem active_projection {V : Finset R3} {x y : R3}
    (hy : y ∈ convexHull ℝ (V : Set R3))
    (hn : ∀ v ∈ convexHull ℝ (V : Set R3), ⟪x-y,v-y⟫ ≤ 0) :
    ∃ S ⊆ V, y = spanProjection S x := by
  classical
  obtain ⟨ι,inst,z,w,hz,_,hw,hsum,hy'⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let : Fintype ι := inst
  let S := Finset.univ.image z
  have hzS (i : ι) : z i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hyS : y ∈ convexHull ℝ (S : Set R3) :=
    mem_convexHull_of_exists_fintype w z (fun i => (hw i).le) hsum hzS hy'
  have hsne : S.Nonempty := convexHull_nonempty_iff.mp ⟨y,hyS⟩
  let L := innerSL ℝ (x-y)
  have hle (i : ι) : L (z i) - L y ≤ 0 := by
    rw [← map_sub]
    exact hn _ (subset_convexHull ℝ _ (hz (mem_range_self i)))
  have hwz : ∑ i, w i * (L (z i) - L y) = 0 := by
    have h := congrArg L hy'
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,one_mul,h,sub_self]
  have heq (i : ι) : L (z i) = L y := sub_eq_zero.mp ((mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j).le (hle j))).mp
      hwz i (Finset.mem_univ _))).resolve_left (hw i).ne')
  let A := affineSpan ℝ (S : Set R3)
  let : Nonempty A := ((affineSpan_nonempty ℝ).mpr hsne).to_subtype
  have hdir : A.direction ≤ L.ker := by
    rw [show A.direction = vectorSpan ℝ (S : Set R3) from direction_affineSpan ..,vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    change L (z i - z j) = 0
    rw [map_sub,heq,heq,sub_self]
  have horth : y ∈ AffineSubspace.mk' x A.directionᗮ := by
    apply AffineSubspace.mem_mk'.mpr
    apply (Submodule.mem_orthogonal' ..).mpr
    intro v hv
    change ⟪y-x,v⟫ = 0
    rw [← neg_sub x y, inner_neg_left]
    exact neg_eq_zero.mpr (hdir hv)
  have hm : y ∈ (A : Set R3) ∩ (AffineSubspace.mk' x A.directionᗮ : Set R3) :=
    ⟨convexHull_subset_affineSpan _ hyS,horth⟩
  rw [inter_eq_singleton_orthogonalProjection] at hm
  refine ⟨S,fun u hu => ?_,?_⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hz (mem_range_self i)
  · have hh : y = ((orthogonalProjection A x : A) : R3) := hm
    simp only [spanProjection,dite_eq_left hsne]
    exact hh

/-- Metric projection onto any nonempty compact polytope is a nonexpansive
retraction realized everywhere by finitely many ambient affine maps. -/
theorem polytope_projection (V : Finset R3) (hV : V.Nonempty) :
    ∃ (p : R3 → R3) (F : Finset (R3 →ᵃ[ℝ] R3)), LipschitzWith 1 p ∧
      (∀ x, p x ∈ convexHull ℝ (V : Set R3)) ∧ EqOn p id (convexHull ℝ (V : Set R3)) ∧
      ∀ x, ∃ A ∈ F, p x = A x := by
  classical
  let K := convexHull ℝ (V : Set R3)
  have hc : IsCompact K := V.finite_toSet.isCompact_convexHull ℝ
  have cv : Convex ℝ K := convex_convexHull ..
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex
    (convexHull_nonempty_iff.mpr (show (V : Set R3).Nonempty from hV)) hc.isComplete cv
  have hn (x : R3) := (norm_eq_iInf_iff_real_inner_le_zero cv (hp x)).mp (hmin x)
  refine ⟨p,V.powerset.image spanProjection,?_,hp,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    let v := p x-p y
    have h₁ : 0 ≤ ⟪x-p x,v⟫ := by
      have h := hn x (p y) (hp y)
      rwa [← neg_sub (p x) (p y),inner_neg_right,neg_nonpos] at h
    have h₂ : ⟪y-p y,v⟫ ≤ 0 := hn y (p x) (hp x)
    have hsplit : x-y = (x-p x) + v - (y-p y) := by dsimp [v]; abel
    have hu := real_inner_le_norm (x-y) v
    rw [hsplit,inner_sub_left,inner_add_left,real_inner_self_eq_norm_sq] at hu
    rw [← hsplit] at hu
    change ‖v‖ ≤ ‖x-y‖
    nlinarith [norm_nonneg v,norm_nonneg (x-y)]
  · intro x hx
    change p x = x
    have h := hn x x hx
    rw [real_inner_self_eq_norm_sq] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-p x)]))).symm
  · intro x
    obtain ⟨S,hS,he⟩ := active_projection (hp x) (hn x)
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hS),he⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
