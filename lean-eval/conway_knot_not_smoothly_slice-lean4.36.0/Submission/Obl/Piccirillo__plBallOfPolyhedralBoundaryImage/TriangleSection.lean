-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TriangleSection.lean.
import Mathlib
import ChallengeDeps

/-! Intersection of a geometric triangle with an affine level avoiding its vertices. -/

open Set AffineMap LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

noncomputable def cutPoint (l : R3 →ᵃ[ℝ] ℝ) (c : ℝ) (p q : R3) : R3 :=
  lineMap p q ((c - l p) / (l q - l p))

theorem height_cutPoint {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ} {p q : R3} (hne : l p ≠ l q) :
    l (cutPoint l c p q) = c := by
  rw [cutPoint, apply_lineMap, lineMap_apply_module]
  change (1 - _) * _ + _ * _ = c
  field_simp [sub_ne_zero.mpr hne.symm]
  ring

theorem cutPoint_mem {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ} {p q : R3} (hp : l p < c) (hq : c < l q) :
    cutPoint l c p q ∈ segment ℝ p q :=
  lineMap_mem_segment ℝ p q ⟨div_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr (hp.trans hq).le),
    (div_le_one (sub_pos.mpr (hp.trans hq))).mpr (sub_le_sub_right hq.le _)⟩

theorem cutPoint_unique {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ} {p q x : R3} (hpq : l p ≠ l q)
    (hx : x ∈ segment ℝ p q) (hl : l x = c) : x = cutPoint l c p q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨u, _, rfl⟩ := hx
  rw [apply_lineMap, lineMap_apply_module] at hl
  unfold cutPoint
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr hpq.symm)).mpr
  change (1 - u) * l p + u * l q = c at hl
  linarith only [hl]

theorem cutPoint_comm {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ} {p q : R3} (hp : l p < c) (hq : c < l q) :
    cutPoint l c p q = cutPoint l c q p :=
  cutPoint_unique (hp.trans hq).ne' (segment_symm ℝ p q ▸ cutPoint_mem hp hq) (height_cutPoint (hp.trans hq).ne)

private theorem cutPoint_neg (l : R3 →ᵃ[ℝ] ℝ) (c : ℝ) (p q : R3) :
    cutPoint (-l) (-c) p q = cutPoint l c p q := by
  unfold cutPoint
  congr 1
  simp only [neg_apply]
  rw [show -c - -l p = -(c - l p) by ring, show -l q - -l p = -(l q - l p) by ring, neg_div_neg_eq]

/-- If exactly one vertex lies below the level, its two crossing edges determine the whole cut. -/
theorem triangle_cut_below {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ} {p q r : R3}
    (hp : l p < c) (hq : c < l q) (hr : c < l r) :
    convexHull ℝ ({p,q,r} : Set R3) ∩ l ⁻¹' {c} =
      segment ℝ (cutPoint l c p q) (cutPoint l c p r) := by
  apply Subset.antisymm
  · rintro x ⟨hx,hxl⟩
    rw [convexHull_insert (insert_nonempty q {r}),convexHull_pair,mem_convexJoin] at hx
    obtain ⟨u, hu, b, hb, hxb⟩ := hx
    have heu : u = p := hu
    subst u
    rw [segment_eq_image_lineMap] at hb hxb
    obtain ⟨s,hs,rfl⟩ := hb
    obtain ⟨t,ht,rfl⟩ := hxb
    change l (lineMap p (lineMap q r s) t) = c at hxl
    simp only [apply_lineMap] at hxl
    simp only [lineMap_apply_module,smul_eq_mul] at hxl
    let v := t * (1-s)
    let w := t * s
    let a := v * (l q - l p) / (c-l p)
    let d := w * (l r - l p) / (c-l p)
    have hv : 0 ≤ v := mul_nonneg ht.1 (sub_nonneg.mpr hs.2)
    have hw : 0 ≤ w := mul_nonneg ht.1 hs.1
    have ha : 0 ≤ a := div_nonneg (mul_nonneg hv (sub_nonneg.mpr (hp.trans hq).le)) (sub_nonneg.mpr hp.le)
    have hd : 0 ≤ d := div_nonneg (mul_nonneg hw (sub_nonneg.mpr (hp.trans hr).le)) (sub_nonneg.mpr hp.le)
    have had : a + d = 1 := by
      dsimp [a,d,v,w]
      rw [← add_div, div_eq_one_iff_eq (sub_ne_zero.mpr hp.ne')]
      linarith only [hxl]
    have hav : a * ((c-l p)/(l q-l p)) = v := by
      dsimp [a]
      field_simp [sub_ne_zero.mpr hp.ne',sub_ne_zero.mpr (hp.trans hq).ne']
    have hdw : d * ((c-l p)/(l r-l p)) = w := by
      dsimp [d]
      field_simp [sub_ne_zero.mpr hp.ne',sub_ne_zero.mpr (hp.trans hr).ne']
    refine ⟨a,d,ha,hd,had,?_⟩
    simp only [cutPoint,lineMap_apply_module,smul_add,smul_smul]
    rw [hav,hdw]
    have hrem : a * (1 - (c-l p)/(l q-l p)) + d * (1 - (c-l p)/(l r-l p)) = 1-t := by
      dsimp only [v,w] at hav hdw
      linarith only [had,hav,hdw]
    rw [← hrem, add_smul]
    change _ = _ + (v • q + w • r)
    abel
  · have hcv : Convex ℝ (convexHull ℝ ({p,q,r} : Set R3) ∩ l ⁻¹' {c}) :=
      (convex_convexHull ..).inter ((convex_singleton c).affine_preimage l)
    apply hcv.segment_subset
    · refine ⟨?_,height_cutPoint (hp.trans hq).ne⟩
      exact (convex_convexHull ℝ ({p,q,r} : Set R3)).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (cutPoint_mem hp hq)
    · refine ⟨?_,height_cutPoint (hp.trans hr).ne⟩
      exact (convex_convexHull ℝ ({p,q,r} : Set R3)).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (cutPoint_mem hp hr)

/-- The two lower vertices give the endpoints when exactly one vertex is above the level. -/
theorem triangle_cut_above {l : R3 →ᵃ[ℝ] ℝ} {c : ℝ} {p q r : R3}
    (hp : c < l p) (hq : l q < c) (hr : l r < c) :
    convexHull ℝ ({p,q,r} : Set R3) ∩ l ⁻¹' {c} =
      segment ℝ (cutPoint l c q p) (cutPoint l c r p) := by
  have he := triangle_cut_below (l := -l) (c := -c) (p := p) (q := q) (r := r)
    (neg_lt_neg hp) (neg_lt_neg hq) (neg_lt_neg hr)
  have hset : (-l) ⁻¹' {-c} = l ⁻¹' {c} := by ext; simp
  rwa [hset,cutPoint_neg,cutPoint_neg,← cutPoint_comm hq hp,← cutPoint_comm hr hp] at he

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
