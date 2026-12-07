-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PrismBall.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PolytopeBall

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
open Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Frame := R3 ≃ᵃ[ℝ] Plane × ℝ

/-- The closed cylinder on a planar set in affine coordinates. -/
def region (q : Frame) (D : Set Plane) (a b : ℝ) : Set R3 := q ⁻¹' (D ×ˢ Icc a b)

private noncomputable def coords (q : Frame) (D : Set Plane) (a b : ℝ) :
    region q D a b ≃ₜ D × Icc a b :=
  let e := q.toContinuousAffineEquiv.toHomeomorph
  ((e.image (region q D a b)).trans (Homeomorph.setCongr (q.surjective.image_preimage (D ×ˢ Icc a b)))).trans
    (Homeomorph.Set.prod D (Icc a b))

/-- An intrinsically PL parametrization transports to a parametrization of the
entire cylinder, with the height coordinate preserved. -/
theorem transport (q : Frame) {C D : Set Plane} (d : C ≃ₜ D) (hd : ChartFormulas d) (a b : ℝ) :
    ∃ e : region q C a b ≃ₜ region q D a b, ChartFormulas e ∧
      ∀ x, (q (e x).val).2 = (q x.val).2 := by
  let e := ((coords q C a b).trans (d.prodCongr (Homeomorph.refl _))).trans (coords q D a b).symm
  let f := AffineMap.fst.comp q.toAffineMap
  let z := AffineMap.snd.comp q.toAffineMap
  let v (L : Plane →ᵃ[ℝ] Plane) := q.symm.toAffineMap.comp ((L.comp f).prod z)
  have img (x : region q C a b) :
      (e x).val = q.symm ((d ⟨(q x.val).1,x.2.1⟩).val,(q x.val).2) := rfl
  obtain ⟨F,hF⟩ := hd
  refine ⟨e,⟨F.image v,fun x => ?_⟩,fun x => ?_⟩
  · obtain ⟨L,hL,he⟩ := hF ⟨(q x.val).1,x.2.1⟩
    exact ⟨v L,Finset.mem_image_of_mem _ hL,(img x).trans (congrArg (fun w => q.symm (w,(q x.val).2)) he)⟩
  · rw [img,q.apply_symm_apply]

/-- A prism over a triangle is a bounded intersection of five halfspaces. -/
theorem triangle_chart (q : Frame) (s : AffineBasis (Fin 4) ℝ R3) (t : AffineBasis (Fin 3) ℝ Plane)
    {a b : ℝ} (hab : a < b) :
    ∃ e : solid s ≃ₜ region q (convexHull ℝ (range t)) a b, ChartFormulas e ∧ ChartFormulas e.symm := by
  let C := convexHull ℝ (range t)
  let f := AffineMap.fst.comp q.toAffineMap
  let z := AffineMap.snd.comp q.toAffineMap
  let L := z - AffineMap.const ℝ R3 a
  let U := AffineMap.const ℝ R3 b - z
  let F := insert L (insert U (Finset.univ.image (fun i => (t.coord i).comp f)))
  have hpoly : ConvexPolytope.halfspaces F = region q C a b := by
    ext x
    change (∀ φ ∈ F, 0 ≤ φ x) ↔ (q x).1 ∈ convexHull ℝ (range t) ∧ a ≤ (q x).2 ∧ (q x).2 ≤ b
    simp only [F,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and,
      forall_eq_or_imp,forall_exists_index,forall_apply_eq_imp_iff,t.convexHull_eq_nonneg_coord,mem_ofPred_eq]
    change (0 ≤ (q x).2 - a ∧ 0 ≤ b - (q x).2 ∧ ∀ i, 0 ≤ t.coord i (q x).1) ↔ _
    rw [sub_nonneg,sub_nonneg]
    tauto
  let u := Finset.univ.centroid ℝ t
  let p := q.symm (u,(a+b)/2)
  have hp : q p = (u,(a+b)/2) := q.apply_symm_apply _
  have hcenter : ∀ φ ∈ F, 0 < φ p := by
    intro φ hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · change 0 < (q p).2 - a
      rw [hp]; dsimp; linarith
    rcases Finset.mem_insert.mp hm with rfl|hm
    · change 0 < b - (q p).2
      rw [hp]; dsimp; linarith
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    change 0 < t.coord i (q p).1
    rw [hp]
    change 0 < t.coord i (Finset.univ.centroid ℝ t)
    rw [t.coord_apply_centroid (Finset.mem_univ i)]
    norm_num
  have hc : IsCompact (region q C a b) := q.toContinuousAffineEquiv.toHomeomorph.isCompact_preimage.mpr
    (((finite_range t).isCompact_convexHull ℝ).prod isCompact_Icc)
  obtain ⟨d,hd,hdi⟩ := ConvexPolytope.ball_chart s F p hcenter (hpoly.symm ▸ hc)
  let e := Homeomorph.setCongr hpoly
  exact ⟨d.trans e,hd.trans (.of_ambient Formulas.id (fun _ => rfl)),
    (show ChartFormulas e.symm from .of_ambient Formulas.id (fun _ => rfl)).trans hdi⟩

/-- Every straight cylinder over a parametrized polygonal disk is a PL ball. -/
theorem disk_chart (q : Frame) (s : AffineBasis (Fin 4) ℝ R3) (t : AffineBasis (Fin 3) ℝ Plane)
    {D : Set Plane} (d : convexHull ℝ (range t) ≃ₜ D) (hd : ChartFormulas d) {a b : ℝ} (hab : a < b) :
    ∃ e : solid s ≃ₜ region q D a b, ChartFormulas e := by
  obtain ⟨k,hk,_⟩ := triangle_chart q s t hab
  obtain ⟨j,hj,_⟩ := transport q d hd a b
  exact ⟨k.trans j,hk.trans hj⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
