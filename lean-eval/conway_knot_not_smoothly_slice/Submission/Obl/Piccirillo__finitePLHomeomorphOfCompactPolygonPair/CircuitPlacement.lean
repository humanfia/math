import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PhysicalCircuit
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.TruncatedBall

open Set Metric Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section
open AxialGerm (axialPoint)

private theorem axis_dist (s t : ℝ) : dist (axialPoint s) (axialPoint t) = |s-t| := by
  rw [dist_eq_norm,← norm_axis]
  congr 1
  ext i; fin_cases i
  · change (0:ℝ)-0 = 0; ring
  · rfl
  · change (0:ℝ)-0 = 0; ring

private def line : ℝ →ᵃ[ℝ] R3 := lift.comp (vert 0)
private theorem line_apply (t : ℝ) : line t = axialPoint t := by change lift (vert 0 t) = _; rw [vert_apply]; rfl

/-- Restrict the two ambient pole charts to their whole marked axial collars. -/
theorem collar_formulas {δ : ℝ} (dp : 0 < δ) (h : R3 ≃ₜ R3)
    (S N : Finset (R3 →ᵃ[ℝ] R3))
    (south : ∀ x ∈ ball (axialPoint (-1)) (4*δ), ∃ L ∈ S, h x = L x)
    (north : ∀ x ∈ ball (axialPoint 1) (4*δ), ∃ L ∈ N, h x = L x) :
    ∃ F : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ band (1-δ/10) (1+δ/10), ∃ L ∈ F, h (axialPoint t) = L t := by
  classical
  refine ⟨(S ∪ N).image (fun L => L.comp line),fun t ht => ?_⟩
  have inc (L : R3 →ᵃ[ℝ] R3) (hL : L ∈ S ∪ N) (val : h (axialPoint t) = L (axialPoint t)) :
      ∃ M ∈ (S ∪ N).image (fun M => M.comp line), h (axialPoint t) = M t :=
    ⟨L.comp line,Finset.mem_image_of_mem _ hL,val.trans (congrArg L (line_apply t).symm)⟩
  obtain ⟨lo,hi⟩ := ht
  by_cases s : 0 ≤ t
  · rw [abs_of_nonneg s] at lo hi
    obtain ⟨L,hL,val⟩ := north (axialPoint t) (by rw [mem_ball,axis_dist,abs_lt]; constructor <;> linarith)
    exact inc _ (Finset.mem_union_right _ hL) val
  · rw [abs_of_neg (lt_of_not_ge s)] at lo hi
    obtain ⟨L,hL,val⟩ := south (axialPoint t) (by rw [mem_ball,axis_dist,abs_lt]; constructor <;> linarith)
    exact inc _ (Finset.mem_union_left _ hL) val

private theorem band_image {a b : ℝ} (ap : 0 < a) :
    axialPoint '' band a b = (fun t => axialPoint (-t)) '' Icc a b ∪ axialPoint '' Icc a b := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases h : 0 ≤ t
    · exact Or.inr ⟨_,(abs_of_nonneg h) ▸ ht,rfl⟩
    · exact Or.inl ⟨-t,(abs_of_neg (lt_of_not_ge h)) ▸ ht,congrArg axialPoint (neg_neg _)⟩
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · refine ⟨-t,?_,rfl⟩
      change |-t| ∈ Icc a b
      rw [abs_neg]; simpa only [abs_of_nonneg (ap.le.trans ht.1)] using ht
    · refine ⟨t,?_,rfl⟩
      change |t| ∈ Icc a b
      simpa only [abs_of_nonneg (ap.le.trans ht.1)] using ht

/-- Put a separated circuit in the unit ball by a chart that fixes the axis
and preserves both ambient pole germs. -/
theorem place (h : R3 ≃ₜ R3) {s a b : ℝ} (sp : 0 < s) (ap : 0 < a) (ai : a < 1) (bi : 1 < b) (b3 : b < 3)
    {A B : Set R3} (inner : PolyArc (h (axialPoint (-a))) (h (axialPoint a)) (h '' A))
    (outer : PolyArc (h (axialPoint (-b))) (h (axialPoint b)) (h '' B))
    (inside : A ⊆ ball 0 1 ∩ {x | x 0 < s}) (outside : Disjoint B (closedBall 0 1 ∩ {x | x 0 ≤ s}))
    (ha : ∀ x ∈ A, |x 1| ≤ a) (hb : ∀ x ∈ B, 0 < x 0 ∨ b ≤ |x 1|)
    (charts : ∃ F : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ band a b, ∃ L ∈ F, h (axialPoint t) = L t)
    (unknot : ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
      g '' (h '' ((A ∪ B) ∪ ((fun t => axialPoint (-t)) '' Icc a b ∪ axialPoint '' Icc a b))) =
        DiskSweep.boundaryEdges {u,v,w})
    (neg : HasAffineFormulasAt h (axialPoint (-1))) (pos : HasAffineFormulasAt h (axialPoint 1)) :
    ∃ e : R3 ≃ₜ R3, MapsTo e (ball 0 1) (ball 0 1) ∧ (∀ t, e (axialPoint t) = axialPoint t) ∧
      HasAffineFormulasAt (e.trans h) (axialPoint (-1)) ∧ HasAffineFormulasAt (e.trans h) (axialPoint 1) ∧
      Nonempty (PhysicalCircuit (e.trans h)) := by
  let k : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0:Fin 3)
  obtain ⟨e,im,axis,near⟩ := Crosscut.truncated_ball_chart k sp
  have fixed (t : ℝ) : e (axialPoint t) = axialPoint t := axis _ rfl
  let H := e.trans h
  have Hline (t : ℝ) : H (axialPoint t) = h (axialPoint t) := congrArg h (fixed t)
  have pole (t : ℝ) (val : |t| = 1) (pl : HasAffineFormulasAt h (axialPoint t)) :
      HasAffineFormulasAt H (axialPoint t) := by
    have lk : k (axialPoint t) < s * ‖axialPoint t‖ := by rw [norm_axis,val,mul_one]; exact sp
    exact pl.congr ((near _ lk).fun_comp h).symm
  have into : MapsTo e (ball 0 1) (ball 0 1) := image_subset_iff.mp (im.subset.trans inter_subset_left)
  refine ⟨e,into,fixed,pole (-1) (by norm_num) neg,pole 1 (by norm_num) pos,?_⟩
  have all : e '' closedBall 0 1 ⊆ closedBall 0 1 ∩ {x | k x ≤ s} := by
    conv_lhs => rw [← closure_ball (0:R3) one_ne_zero,e.image_closure,im]
    have inc : ball (0:R3) 1 ∩ {x | k x < s} ⊆ closedBall 0 1 ∩ {x | k x ≤ s} :=
      fun x hx => ⟨ball_subset_closedBall hx.1,le_of_lt (show k x < s from hx.2)⟩
    exact closure_minimal inc
      (isClosed_closedBall.inter (isClosed_le k.continuous continuous_const))
  have inward : ∀ x ∈ h '' A, ‖H.symm x‖ < 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have mem := im.symm ▸ inside hx
    obtain ⟨y,hy,rfl⟩ := mem
    change ‖e.symm (h.symm (h (e y)))‖ < 1
    rwa [h.symm_apply_apply,e.symm_apply_apply,← mem_ball_zero_iff]
  have outward : ∀ x ∈ h '' B, 1 < ‖H.symm x‖ := by
    rintro _ ⟨x,hx,rfl⟩
    change 1 < ‖e.symm (h.symm (h x))‖
    rw [h.symm_apply_apply]
    by_contra! le
    exact disjoint_left.mp outside hx (all ⟨_,mem_closedBall_zero_iff.mpr le,e.apply_symm_apply x⟩)
  have pre {S : Set R3} {t : ℝ} (mem : H (axialPoint t) ∈ h '' S) : axialPoint t ∈ S := by
    rw [Hline] at mem; exact h.injective.mem_set_image.mp mem
  obtain ⟨F,hF⟩ := charts
  obtain ⟨g,u,v,w,pg,ind,flatten⟩ := unknot
  refine ⟨⟨a,b,ap,ai,bi,b3,h '' A,h '' B,by simpa only [Homeomorph.trans_apply,fixed] using inner,
    by simpa only [Homeomorph.trans_apply,fixed] using outer,inward,outward,fun t ht => ha _ (pre ht),?_,
    ⟨F,fun t ht => by rw [Hline]; exact hF t ht⟩,g,u,v,w,pg,ind,?_⟩⟩
  · intro t ht
    exact (hb _ (pre ht)).resolve_left (lt_irrefl _)
  · have li : (H ∘ axialPoint) = h ∘ axialPoint := funext Hline
    rw [li,image_comp,band_image ap,← image_union,← image_union]
    exact flatten

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
