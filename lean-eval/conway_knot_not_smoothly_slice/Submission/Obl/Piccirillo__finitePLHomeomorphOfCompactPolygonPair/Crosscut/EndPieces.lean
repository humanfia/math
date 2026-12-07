import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CapSeparation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.TubeMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric AffineMap LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc)

noncomputable section
namespace EndCap
variable {δ : ℝ} (E : EndCap δ)

theorem head_latitude (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (al : a 1 = E.level)
    {x : R3} (hx : x ∈ E.head a b) : |x 1| ≤ innerMark δ := by
  obtain ⟨t,ht,rfl⟩ := hx
  rw [E.ray_height _ _ _ al,E.abs_height_eq_radial dp small ht.2,← E.radial_mark dp (innerMark δ)]
  exact (E.height_decreases dp).antitone ht.1

theorem outer_latitude (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) (bl : b 1 = E.level) {x : R3} (hx : x ∈ E.outerPart a b) :
    0 < x 0 ∨ outerMark δ ≤ |x 1| := by
  rcases hx with ⟨t,ht,rfl⟩|out
  · right
    obtain ⟨_,i,j⟩ := E.mark_times dp
    have last : t ≤ 1 := by linarith [ht.2]
    rw [E.ray_height _ _ _ al,E.abs_height_eq_radial dp small last,← E.radial_mark dp (outerMark δ)]
    exact (E.height_decreases dp).antitone ht.2
  · left
    rw [E.outerRay_parameter] at out
    obtain ⟨t,ht,rfl⟩ := out
    have x0 := congrArg (fun v : R3 => v 0) (bent_outer_ray a b (E.different dp) bl aa.1.le bb.1.le ht)
    exact (show E.ray a b b t 0 = b 0 from x0).symm ▸ bb.1

theorem inner_before_outer (dp : 0 < δ) {a b : R3} (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ)
    (al : a 1 = E.level) (order : a 0 < b 0) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : E.ray a b a t 0 < b 0 := by
  let x := lineMap (capTip b E.far) a t
  have time : depth E.far E.level x = t := ray_time b (E.different dp) al t
  have row : x 0 = (1-t)*b 0+t*a 0 := ray_coord b a E.far t 0
  have off := offset_nonneg (t := t) ⟨ht.1.le,ht.2⟩ aa.1.le bb.1.le
  change x 0 - min (travelOffset _ _ (depth E.far E.level x)) (capGate _ _ _) < b 0
  rw [time]
  have nn := le_min off (show 0 ≤ capGate (b 0) (capSlope a b) (x 0) from le_max_left ..)
  nlinarith [mul_pos ht.1 (sub_pos.mpr order)]

theorem pieces (h : R3 ≃ₜ R3) (dp : 0 < δ) (small : δ ≤ 1/8) {a b : R3}
    (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ) (al : a 1 = E.level) (bl : b 1 = E.level)
    (order : a 0 < b 0) (F : Finset (R3 →ᵃ[ℝ] R3)) (sel : ∀ x ∈ ball (axis E.pole) (4*δ), ∃ L ∈ F, h x = L x) :
    PolyArc (h (axis (E.pole*innerMark δ))) (h a) (h '' E.head a b) ∧
    PolyArc (h (axis (E.pole*outerMark δ))) (h b) (h '' E.outerPart a b) := by
  obtain ⟨half,pair,mark⟩ := E.mark_times dp
  have ends (q : ℝ) (lo : 1/2 ≤ E.markTime q) (hi : E.markTime q ≤ 4/5) :
      E.ray a b a (E.markTime q) = axis (E.pole*q) :=
    (E.ray_on_axis dp small aa bb al order ⟨lo,hi⟩).trans (congrArg axis (E.height_mark dp q))
  have head := E.subarc h dp aa bb aa al order F sel (u := E.markTime (innerMark δ)) (v := 1)
    (by linarith) (by linarith) le_rfl
  rw [ends _ (half.trans pair).le mark.le,E.ray_one dp _ _ _ al] at head
  have tail := E.subarc h dp aa bb aa al order F sel (u := 0) (v := E.markTime (outerMark δ))
    le_rfl (by linarith) (by linarith)
  rw [ends _ half.le (pair.trans mark).le,E.ray_zero] at tail
  have outside := E.subarc h dp aa bb bb bl order F sel (u := 0) (v := 1) le_rfl zero_lt_one le_rfl
  rw [E.ray_zero,E.ray_one dp _ _ _ bl,← E.outerRay_parameter] at outside
  refine ⟨head,join_spatial_images h tail.symm outside ?_⟩
  rintro _ ⟨t,ht,rfl⟩ hx
  by_cases zero : t = 0
  · rw [zero,E.ray_zero]
  have post : t ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm zero),by linarith [ht.2]⟩
  have lower := E.inner_before_outer dp aa bb al order post
  rw [E.outerRay_parameter] at hx
  obtain ⟨u,hu,eq⟩ := hx
  have x0 := congrArg (fun z : R3 => z 0) (bent_outer_ray a b (E.different dp) bl aa.1.le bb.1.le hu)
  exact (lower.ne ((congrArg (fun z : R3 => z 0) eq.symm).trans x0)).elim

end EndCap
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
