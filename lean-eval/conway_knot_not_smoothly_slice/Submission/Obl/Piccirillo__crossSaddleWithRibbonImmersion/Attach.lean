import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.CleanCore
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Middle
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.ThinBand

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion LeanEval.KnotTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane} (B : SaddleBox D F p)

/-- The compact new piece is covered by any open neighborhoods of the
end segments and the constant-width middle rectangle, for small widths. -/
theorem piece_cover {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {U : Set Plane}
    (oU : IsOpen U) (ends : B.endSegments a b ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → b^2 ≤ a^2-t^2 →
      B.piece a t ⊆ U ∪ B.bandPoint '' (Icc (-b) b ×ˢ Icc (-t) t) := by
  let P := (B.bandPoint ⁻¹' U) ∪ {z : Plane | |z.1| < b}
  have op : IsOpen P := (oU.preimage B.smooth_bandPoint.continuous).union
    (isOpen_lt continuous_fst.abs continuous_const)
  have shrink := B.tube_shrinks (a := a) op (by
    rintro ⟨v,s⟩ hz
    obtain ⟨hv,e⟩ := B.tube_limit ha hz
    change s=0 at e
    subst s
    by_cases h : |v|<b
    · exact Or.inr h
    · exact Or.inl (ends ⟨v,⟨hv,le_of_not_gt h⟩,rfl⟩))
  filter_upwards [shrink] with t hsub
  rintro ht center _ ⟨z,hz,rfl⟩
  rcases hsub hz.1 with hu | small
  · exact Or.inl hu
  · change |z.1| < b at small
    have bound : z.1^2 ≤ b^2 := by
      rw [← sq_abs z.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr small.le) (show 0 ≤ b+|z.1| by positivity)]
    have narrow := (raisedHeight_middle ht (sq_pos_of_pos ht) (z := z.swap) (bound.trans center)).1.mp hz.2
    change z.2^2 ≤ t^2 at narrow
    exact Or.inr ⟨z,⟨abs_le.mp small.le,⟨by nlinarith,by nlinarith⟩⟩,rfl⟩

/-- Realize the marked upper region of an explicit lifted saddle. The strip
width is chosen after the old immersion and its matched feet are known. -/
theorem realize_raised_band {d : ℕ} (C : SaddleBox (domain d) F p) (sF : ContDiff ℝ ∞ F)
    (floor : ∀ x ∈ domain d, (F x).2=0 ↔ x ∈ rim d) {a : ℝ} (ha : 0 < a)
    (room : 3*a^2 < C.size^2) (space : a^2 < C.patch.radius)
    (pos : 0 < (F p).2+a^2)
    (regular : ∀ x ∈ levelMark (domain d) F ((F p).2+a^2), fderiv ℝ (Prod.snd ∘ F) x ≠ 0)
    {f : Plane → R3} (old : C.CleanFeet a f) :
    ∃ t > 0, 4*t^2 < a^2 ∧ RealizedAbove d (C.movie (a^2) t (t^2)) ((F p).2+a^2) := by
  let c := (F p).2+a^2
  let K := upperRegion (domain d) F c
  let X := Prod.fst ∘ F
  have cD := Submission.Lib.BranchedCoverSheets.domain_compact d
  have fits : a < C.size := by nlinarith [C.size_pos]
  obtain ⟨b,hb,clean⟩ := C.clean_end_segments ha cD sF old
  let J := Icc (-b) b
  have boundary := frontier_subset_mark sF floor pos
  have coreMem {v : ℝ} (hv : v ∈ J) := C.core_mem_ball fits ((abs_le.mpr hv).trans hb.2.le)
  have core : InjOn (fun v : ℝ => X (C.bandPoint (v,0))) J := by
    intro v hv w hw eq
    exact congrArg Prod.fst (C.band_space_inj (ball_subset_closedBall (coreMem hv))
      (ball_subset_closedBall (coreMem hw)) eq)
  obtain ⟨U,oU,cU,δ,hδ,attach⟩ := realize_thin_band (upper_compact cD sF c) (C.compact_ends a b)
    old.ribbon sF.fst (old.mark.mono boundary) (C.end_germs ha fits old) clean
    C.smooth_bandPoint core (fun v hv => C.band_projection (coreMem hv) sF)
    (C.central_avoids_level ha hb.2 fits space old boundary)
  have cover := C.piece_cover ha hb.1 oU cU
  have near : ∀ᶠ t : ℝ in 𝓝 0, 4*t^2 < a^2 ∧ b^2 ≤ a^2-t^2 ∧ t ≤ δ := by
    have na : (4*(0:ℝ)^2) < a^2 := by nlinarith [sq_pos_of_pos ha]
    have nb : b^2 < a^2-(0:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr hb.2) (add_pos ha hb.1)]
    filter_upwards [(isOpen_lt (f := fun t : ℝ => 4*t^2) (g := fun _ => a^2) (by fun_prop) continuous_const).mem_nhds na,
      (isOpen_lt (f := fun _ : ℝ => b^2) (g := fun t => a^2-t^2) continuous_const (by fun_prop)).mem_nhds nb,
      Iio_mem_nhds hδ] with t h n d using ⟨h,n.le,d.le⟩
  obtain ⟨ρ,hρ,good⟩ := Metric.mem_nhds_iff.mp (near.and cover)
  obtain ⟨t,ht,htρ⟩ := exists_between hρ
  have ok := good (show t ∈ ball (0:ℝ) ρ by simpa [Real.dist_eq,abs_of_pos ht] using htρ)
  obtain ⟨width,middle,tδ⟩ := ok.1
  let N := C.piece a t
  have cN := C.compact_piece a t
  have pN := C.piece_subset_U a t
  have center {z : Plane} (hz : z ∈ J ×ˢ Icc (-t) t) :=
    C.middle_square hb.1 hb.2 ht width room middle hz
  obtain ⟨G,rib,marked,fixed⟩ := attach t ⟨ht,tδ⟩ N cN (C.patch.embedded.mono (pN.trans C.inPatch))
    (fun x hx => C.patch.immersion x (C.inPatch (pN hx))) (ok.2 ht middle)
    (C.band_inj.mono (fun _ hz => ball_subset_closedBall (center hz).1))
    (fun _ hz => C.band_regular (center hz).1) (fun _ hz => (center hz).2.1)
    (fun v hv s hs => (center (z := (v,s)) ⟨interior_subset hv,hs⟩).2.2)
  refine ⟨t,ht,width,G,?_,?_⟩
  · change IsRibbon (upperRegion (domain d) (C.movie (a^2) t (t^2)) c) G
    rw [← C.upper_decomposition ha ht width room]
    exact rib
  · intro x hx
    change G x = (F x).1
    by_cases hn : x ∈ N
    · exact (fixed x hn).self_of_nhds
    · have xm := (C.mark_decomposition ha ht width room hx).resolve_right hn
      have xf := mark_mem_frontier xm (regular x xm)
      have same : K ∪ N =ᶠ[𝓝 x] K := by
        filter_upwards [cN.isClosed.isOpen_compl.mem_nhds hn] with y hy using or_iff_left hy
      exact marked ⟨subset_closure (Or.inl ⟨xm.1,xm.2.ge⟩),fun hi => xf.2 (same.mem_interior_iff.mp hi)⟩

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
