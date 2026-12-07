import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.LocalMovie
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Endpoints

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open scoped Topology unitInterval

private theorem dense_realPoint : DenseRange realPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact e.surjective.denseRange.comp (DenseRange.piMap (fun _ => Rat.denseRange_cast)) e.continuous

theorem movie_of_motion {n : ℕ} {p q : Fin n → Loop} (hp : LinkValid p) (hq : LinkValid q)
    (motion : Motion p q) : Movie p q := by
  classical
  obtain ⟨V,endsAt,hs,hd,hc⟩ := motion
  let m (i : Fin n) := (V 0 i).vertices.length
  have hm (i) : 3 ≤ m i := (V 0 i).three_le
  let (i : Fin n) : NeZero (m i) := ⟨by have := hm i; omega⟩
  let X (t : unitInterval) := locations (m := m) (V t)
  have len (t i) : (V t i).vertices.length = m i := (hs t i).2
  choose B hB using (fun t => box_at (V t) (len t) (fun i => (hs t i).1) (hd t))
  let O (t : unitInterval) : Set unitInterval := ⋂ k : Vtx m, {s | X s k ∈ (B t).U k}
  have hopen (t) : IsOpen (O t) := isOpen_iInter_of_finite fun k =>
    ((B t).isOpen_U k).preimage (hc k.1 k.2)
  have self (t) : t ∈ O t := mem_iInter.mpr (hB t)
  obtain ⟨t,zero,mono,⟨N,top⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    hopen (fun s _ => mem_iUnion.mpr ⟨s,self s⟩)
  have reach (j : ℕ) (A : FrameBox m) (ha : ∀ k, X (t j) k ∈ A.U k)
      (x : Vtx m → Point) (hx : A.Fits x) : Movie p (linkLoops x) := by
    induction j generalizing A x with
    | zero =>
      rw [zero] at ha
      obtain ⟨y,hy,hl⟩ := endpoint_frame hp (len 0) (fun i => (endsAt i).1) A ha
      exact (same_loci hp (A.simple_valid hy hm) (fun i => (hl i).symm)).trans (A.movie hm hy hx)
    | succ j ih =>
      obtain ⟨s,hab⟩ := sub j
      have hle := mono (Nat.le_succ j)
      have left := mem_iInter.mp (hab (left_mem_Icc.mpr hle))
      have right := mem_iInter.mp (hab (right_mem_Icc.mpr hle))
      have both (k) : ∃ z : Point, realPoint z ∈ (B s).U k ∩ A.U k :=
        dense_realPoint.exists_mem_open (((B s).isOpen_U k).inter (A.isOpen_U k))
          ⟨X (t (j+1)) k, right k, ha k⟩
      choose y hy using both
      exact (ih (B s) left y (fun k => (hy k).1)).trans (A.movie hm (fun k => (hy k).2) hx)
  obtain ⟨y,hy,hl⟩ := endpoint_frame hq (len 1) (fun i => (endsAt i).2) (B 1) (hB 1)
  exact (reach N (B 1) (fun k => top N le_rfl ▸ hB 1 k) y hy).trans
    (same_loci ((B 1).simple_valid hy hm) hq hl)

end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
