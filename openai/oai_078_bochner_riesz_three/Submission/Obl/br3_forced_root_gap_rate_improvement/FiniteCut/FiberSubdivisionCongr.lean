import Submission.Lib.BR3PacketPreparation.FiberSubdivision

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.FiberSubdivision

open Submission.Lib.BR3PacketPreparation.FiberSubdivision

variable {T P W : Type*} [DecidableEq P] [DecidableEq W]
  (F : Finset T) (coarse coarse' : T → P) (fine fine' : T → W)
  (hc : ∀ t ∈ F, coarse t = coarse' t) (hf : ∀ t ∈ F, fine t = fine' t)

include hc hf

/-- Numerical fibers depend only on labels on the prepared population. -/
theorem jointFiber_congr_on (p : P) (w : W) :
    jointFiber F coarse fine p w = jointFiber F coarse' fine' p w := by
  apply Finset.filter_congr
  intro t ht
  rw [hc t ht, hf t ht]

theorem sizeLevel_congr_on (base : ℕ) (t : T) (ht : t ∈ F) :
    sizeLevel base F coarse fine t = sizeLevel base F coarse' fine' t := by
  unfold sizeLevel
  rw [jointFiber_congr_on F coarse coarse' fine fine' hc hf, hc t ht, hf t ht]

theorem fineValues_congr_on (base a : ℕ) (p : P) :
    fineValues base F coarse fine a p = fineValues base F coarse' fine' a p := by
  have hs : F.filter (fun t => coarse t = p ∧ sizeLevel base F coarse fine t = a) =
      F.filter (fun t => coarse' t = p ∧ sizeLevel base F coarse' fine' t = a) := by
    apply Finset.filter_congr
    intro t ht
    rw [hc t ht, sizeLevel_congr_on F coarse coarse' fine fine' hc hf base t ht]
  unfold fineValues
  rw [hs]
  apply Finset.image_congr
  intro t ht
  exact hf t (Finset.mem_filter.mp ht).1

theorem countLevel_congr_on (base : ℕ) (t : T) (ht : t ∈ F) :
    countLevel base F coarse fine t = countLevel base F coarse' fine' t := by
  unfold countLevel
  rw [fineValues_congr_on F coarse coarse' fine fine' hc hf,
    sizeLevel_congr_on F coarse coarse' fine fine' hc hf base t ht, hc t ht]

/-- In particular a class-dependent physical normal field may be
replaced by its coarse-cell decoder once the finite geometric mark is
fixed. The numerical subclass remains LITERALLY the same population. -/
theorem subclass_congr_on (base a b : ℕ) :
    subclass base F coarse fine a b = subclass base F coarse' fine' a b := by
  apply Finset.filter_congr
  intro t ht
  rw [sizeLevel_congr_on F coarse coarse' fine fine' hc hf base t ht,
    countLevel_congr_on F coarse coarse' fine fine' hc hf base t ht]

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.FiberSubdivision
