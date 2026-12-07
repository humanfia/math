import Mathlib

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators Classical

/-- Raw conditional counting bounds survive forgetting a deterministic
part of the coarse key. The original label types may be infinite. -/
theorem fiber_ratio_coarsen {T P Q W : Type*}
    [DecidableEq T] [DecidableEq P] [DecidableEq Q] [DecidableEq W]
    (cls : Finset T) (coarse : T → P) (physical : T → Q) (fine : T → W)
    (decode : P → Q) (hdecode : ∀ t ∈ cls, physical t = decode (coarse t))
    {c : ℝ}
    (hbound : ∀ p w, (((cls.filter (fun t => coarse t = p ∧ fine t = w)).card : ℝ)) ≤
      c * ((cls.filter (fun t => coarse t = p)).card : ℝ)) (q : Q) (w : W) :
    (((cls.filter (fun t => physical t = q ∧ fine t = w)).card : ℝ)) ≤
      c * ((cls.filter (fun t => physical t = q)).card : ℝ) := by
  classical
  let keys := (cls.image coarse).filter (fun p => decode p = q)
  have hcount (pred : T → Prop) [DecidablePred pred] :
      (((cls.filter (fun t => physical t = q ∧ pred t)).card : ℝ)) =
        ∑ p ∈ keys, (((cls.filter (fun t => coarse t = p ∧ pred t)).card : ℝ)) := by
    have hm : (↑(cls.filter (fun t => physical t = q ∧ pred t)) : Set T).MapsTo coarse keys := by
      intro t ht
      obtain ⟨hc, hq, _⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem coarse hc, (hdecode t hc).symm.trans hq⟩
    have hs := Finset.card_eq_sum_card_fiberwise hm
    rw [hs, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hd : decode p = q := (Finset.mem_filter.mp hp).2
    congr 1
    apply congrArg Finset.card
    apply Finset.ext
    intro t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hc, _, hpred⟩, he⟩
      exact ⟨hc, he, hpred⟩
    · rintro ⟨hc, he, hpred⟩
      exact ⟨⟨hc, (hdecode t hc).trans ((congrArg decode he).trans hd), hpred⟩, he⟩
  have hl := hcount (fun t => fine t = w)
  have hr := hcount (fun _ => True)
  simp only [and_true] at hr
  rw [hl, hr, Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _ => hbound p w)

set_option backward.isDefEq.respectTransparency false in
/-- Injectively placing a source class among physical observations
preserves all conditional count bounds when its actual labels agree. -/
theorem fiber_ratio_image {T U P W : Type*}
    [DecidableEq T] [DecidableEq U] [DecidableEq P] [DecidableEq W]
    (cls : Finset T) (emb : T → U) (hinj : Function.Injective emb)
    (key : T → P) (outKey : U → P) (fine : T → W) (outFine : U → W)
    (hkey : ∀ t ∈ cls, outKey (emb t) = key t)
    (hfine : ∀ t ∈ cls, outFine (emb t) = fine t) {c : ℝ}
    (hbound : ∀ p w, (((cls.filter (fun t => key t = p ∧ fine t = w)).card : ℝ)) ≤
      c * ((cls.filter (fun t => key t = p)).card : ℝ)) (p : P) (w : W) :
    ((((cls.image emb).filter (fun t => outKey t = p ∧ outFine t = w)).card : ℝ)) ≤
      c * (((cls.image emb).filter (fun t => outKey t = p)).card : ℝ) := by
  classical
  have hj : cls.filter (fun t => outKey (emb t) = p ∧ outFine (emb t) = w) =
      cls.filter (fun t => key t = p ∧ fine t = w) := by
    apply Finset.filter_congr
    intro t ht
    rw [hkey t ht, hfine t ht]
  have hk : cls.filter (fun t => outKey (emb t) = p) =
      cls.filter (fun t => key t = p) := by
    apply Finset.filter_congr
    intro t ht
    rw [hkey t ht]
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj,
    Finset.filter_image, Finset.card_image_of_injective _ hinj, hj, hk]
  exact hbound p w

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
