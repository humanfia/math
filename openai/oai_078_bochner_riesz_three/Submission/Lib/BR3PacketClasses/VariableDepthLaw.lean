/-
Adapted from: here:o016

Uniform laws with variable binary levels in a common numerical depth bin.
-/

import Submission.Lib.BR3PacketClasses.BinaryScales
import Submission.Lib.BR3PacketClasses.Quantization
import Submission.Lib.BR3PacketCut.OutgoingLaw

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketPreparation

/-- Actual uniform source laws for varying binary subdivision levels.
Only a common numerical lower depth is needed when the classes are mixed. -/
theorem exists_variable_depth_uniform_law {J T P W : Type*}
    [Fintype J] [Fintype T] [DecidableEq P] [DecidableEq W]
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (F : J → Finset T) (coarse : J → T → P) (fine : J → T → W)
    (a b : J → ℕ) {e k : ℝ} (he : 0 < e) (he1 : e < 1)
    (hdepth : ∀ j, 0 < pi j → k ≤ (b j : ℝ)*(Real.log 2/Real.log (1/e)))
    (hne : ∀ j, 0 < pi j →
      (FiberSubdivision.subclass 2 (F j) (coarse j) (fine j) (a j) (b j)).Nonempty) :
    let step := Real.log 2/Real.log (1/e)
    let classes := fun j => FiberSubdivision.subclass 2 (F j) (coarse j) (fine j) (a j) (b j)
    ∃ mu : J → T → ℝ,
      (∀ j t, mu j t=Submission.Lib.BR3PacketCredit.uniformCandidateLaw pi id classes j t) ∧
      (∀ j t, 0 ≤ mu j t) ∧ (∀ j, (∑ t, mu j t)=pi j) ∧ (∑ j, ∑ t, mu j t)=1 ∧
      ∀ p w, (∑ j, ∑ t, if coarse j t=p ∧ fine j t=w then mu j t else 0) ≤
        e^(k-step)*(∑ j, ∑ t, if coarse j t=p then mu j t else 0) := by
  classical
  dsimp only
  let classes := fun j => FiberSubdivision.subclass 2 (F j) (coarse j) (fine j) (a j) (b j)
  let mu := Submission.Lib.BR3PacketCredit.uniformCandidateLaw pi id classes
  obtain ⟨hnn,hrow,hsum,-,-⟩ := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    pi id classes hpi hprob hne
  refine ⟨mu,fun _ _ => rfl,hnn,hrow,hsum,?_⟩
  intro p w
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  dsimp only [mu]
  rw [Submission.Lib.BR3PacketCut.uniform_class_event_mass pi classes j
      (fun t => coarse j t=p ∧ fine j t=w),
    Submission.Lib.BR3PacketCut.uniform_class_event_mass pi classes j (fun t => coarse j t=p)]
  by_cases hj : 0 < pi j
  · have hraw := Submission.Lib.BR3PacketCut.subclass_joint_count_le
      (by decide : 1 < (2 : ℕ)) (F j) (coarse j) (fine j) (a j) (b j) p w
    rw [Nat.cast_ofNat,binary_credit_ratio_eq he he1] at hraw
    have hfactor : e^((b j : ℝ)*(Real.log 2/Real.log (1/e))-Real.log 2/Real.log (1/e)) ≤
        e^(k-Real.log 2/Real.log (1/e)) :=
      Real.rpow_le_rpow_of_exponent_ge he he1.le (sub_le_sub_right (hdepth j hj) _)
    have hnnj : 0 ≤ pi j/(classes j).card := div_nonneg (hpi j) (Nat.cast_nonneg _)
    have hscaled := mul_le_mul_of_nonneg_left hraw hnnj
    have hscale := mul_le_mul_of_nonneg_right hfactor
      (mul_nonneg hnnj (Nat.cast_nonneg ((classes j).filter (fun t => coarse j t=p)).card))
    dsimp only [FiberSubdivision.jointFiber] at hscaled
    nlinarith [hscaled,hscale]
  · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
    simp only [hz,zero_div,zero_mul,mul_zero,le_refl]

/-- A common coarse numerical bin controls all actual binary depths.
The lower endpoint is clipped at zero, including the zero bin. -/
theorem common_depth_bin_bounds {H xi : ℝ} (hxi : 0 < xi)
    (q : Fin (⌈H/xi⌉₊+1)) {x : ℝ} (hx0 : 0 ≤ x) (hxH : x ≤ H)
    (htag : ceilTag H xi x=q) :
    0 ≤ max 0 ((q.val : ℝ)*xi-xi) ∧
      max 0 ((q.val : ℝ)*xi-xi) ≤ x ∧ x ≤ max 0 ((q.val : ℝ)*xi-xi)+xi := by
  have hb := ceilTag_bounds hxi hx0 hxH
  rw [htag] at hb
  refine ⟨le_max_left _ _,max_le hx0 hb.1.le,?_⟩
  linarith [le_max_right 0 ((q.val : ℝ)*xi-xi)]

end Submission.Lib.BR3PacketClasses
