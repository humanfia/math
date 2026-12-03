/-
Adapted from: here:o084
Credit coarsening and literal retained-class counts developed by x0308.
-/
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3PacketCut.ConditionalCopies
import Submission.Lib.BR3PacketClasses.PhysicalCredit

namespace Submission.Lib.BR3PreparedPrecision

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

private theorem joint_fiber_filtered {Ω P W : Type*} [Fintype Ω]
    (p : Ω → ℝ) (fine : Ω → W) (coarse : Ω → P) (w : W) (c : P) :
    fiberMass p (fun ω => (fine ω, coarse ω)) (w, c) =
      fiberMass (fun ω => if fine ω = w then p ω else 0) coarse c := by
  classical
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hf : fine ω = w <;> by_cases hc : coarse ω = c <;>
    simp [hf, hc, Prod.mk.injEq]

private theorem credit_coarsening_finite {Ω P Q W : Type*} [Fintype Ω] [Fintype P]
    (p : Ω → ℝ) (fine : Ω → W) (coarse : Ω → P) (decode : P → Q) (gain : ℝ)
    (hcredit : ∀ c w, fiberMass p (fun ω => (fine ω, coarse ω)) (w, c) ≤
      gain * fiberMass p coarse c) (q : Q) (w : W) :
    fiberMass p (fun ω => (fine ω, decode (coarse ω))) (w, q) ≤
      gain * fiberMass p (fun ω => decode (coarse ω)) q := by
  classical
  let pw : Ω → ℝ := fun ω => if fine ω = w then p ω else 0
  rw [joint_fiber_filtered]
  change fiberMass pw (decode ∘ coarse) q ≤ _
  rw [← fiberMass_comp pw coarse decode q]
  calc
    _ ≤ ∑ c : P, if decode c = q then gain * fiberMass p coarse c else 0 := by
      unfold fiberMass
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : decode c = q
      · simp only [ite_eq_left hc]
        change fiberMass pw coarse c ≤ gain * fiberMass p coarse c
        rw [← joint_fiber_filtered p fine coarse w c]
        exact hcredit c w
      · simp only [ite_eq_right hc, le_refl]
    _ = gain * fiberMass (fiberMass p coarse) decode q := by
      unfold fiberMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> ring
    _ = _ := congrArg (fun v => gain * v) (fiberMass_comp p coarse decode q)

/-- Forgetting part of a coarse label preserves a common conditional
point-probability bound for the SAME fine observable. Neither the old nor
the new label alphabet has to be finite: only the actual sample is finite.
No injectivity of the decoder is required. -/
theorem pointwise_credit_of_coarsening {Ω P Q W : Type*} [Fintype Ω]
    (p : Ω → ℝ) (fine : Ω → W) (coarse : Ω → P) (decode : P → Q) (gain : ℝ)
    (hcredit : ∀ c w, fiberMass p (fun ω => (fine ω, coarse ω)) (w, c) ≤
      gain * fiberMass p coarse c) (q : Q) (w : W) :
    fiberMass p (fun ω => (fine ω, decode (coarse ω))) (w, q) ≤
      gain * fiberMass p (fun ω => decode (coarse ω)) q := by
  classical
  let cells := Finset.univ.image coarse
  let P' := {c : P // c ∈ cells}
  let coarse' : Ω → P' := fun ω => ⟨coarse ω, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hbound (c : P') (w : W) :
      fiberMass p (fun ω => (fine ω, coarse' ω)) (w, c) ≤
        gain * fiberMass p coarse' c := by
    have hcoarse := Submission.Lib.BR3PacketCut.fiberMass_injective_label p coarse'
      Subtype.val Subtype.val_injective c
    have hjoint := Submission.Lib.BR3PacketCut.fiberMass_injective_label p
      (fun ω => (fine ω, coarse' ω)) (fun a : W × P' => (a.1, a.2.val))
      (fun _ _ h => Prod.ext (congrArg (fun a : W × P => a.1) h)
        (Subtype.ext (congrArg (fun a : W × P => a.2) h))) (w, c)
    rw [← hcoarse, ← hjoint]
    exact hcredit c.val w
  exact credit_coarsening_finite p fine coarse' (fun c => decode c.val) gain hbound q w

/-- On a retained class, a fixed relative mark decodes its physical
coarse cell. Credit in nominal cells therefore gives credit in physical
cells, with no refinement multiplicity or additional probability loss. -/
theorem pointwise_credit_of_decoded_coarse {Ω P Q W : Type*} [Fintype Ω]
    (p : Ω → ℝ) (fine : Ω → W) (nominal : Ω → P) (physical : Ω → Q)
    (decode : P → Q) (gain : ℝ) (hdecode : ∀ ω, physical ω = decode (nominal ω))
    (hcredit : ∀ c w, fiberMass p (fun ω => (fine ω, nominal ω)) (w, c) ≤
      gain * fiberMass p nominal c) (q : Q) (w : W) :
    fiberMass p (fun ω => (fine ω, physical ω)) (w, q) ≤
      gain * fiberMass p physical q := by
  have heq : physical = fun ω => decode (nominal ω) := funext hdecode
  rw [heq]
  exact pointwise_credit_of_coarsening p fine nominal decode gain hcredit q w

/-- Decoding is needed only on the actual support of the law. -/
theorem pointwise_credit_of_support_decoded_coarse {Ω P Q W : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (fine : Ω → W)
    (nominal : Ω → P) (physical : Ω → Q) (decode : P → Q) (gain : ℝ)
    (hdecode : ∀ ω, 0 < p ω → physical ω = decode (nominal ω))
    (hcredit : ∀ c w, fiberMass p (fun ω => (fine ω, nominal ω)) (w, c) ≤
      gain * fiberMass p nominal c) (q : Q) (w : W) :
    fiberMass p (fun ω => (fine ω, physical ω)) (w, q) ≤
      gain * fiberMass p physical q := by
  rw [Submission.Lib.BR3PacketClasses.fiberMass_eq_on_positive p hp physical
      (fun ω => decode (nominal ω)) hdecode q,
    Submission.Lib.BR3PacketClasses.fiberMass_eq_on_positive p hp
      (fun ω => (fine ω, physical ω)) (fun ω => (fine ω, decode (nominal ω)))
      (fun ω hω => Prod.ext rfl (hdecode ω hω)) (w, q)]
  exact pointwise_credit_of_coarsening p fine nominal decode gain hcredit q w

private theorem fiberMass_indicator_finset {Ω A : Type*} [Fintype Ω]
    (F : Finset Ω) (obs : Ω → A) (a : A) :
    fiberMass (fun ω => if ω ∈ F then (1 : ℝ) else 0) obs a =
      ((F.filter fun ω => obs ω = a).card : ℝ) := by
  classical
  unfold fiberMass
  have ht (ω : Ω) :
      (if obs ω = a then (if ω ∈ F then (1 : ℝ) else 0) else 0) =
        if ω ∈ F ∧ obs ω = a then 1 else 0 := by
    by_cases hω : ω ∈ F <;> by_cases ho : obs ω = a <;> simp [hω, ho]
  simp_rw [ht]
  rw [Finset.sum_boole]
  congr 2
  ext ω
  simp

/-- The nominal numerical subdivision's fiber count bound passes to
the literal physical coarse cells. A fixed code may decode many nominal
cells to one physical cell; no inverse list or multiplicity is charged. -/
theorem class_credit_of_coarse_decode {Ω P Q W : Type*} [Fintype Ω]
    (F : Finset Ω) (fine : Ω → W) (nominal : Ω → P) (physical : Ω → Q)
    (decode : P → Q) (gain : ℝ)
    (hdecode : ∀ ω ∈ F, physical ω = decode (nominal ω))
    (hcredit : ∀ c w, (((F.filter fun ω => nominal ω = c ∧ fine ω = w).card : ℝ)) ≤
      gain * (F.filter fun ω => nominal ω = c).card) (q : Q) (w : W) :
    (((F.filter fun ω => physical ω = q ∧ fine ω = w).card : ℝ)) ≤
      gain * (F.filter fun ω => physical ω = q).card := by
  classical
  let p : Ω → ℝ := fun ω => if ω ∈ F then 1 else 0
  have hp (ω : Ω) : 0 ≤ p ω := by dsimp only [p]; split_ifs <;> norm_num
  have hdecoded (ω : Ω) (hω : 0 < p ω) : physical ω = decode (nominal ω) := by
    have hmem : ω ∈ F := by
      by_contra hn
      simp only [p, ite_eq_right hn, lt_self_iff_false] at hω
    exact hdecode ω hmem
  have hpoint (c : P) (w : W) :
      fiberMass p (fun ω => (fine ω, nominal ω)) (w, c) ≤ gain * fiberMass p nominal c := by
    simpa only [p, fiberMass_indicator_finset, Prod.mk.injEq, and_comm] using hcredit c w
  have hh := pointwise_credit_of_support_decoded_coarse p hp fine nominal physical decode gain
    hdecoded hpoint q w
  simpa only [p, fiberMass_indicator_finset, Prod.mk.injEq, and_comm] using hh

end Submission.Lib.BR3PreparedPrecision
