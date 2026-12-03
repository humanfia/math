/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/OutgoingLaw.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Submission.Lib.BR3PacketCredit.CandidateLaw
import Submission.Lib.BR3PacketPreparation.FiberSubdivision

/-!
The actual returned earlier law in Section 11. Its marginal on the class
label is the current selected endpoint marginal. Its atom law is uniform
inside each retained class. The outgoing conditional probability bound is
proved after mixing over all classes and coarse cells.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators
open Submission.Lib.BR3PacketCredit Submission.Lib.BR3PacketPreparation

/-- A restricted mass of a uniform class law is the corresponding fiber
count times its constant atom weight, including empty classes. -/
theorem uniform_class_event_mass
    {J T : Type*} [Fintype T] [DecidableEq T]
    (pi : J → ℝ) (classes : J → Finset T) (j : J)
    (event : T → Prop) [DecidablePred event] :
    (∑ t, if event t then uniformCandidateLaw pi id classes j t else 0) =
      (pi j / (classes j).card) * ((classes j).filter event).card := by
  classical
  simp only [uniformCandidateLaw, id_eq]
  have hterm (t : T) :
      (if event t then
        if t ∈ classes j then pi j / (classes j).card else 0 else 0) =
      if t ∈ classes j ∧ event t then pi j / (classes j).card else 0 := by
    by_cases he : event t <;> by_cases ht : t ∈ classes j <;> simp [he, ht]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have hfilter : Finset.univ.filter (fun t => t ∈ classes j ∧ event t) =
      (classes j).filter event := by ext t; simp
  rw [hfilter, mul_comm]

/-- The subdivision's conditional credit holds as a raw count inequality
on every coarse cell, with zero-count cells included. -/
theorem subclass_joint_count_le
    {T P W : Type*} [DecidableEq P] [DecidableEq W]
    {base : ℕ} (hbase : 1 < base)
    (F : Finset T) (coarse : T → P) (fine : T → W) (a b : ℕ) (p : P) (w : W) :
    ((FiberSubdivision.jointFiber (FiberSubdivision.subclass base F coarse fine a b)
        coarse fine p w).card : ℝ) ≤
      ((base : ℝ) / (base : ℝ) ^ b) *
        (((FiberSubdivision.subclass base F coarse fine a b).filter
          (fun t => coarse t = p)).card : ℝ) := by
  classical
  let S := FiberSubdivision.subclass base F coarse fine a b
  by_cases hrow : (S.filter (fun t => coarse t = p)).Nonempty
  · have hcard : 0 < ((S.filter (fun t => coarse t = p)).card : ℝ) := by
      exact_mod_cast hrow.card_pos
    obtain ⟨t, ht⟩ := hrow
    obtain ⟨htS, htp⟩ := Finset.mem_filter.mp ht
    have hh := FiberSubdivision.uniform_conditional_probability_le
      hbase F coarse fine htS w
    rw [htp] at hh
    exact (div_le_iff₀ hcard).mp hh
  · have hempty : S.filter (fun t => coarse t = p) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hrow
    have hzero : FiberSubdivision.jointFiber S coarse fine p w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htS, htp, htw⟩ := Finset.mem_filter.mp ht
      have hmem : t ∈ S.filter (fun t => coarse t = p) :=
        Finset.mem_filter.mpr ⟨htS, htp⟩
      simp [hempty] at hmem
    change ((FiberSubdivision.jointFiber S coarse fine p w).card : ℝ) ≤
      _ * ((S.filter (fun t => coarse t = p)).card : ℝ)
    simp only [hzero, hempty, Finset.card_empty, Nat.cast_zero, mul_zero, le_refl]

/-- The returned uniform-class law preserves the selected class marginal
and carries the outgoing conditional credit under the entire mixed law. -/
theorem exists_returned_uniform_credit_law
    {J T P W : Type*} [Fintype J] [Fintype T]
    [DecidableEq J] [DecidableEq T] [DecidableEq P] [DecidableEq W]
    {base : ℕ} (hbase : 1 < base)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j = 1)
    (F : J → Finset T) (coarse : J → T → P) (fine : J → T → W)
    (a : J → ℕ) (b : ℕ)
    (hne : ∀ j, 0 < pi j →
      (FiberSubdivision.subclass base (F j) (coarse j) (fine j) (a j) b).Nonempty) :
    ∃ mu : J → T → ℝ,
      (∀ j t, mu j t = uniformCandidateLaw pi id
        (fun j => FiberSubdivision.subclass base (F j) (coarse j) (fine j) (a j) b) j t) ∧
      (∀ j t, 0 ≤ mu j t) ∧ (∀ j, (∑ t, mu j t) = pi j) ∧
      (∑ j, ∑ t, mu j t) = 1 ∧
      ∀ p w,
        (∑ j, ∑ t, if coarse j t = p ∧ fine j t = w then mu j t else 0) ≤
          ((base : ℝ) / (base : ℝ) ^ b) *
            (∑ j, ∑ t, if coarse j t = p then mu j t else 0) := by
  classical
  let classes (j : J) := FiberSubdivision.subclass base (F j) (coarse j) (fine j) (a j) b
  let mu := uniformCandidateLaw pi id classes
  obtain ⟨hnonneg, hrow, htotal, _, _⟩ :=
    uniformCandidateLaw_spec pi id classes hpi hprob hne
  refine ⟨mu, fun _ _ => rfl, hnonneg, hrow, htotal, ?_⟩
  intro p w
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  dsimp only [mu]
  rw [uniform_class_event_mass pi classes j (fun t => coarse j t = p ∧ fine j t = w),
    uniform_class_event_mass pi classes j (fun t => coarse j t = p)]
  have hh := subclass_joint_count_le hbase (F j) (coarse j) (fine j) (a j) b p w
  have hscaled := mul_le_mul_of_nonneg_left hh
    (div_nonneg (hpi j) (Nat.cast_nonneg (classes j).card))
  dsimp only [FiberSubdivision.jointFiber] at hscaled
  nlinarith [hscaled]

end Submission.Lib.BR3PacketCut
