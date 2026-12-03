/-
Adapted from: here:o044

Finite packet preparation, session x0225, branch x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/FiberSubdivision.lean (commits 8b1788e and 0e2356f).
-/

import Mathlib

/-!
The two numerical subdivisions in Section 11. A first tag records the size
of an occupied `(P,W)` fiber. A second records the number of represented
`W` values at `P` after that first subdivision. Both tags are shared across
different coarse cells; the coarse cell itself is never fixed as a tag.
-/

namespace Submission.Lib.BR3PacketPreparation.FiberSubdivision

open scoped BigOperators

variable {T P W : Type*} [DecidableEq P] [DecidableEq W]

/-- An original joint coarse/fine fiber. -/
def jointFiber (F : Finset T) (coarse : T → P) (fine : T → W) (p : P) (w : W) :
    Finset T := F.filter fun t => coarse t = p ∧ fine t = w

/-- The first numerical tag. -/
def sizeLevel (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W) (t : T) :
    ℕ := Nat.log base (jointFiber F coarse fine (coarse t) (fine t)).card

/-- Fine values represented at one coarse cell within a first numerical tag. -/
def fineValues (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W)
    (a : ℕ) (p : P) : Finset W :=
  (F.filter fun t => coarse t = p ∧ sizeLevel base F coarse fine t = a).image fine

/-- The second numerical tag. -/
def countLevel (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W) (t : T) :
    ℕ := Nat.log base (fineValues base F coarse fine
      (sizeLevel base F coarse fine t) (coarse t)).card

/-- A subclass with the two numerical tags fixed, across all coarse cells. -/
def subclass (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W)
    (a b : ℕ) : Finset T :=
  F.filter fun t => sizeLevel base F coarse fine t = a ∧
    countLevel base F coarse fine t = b

/-- The tags are constant on each original joint fiber. -/
theorem levels_eq_of_same_fiber
    (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W)
    {s t : T} (hc : coarse s = coarse t) (hf : fine s = fine t) :
    sizeLevel base F coarse fine s = sizeLevel base F coarse fine t ∧
    countLevel base F coarse fine s = countLevel base F coarse fine t := by
  have ha : sizeLevel base F coarse fine s = sizeLevel base F coarse fine t := by
    simp only [sizeLevel, hc, hf]
  exact ⟨ha, by simp only [countLevel, ha, hc]⟩

/-- An occupied joint fiber survives the subclass subdivision in full. -/
theorem jointFiber_subclass_eq
    (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W)
    {a b : ℕ} {t : T} (ht : t ∈ subclass base F coarse fine a b) :
    jointFiber (subclass base F coarse fine a b) coarse fine (coarse t) (fine t) =
      jointFiber F coarse fine (coarse t) (fine t) := by
  classical
  obtain ⟨htF, hta, htb⟩ := Finset.mem_filter.mp ht
  ext s
  constructor
  · intro hs
    obtain ⟨hsS, hsc, hsf⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsS).1, hsc, hsf⟩
  · intro hs
    obtain ⟨hsF, hsc, hsf⟩ := Finset.mem_filter.mp hs
    obtain ⟨ha, hb⟩ := levels_eq_of_same_fiber base F coarse fine hsc hsf
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hsF, ha.trans hta, hb.trans htb⟩, hsc, hsf⟩

/-- At an occupied coarse cell, fixing the second tag removes none of the
fine values in the first tag. -/
theorem fineValues_subclass_eq
    (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W)
    {a b : ℕ} {t : T} (ht : t ∈ subclass base F coarse fine a b) :
    ((subclass base F coarse fine a b).filter (fun s => coarse s = coarse t)).image fine =
      fineValues base F coarse fine a (coarse t) := by
  classical
  obtain ⟨htF, hta, htb⟩ := Finset.mem_filter.mp ht
  apply congrArg (fun S : Finset T => S.image fine)
  ext s
  simp only [Finset.mem_filter, subclass]
  constructor
  · rintro ⟨⟨hsF, hsa, hsb⟩, hsc⟩
    exact ⟨hsF, hsc, hsa⟩
  · rintro ⟨hsF, hsc, hsa⟩
    refine ⟨⟨hsF, hsa, ?_⟩, hsc⟩
    simpa only [countLevel, hsa, hta, hsc] using htb

/-- Both numerical tags have a common finite range, independent of the
coarse cell and fine label. -/
theorem levels_le_log_card
    (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W) (t : T) :
    sizeLevel base F coarse fine t ≤ Nat.log base F.card ∧
    countLevel base F coarse fine t ≤ Nat.log base F.card := by
  constructor
  · exact Nat.log_mono_right (Finset.card_filter_le _ _)
  · apply Nat.log_mono_right
    exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-- Exact multiplicative regularity of every occupied joint fiber and the
number of represented fine values after the two numerical subdivisions. -/
theorem subclass_regularity
    {base : ℕ} (hbase : 1 < base)
    (F : Finset T) (coarse : T → P) (fine : T → W)
    {a b : ℕ} {t : T} (ht : t ∈ subclass base F coarse fine a b) :
    (base ^ a ≤ (jointFiber (subclass base F coarse fine a b)
        coarse fine (coarse t) (fine t)).card ∧
      (jointFiber (subclass base F coarse fine a b)
        coarse fine (coarse t) (fine t)).card < base ^ (a + 1)) ∧
    (base ^ b ≤ (((subclass base F coarse fine a b).filter
        (fun s => coarse s = coarse t)).image fine).card ∧
      (((subclass base F coarse fine a b).filter
        (fun s => coarse s = coarse t)).image fine).card < base ^ (b + 1)) := by
  classical
  obtain ⟨htF, hta, htb⟩ := Finset.mem_filter.mp ht
  have hsizepos : (jointFiber F coarse fine (coarse t) (fine t)).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨htF, rfl, rfl⟩⟩
  have hcountpos : (fineValues base F coarse fine a (coarse t)).Nonempty :=
    ⟨fine t, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, rfl, hta⟩, rfl⟩⟩
  have ha : Nat.log base (jointFiber F coarse fine (coarse t) (fine t)).card = a := hta
  have hb : Nat.log base (fineValues base F coarse fine a (coarse t)).card = b := by
    simpa only [countLevel, hta] using htb
  rw [jointFiber_subclass_eq base F coarse fine ht,
    fineValues_subclass_eq base F coarse fine ht]
  constructor
  · constructor
    · simpa only [ha] using Nat.pow_log_le_self base hsizepos.card_pos.ne'
    · simpa only [ha, Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self hbase (jointFiber F coarse fine (coarse t) (fine t)).card
  · constructor
    · simpa only [hb] using Nat.pow_log_le_self base hcountpos.card_pos.ne'
    · simpa only [hb, Nat.succ_eq_add_one] using
        Nat.lt_pow_succ_log_self hbase (fineValues base F coarse fine a (coarse t)).card

/-- The subdivision has only `(log_base #F + 1)^2` possible numerical tags. -/
def tags (base : ℕ) (F : Finset T) (coarse : T → P) (fine : T → W) (t : T) :
    Fin (Nat.log base F.card + 1) × Fin (Nat.log base F.card + 1) :=
  (⟨sizeLevel base F coarse fine t,
      Nat.lt_succ_of_le (levels_le_log_card base F coarse fine t).1⟩,
    ⟨countLevel base F coarse fine t,
      Nat.lt_succ_of_le (levels_le_log_card base F coarse fine t).2⟩)

/-- The conditional fine-label probability under the uniform subclass law
has the required reciprocal fine-count bound. No coarse cell is selected. -/
theorem uniform_conditional_probability_le
    {base : ℕ} (hbase : 1 < base)
    (F : Finset T) (coarse : T → P) (fine : T → W)
    {a b : ℕ} {t : T} (ht : t ∈ subclass base F coarse fine a b) (w : W) :
    ((jointFiber (subclass base F coarse fine a b) coarse fine
        (coarse t) w).card : ℝ) /
      (((subclass base F coarse fine a b).filter
        (fun s => coarse s = coarse t)).card : ℝ) ≤
      (base : ℝ) / (base : ℝ) ^ b := by
  classical
  let S := subclass base F coarse fine a b
  let G := S.filter fun s => coarse s = coarse t
  have hGpos : 0 < G.card := Finset.card_pos.mpr
    ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  have hsize (v : W) (hv : v ∈ G.image fine) :
      base ^ a ≤ (G.filter (fun s => fine s = v)).card := by
    obtain ⟨s, hs, hsv⟩ := Finset.mem_image.mp hv
    obtain ⟨hsS, hsc⟩ := Finset.mem_filter.mp hs
    have hreg := (subclass_regularity hbase F coarse fine hsS).1.1
    have heq : G.filter (fun s => fine s = v) =
        jointFiber S coarse fine (coarse s) (fine s) := by
      ext u
      simp only [G, jointFiber, Finset.mem_filter, hsc, hsv, and_assoc]
    rw [heq]
    exact hreg
  have htotal : base ^ a * base ^ b ≤ G.card := by
    have hcount := (subclass_regularity hbase F coarse fine ht).2.1
    have hlower := Finset.mul_card_image_le_card G (base ^ a) hsize
    exact (Nat.mul_le_mul_left (base ^ a) hcount).trans hlower
  have hupper : (jointFiber S coarse fine (coarse t) w).card ≤ base ^ (a + 1) := by
    rcases (jointFiber S coarse fine (coarse t) w).eq_empty_or_nonempty with he | ⟨s, hs⟩
    · simp [he]
    · obtain ⟨hsS, hsc, hsf⟩ := Finset.mem_filter.mp hs
      have hreg := (subclass_regularity hbase F coarse fine hsS).1.2
      simpa only [hsc, hsf] using hreg.le
  have hcross : (jointFiber S coarse fine (coarse t) w).card * base ^ b ≤
      base * G.card := by
    calc
      _ ≤ base ^ (a + 1) * base ^ b := Nat.mul_le_mul_right (base ^ b) hupper
      _ = base * (base ^ a * base ^ b) := by rw [pow_succ]; ring
      _ ≤ base * G.card := Nat.mul_le_mul_left base htotal
  have hbaser : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  apply (div_le_div_iff₀ (by exact_mod_cast hGpos : 0 < (G.card : ℝ))
    (pow_pos hbaser b)).mpr
  exact_mod_cast hcross

/-- The same probability bound in the depth units of the packet argument.
The outgoing credit is `b * step`, with only one numerical-bin step lost. -/
theorem uniform_conditional_probability_le_rpow
    {base : ℕ} (hbase : 1 < base)
    (F : Finset T) (coarse : T → P) (fine : T → W)
    {a b : ℕ} {t : T} (ht : t ∈ subclass base F coarse fine a b) (w : W)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ((jointFiber (subclass base F coarse fine a b) coarse fine
        (coarse t) w).card : ℝ) /
      (((subclass base F coarse fine a b).filter
        (fun s => coarse s = coarse t)).card : ℝ) ≤
      e ^ (((b : ℝ) - 1) * (Real.log base / Real.log (1 / e))) := by
  have hbaser : 0 < (base : ℝ) := by exact_mod_cast (by omega : 0 < base)
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog : Real.log e = -Real.log (1 / e) := by simp [one_div]
  have hratio : (base : ℝ) / (base : ℝ) ^ b =
      e ^ (((b : ℝ) - 1) * (Real.log base / Real.log (1 / e))) := by
    apply Real.log_injOn_pos
      (div_pos hbaser (pow_pos hbaser b)) (Real.rpow_pos_of_pos he _)
    rw [Real.log_div hbaser.ne' (pow_pos hbaser b).ne', Real.log_pow,
      Real.log_rpow he, hlog]
    field_simp [hell.ne']
    ring
  rw [← hratio]
  exact uniform_conditional_probability_le hbase F coarse fine ht w

end Submission.Lib.BR3PacketPreparation.FiberSubdivision
