/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/Prepared.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketPreparation.FiberSubdivision

namespace Submission.Lib.BR3PacketClasses.Prepared

open Finset
open scoped BigOperators Classical

open Submission.Lib.BR3PacketPreparation.FiberSubdivision

variable {I Q Mark P W : Type*} [DecidableEq I] [DecidableEq Q]
  [DecidableEq Mark] [DecidableEq P] [DecidableEq W]

/-- The earlier whole class, optionally split by an alignment mark. -/
noncomputable def marked (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (q : Q) (b : Mark) : Finset I := pop.filter (fun i => parent i=q ∧ mark q i=b)

abbrev Index (pop : Finset I) (Q Mark : Type*) :=
  Q × Mark × Fin (Nat.log 2 pop.card+1) × Fin (Nat.log 2 pop.card+1)

/-- The final numerical subdivision is fixed for every source before any
output winner is selected. Its coarse cell remains a random statistic. -/
noncomputable def tag (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (i : I) : Index pop Q Mark :=
  let q := parent i
  let b := mark q i
  let F := marked pop parent mark q b
  let levels := levels_le_log_card 2 F (coarse q b) (fine q b) i
  let hlog : Nat.log 2 F.card ≤ Nat.log 2 pop.card :=
    Nat.log_mono_right (card_filter_le _ _)
  (q,b,⟨sizeLevel 2 F (coarse q b) (fine q b) i,
      Nat.lt_succ_of_le (levels.1.trans hlog)⟩,
    ⟨countLevel 2 F (coarse q b) (fine q b) i,
      Nat.lt_succ_of_le (levels.2.trans hlog)⟩)

/-- These are literal accepted fiber-subdivision subclasses. The menu
contains empty members as well, so it is fixed before the current law. -/
noncomputable def family (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (j : Index pop Q Mark) : Finset I :=
  subclass 2 (marked pop parent mark j.1 j.2.1) (coarse j.1 j.2.1) (fine j.1 j.2.1)
    j.2.2.1.val j.2.2.2.val

theorem family_eq_filter (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (j : Index pop Q Mark) :
    family pop parent mark coarse fine j =
      pop.filter (fun i => tag pop parent mark coarse fine i=j) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hiF,ha,hb⟩ := mem_filter.mp hi
    obtain ⟨hip,hq,hm⟩ := mem_filter.mp hiF
    refine mem_filter.mpr ⟨hip,?_⟩
    apply Prod.ext hq
    apply Prod.ext
    · change mark (parent i) i=j.2.1
      rwa [hq]
    · apply Prod.ext
      · apply Fin.ext
        change sizeLevel 2 (marked pop parent mark (parent i) (mark (parent i) i))
          (coarse (parent i) (mark (parent i) i)) (fine (parent i) (mark (parent i) i)) i=j.2.2.1.val
        rwa [hq,hm]
      · apply Fin.ext
        change countLevel 2 (marked pop parent mark (parent i) (mark (parent i) i))
          (coarse (parent i) (mark (parent i) i)) (fine (parent i) (mark (parent i) i)) i=j.2.2.2.val
        rwa [hq,hm]
  · intro hi
    obtain ⟨hip,ht⟩ := mem_filter.mp hi
    have hq : parent i=j.1 := congrArg Prod.fst ht
    have hm : mark j.1 i=j.2.1 := by
      have hh := congrArg (fun t : Index pop Q Mark => t.2.1) ht
      change mark (parent i) i=j.2.1 at hh
      rwa [hq] at hh
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hip,hq,hm⟩,?_,?_⟩
    · have hh := congrArg (fun t : Index pop Q Mark => t.2.2.1.val) ht
      change sizeLevel 2 (marked pop parent mark (parent i) (mark (parent i) i))
        (coarse (parent i) (mark (parent i) i)) (fine (parent i) (mark (parent i) i)) i=j.2.2.1.val at hh
      rwa [hq,hm] at hh
    · have hh := congrArg (fun t : Index pop Q Mark => t.2.2.2.val) ht
      change countLevel 2 (marked pop parent mark (parent i) (mark (parent i) i))
        (coarse (parent i) (mark (parent i) i)) (fine (parent i) (mark (parent i) i)) i=j.2.2.2.val at hh
      rwa [hq,hm] at hh

theorem family_subset_parent (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (j : Index pop Q Mark) :
    family pop parent mark coarse fine j ⊆ pop.filter (fun i => parent i=j.1) := by
  intro i hi
  obtain ⟨hiF,ha,hb⟩ := mem_filter.mp hi
  obtain ⟨hip,hq,hm⟩ := mem_filter.mp hiF
  exact mem_filter.mpr ⟨hip,hq⟩

theorem sum_family [Fintype Q] [Fintype Mark] {M : Type*} [AddCommMonoid M]
    (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (f : I → M) :
    (∑ j, ∑ i ∈ family pop parent mark coarse fine j, f i)=∑ i ∈ pop, f i := by
  simp_rw [family_eq_filter]
  exact Finset.sum_fiberwise pop (tag pop parent mark coarse fine) f

/-- Every positive prepared population inherits the actual two fiber
regularities, with its own coarse cell left variable. -/
theorem family_regularity (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (j : Index pop Q Mark)
    (i : I) (hi : i ∈ family pop parent mark coarse fine j) :
    (2^j.2.2.1.val ≤ (jointFiber (family pop parent mark coarse fine j)
        (coarse j.1 j.2.1) (fine j.1 j.2.1) (coarse j.1 j.2.1 i) (fine j.1 j.2.1 i)).card ∧
      (jointFiber (family pop parent mark coarse fine j)
        (coarse j.1 j.2.1) (fine j.1 j.2.1) (coarse j.1 j.2.1 i) (fine j.1 j.2.1 i)).card <
          2^(j.2.2.1.val+1)) ∧
    (2^j.2.2.2.val ≤ (((family pop parent mark coarse fine j).filter
        (fun t => coarse j.1 j.2.1 t=coarse j.1 j.2.1 i)).image (fine j.1 j.2.1)).card ∧
      (((family pop parent mark coarse fine j).filter
        (fun t => coarse j.1 j.2.1 t=coarse j.1 j.2.1 i)).image (fine j.1 j.2.1)).card <
          2^(j.2.2.2.val+1)) :=
  subclass_regularity (by decide) _ _ _ hi

theorem family_uniform_credit (pop : Finset I) (parent : I → Q) (mark : Q → I → Mark)
    (coarse : Q → Mark → I → P) (fine : Q → Mark → I → W) (j : Index pop Q Mark)
    (i : I) (hi : i ∈ family pop parent mark coarse fine j) (w : W)
    {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ((jointFiber (family pop parent mark coarse fine j)
        (coarse j.1 j.2.1) (fine j.1 j.2.1) (coarse j.1 j.2.1 i) w).card : ℝ) /
      (((family pop parent mark coarse fine j).filter
        (fun t => coarse j.1 j.2.1 t=coarse j.1 j.2.1 i)).card : ℝ) ≤
      e^(((j.2.2.2.val : ℝ)-1)*(Real.log 2/Real.log (1/e))) :=
  uniform_conditional_probability_le_rpow (by decide) _ _ _ hi w he he1

end Submission.Lib.BR3PacketClasses.Prepared
