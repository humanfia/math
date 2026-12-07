import Submission.ContourSplit

namespace Submission.BoundarySide

open scoped Classical

variable {α : Type*} [Fintype α]

noncomputable section

local instance : DecidableEq α := Classical.decEq α

/-- A two-valued label transported by every step of the boundary
permutation obtained by cutting `f` at `a` and `b`. -/
structure CutSideLabel (f : Equiv.Perm α) (a b : α) where
  side : α → Prop
  step :
    ∀ x, side x ↔ side ((f * Equiv.swap a b) x)
  anchors_opposite : side a ↔ ¬side b

namespace CutSideLabel

variable {f : Equiv.Perm α} {a b : α}

omit [Fintype α] in
/-- The label is preserved by every nonnegative iterate of the split
boundary permutation. -/
lemma side_pow (L : CutSideLabel f a b) (x : α) :
    ∀ n : ℕ,
      L.side x ↔
        L.side (((f * Equiv.swap a b) ^ n) x) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (L.step _)

/-- Consequently the label is unchanged on every split boundary cycle. -/
lemma side_iff_of_sameCycle
    (L : CutSideLabel f a b) {x y : α}
    (hxy : (f * Equiv.swap a b).SameCycle x y) :
    L.side x ↔ L.side y := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  simpa [hn] using L.side_pow x n

end CutSideLabel

/-- The two cycles created by cutting one ordered permutation orbit carry
a canonical transported Boolean label: membership in the split cycle of
the left cut anchor. -/
noncomputable def splitCycleLabel
    (f : Equiv.Perm α) (a b : α)
    (hab : f.SameCycle a b) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      CutSideLabel f a b := by
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  intro habOrder
  refine
    { side := fun x => (f * Equiv.swap a b).SameCycle a x
      step := ?_
      anchors_opposite := ?_ }
  · intro x
    have hx :
        (f * Equiv.swap a b).SameCycle x
          ((f * Equiv.swap a b) x) :=
      ⟨1, by simp⟩
    constructor
    · exact fun h => h.trans hx
    · exact fun h => h.trans hx.symm
  · exact
      iff_of_true Equiv.Perm.SameCycle.rfl
        (Submission.ContourSplit.not_sameCycle_mul_swap_left_right
          f hab habOrder)

/-- If a two-valued geometric side label is unchanged on the cycles created
by cutting one permutation orbit, and the two cut anchors have opposite
labels, then equality of side labels is exactly equality of split cycles.

This is the orientation-free interface between the later local geometry and
the forest-contour calculation. -/
lemma sameCycle_mul_swap_iff_side_iff
    (f : Equiv.Perm α) {a b x y : α}
    (hab : f.SameCycle a b)
    (hax : f.SameCycle a x) (hay : f.SameCycle a y)
    (side : α → Prop)
    (hconstant :
      ∀ {u v}, (f * Equiv.swap a b).SameCycle u v →
        (side u ↔ side v))
    (hopposite : side a ↔ ¬side b) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ((f * Equiv.swap a b).SameCycle x y ↔
        (side x ↔ side y)) := by
  intro habOrder
  classical
  letI : LinearOrder α :=
    Submission.ForestContour.orbitLinearOrder f
  constructor
  · exact hconstant
  · intro hside
    by_cases hxInside : a < x ∧ x ≤ b
    · by_cases hyInside : a < y ∧ y ≤ b
      · exact
          Submission.ContourSplit.sameCycle_mul_swap_of_same_interval_status
            f hab hax hay habOrder
            (iff_of_true hxInside hyInside)
      · have hbx :
            (f * Equiv.swap a b).SameCycle b x :=
          (Submission.ContourSplit.sameCycle_mul_swap_right_iff_Ioc
            f hab hax habOrder).2 hxInside
        have hay' :
            (f * Equiv.swap a b).SameCycle a y :=
          (Submission.ContourSplit.sameCycle_mul_swap_left_iff_not_Ioc
            f hab hay habOrder).2 hyInside
        have habSide : side a ↔ side b :=
          (hconstant hay').trans
            (hside.symm.trans (hconstant hbx).symm)
        tauto
    · by_cases hyInside : a < y ∧ y ≤ b
      · have hax' :
            (f * Equiv.swap a b).SameCycle a x :=
          (Submission.ContourSplit.sameCycle_mul_swap_left_iff_not_Ioc
            f hab hax habOrder).2 hxInside
        have hby :
            (f * Equiv.swap a b).SameCycle b y :=
          (Submission.ContourSplit.sameCycle_mul_swap_right_iff_Ioc
            f hab hay habOrder).2 hyInside
        have habSide : side a ↔ side b :=
          (hconstant hax').trans
            (hside.trans (hconstant hby).symm)
        tauto
      · exact
          Submission.ContourSplit.sameCycle_mul_swap_of_same_interval_status
            f hab hax hay habOrder
            (iff_of_false hxInside hyInside)

/-- A transported cut-side label identifies the two split cycles exactly,
provided `x` and `y` lie in the original orbit being cut. -/
lemma CutSideLabel.sameCycle_iff_side_iff
    {f : Equiv.Perm α} {a b x y : α}
    (L : CutSideLabel f a b)
    (hab : f.SameCycle a b)
    (hax : f.SameCycle a x) (hay : f.SameCycle a y) :
    letI : LinearOrder α :=
      Submission.ForestContour.orbitLinearOrder f
    a < b →
      ((f * Equiv.swap a b).SameCycle x y ↔
        (L.side x ↔ L.side y)) := by
  exact
    sameCycle_mul_swap_iff_side_iff
      f hab hax hay L.side L.side_iff_of_sameCycle
        L.anchors_opposite

end

end Submission.BoundarySide
