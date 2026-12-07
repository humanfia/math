import Submission.Obl.Piccirillo__leeKnotHomologyDimension.Colorings

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles

noncomputable section

variable {b : KnotBraid}

/-- Choose the same distinguished free crossing throughout each nontrivial
component of the colored cube. -/
def pivot (f : Node b → Bool) : Crossing b := by
  classical
  exact if h : ∃ j, FreeAt f j then h.choose else firstLevel b

theorem free_pivot {a : Enhancement b} (h : ¬ Isolated a) : FreeAt (color a) (pivot (color a)) := by
  classical
  have he : ∃ j, FreeAt (color a) j := by simpa [Isolated] using h
  simpa [pivot, he] using he.choose_spec

def bit (a : Enhancement b) := a.1 (pivot (color a))

theorem color_eq_of_incident {a : Enhancement b} {j : Crossing b} (hf : FreeAt (color a) j)
    {p q : Node b} (hp : incident j p) (hq : incident j q) : color a p = color a q := by
  have localColor (x : Node b) (hx : incident j x) : color a x = color a (j, leftStrand j) := by
    have hm : Meets j a.1 (circleOf a.1 x) := ⟨x, hx, rfl⟩
    rcases (meets_iff_corner j a.1 _).mp hm with hc | hc
    · exact congrArg a.2 hc
    · exact (congrArg a.2 hc).trans hf.symm
  exact (localColor p hp).trans (localColor q hq).symm

/-- Toggle the distinguished bit and descend the same node labeling to circles
of the new resolution. -/
def partner (a : Enhancement b) (h : ¬ Isolated a) : Enhancement b := by
  let j := pivot (color a)
  let t := Function.update a.1 j (! a.1 j)
  refine ⟨t, Quot.lift (color a) ?_⟩
  intro p q hpq
  have hOff : AgreeOff j t a.1 := fun k hk => Function.update_of_ne hk _ _
  rcases joined_or_incident hOff hpq with he | ⟨hp, hq⟩
  · exact congrArg a.2 (Quot.sound he)
  · exact color_eq_of_incident (free_pivot h) hp hq

theorem color_partner {a : Enhancement b} (h : ¬ Isolated a) : color (partner a h) = color a := rfl

theorem not_isolated_partner {a : Enhancement b} (h : ¬ Isolated a) :
    ¬ Isolated (partner a h) := h

theorem bit_partner {a : Enhancement b} (h : ¬ Isolated a) : bit (partner a h) = !bit a := by
  change Function.update a.1 (pivot (color a)) _ (pivot (color a)) = _
  rw [Function.update_self]
  rfl

theorem partner_partner {a : Enhancement b} (h : ¬ Isolated a) :
    partner (partner a h) (not_isolated_partner h) = a := by
  refine enhancement_ext ?_ (color_partner _ |>.trans (color_partner h))
  funext k
  by_cases hk : k = pivot (color a)
  · subst k
    change bit (partner (partner a h) _) = bit a
    simp [bit_partner]
  · change Function.update (Function.update a.1 _ _) (pivot (color a)) _ k = _
    rw [Function.update_of_ne hk, Function.update_of_ne hk]

def ColoredEdge (a z : Enhancement b) : Prop :=
  color a = color z ∧ ∃ j, cubeEdge j a.1 z.1

theorem edge_to_partner {a : Enhancement b} (h : ¬ Isolated a) (hb : bit a = false) :
    ColoredEdge a (partner a h) := by
  refine ⟨rfl, pivot (color a), hb, ?_, fun k hk => (Function.update_of_ne hk _ _).symm⟩
  change bit (partner a h) = true
  rw [bit_partner, hb]; rfl

theorem edge_from_partner {a : Enhancement b} (h : ¬ Isolated a) (hb : bit a = true) :
    ColoredEdge (partner a h) a := by
  have he := edge_to_partner (not_isolated_partner h) (by simp [bit_partner, hb])
  rwa [partner_partner] at he

theorem degree_of_edge {a z : Enhancement b} (he : ColoredEdge a z) :
    homDegree z = homDegree a + 1 := by
  obtain ⟨_, j, hj⟩ := he
  simp only [homDegree, ones_edge hj, Nat.cast_add, Nat.cast_one]
  omega

/-- Between the lower and upper parts of a fiber, the distinguished edge is
the only possible edge. This gives a diagonal minor in the differential. -/
theorem unique_partner {a z : Enhancement b} (he : ColoredEdge a z)
    (h : ¬ Isolated a) (hl : bit a = false) (hu : bit z = true) :
    z = partner a h := by
  obtain ⟨hc, j, hj⟩ := he
  have hjp : pivot (color a) = j := by
    by_contra hn
    have hh := hj.2.2 _ hn
    change a.1 (pivot (color a)) = false at hl
    change z.1 (pivot (color z)) = true at hu
    rw [← hc] at hu
    simp [hl, hu] at hh
  refine enhancement_ext ?_ (hc.symm.trans (color_partner h).symm)
  funext k
  change z.1 k = Function.update a.1 (pivot (color a)) _ k
  rw [hjp]
  by_cases hk : k = j
  · subst k
    rw [Function.update_self, ← hjp, show a.1 (pivot (color a)) = false from hl, hjp, hj.2.1]
    rfl
  · rw [Function.update_of_ne hk]
    exact (hj.2.2 k hk).symm

abbrev Lower (b : KnotBraid) (i : ℤ) :=
  {a : Basis b i // ¬ Isolated a.val ∧ bit a.val = false}

abbrev Upper (b : KnotBraid) (i : ℤ) :=
  {a : Basis b i // ¬ Isolated a.val ∧ bit a.val = true}

def matching (i k : ℤ) (hk : k = i+1) : Lower b i ≃ Upper b k where
  toFun a := by
    let h := a.property.1
    have hd := degree_of_edge (edge_to_partner h a.property.2)
    exact ⟨⟨partner a.val.val h, hd.trans (by rw [a.val.property, hk])⟩,
      not_isolated_partner h, by rw [bit_partner, a.property.2]; rfl⟩
  invFun z := by
    let h := z.property.1
    have hd := degree_of_edge (edge_from_partner h z.property.2)
    rw [z.val.property] at hd
    exact ⟨⟨partner z.val.val h, by omega⟩, not_isolated_partner h,
      by rw [bit_partner, z.property.2]; rfl⟩
  left_inv a := Subtype.ext (Subtype.ext (partner_partner a.property.1))
  right_inv z := Subtype.ext (Subtype.ext (partner_partner z.property.1))

theorem card_partition (b : KnotBraid) :
    Nat.card (Lower b 0) + Nat.card (Upper b 0) + 2 = Nat.card (Basis b 0) := by
  classical
  let e : (Lower b 0 ⊕ Upper b 0) ⊕ {a : Basis b 0 // Isolated a.val} ≃ Basis b 0 := {
    toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
    invFun := fun a => if h : Isolated a.val then .inr ⟨a, h⟩
      else if hl : bit a.val = false then .inl (.inl ⟨a, h, hl⟩)
      else .inl (.inr ⟨a, h, by simpa using hl⟩)
    left_inv := by
      rintro ((⟨a, h, hl⟩ | ⟨a, h, hu⟩) | ⟨a, h⟩) <;> simp [*]
    right_inv := by intro a; dsimp only; split_ifs <;> rfl }
  simpa only [Nat.card_sum, card_isolated] using Nat.card_congr e

end

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
