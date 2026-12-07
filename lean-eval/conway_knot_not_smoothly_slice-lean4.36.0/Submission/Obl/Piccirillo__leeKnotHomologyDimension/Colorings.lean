import Submission.Obl.Piccirillo__leeKnotHomologyDimension.StrandTransport

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles

variable {b : KnotBraid}

/-- Read a circle coloring on the nodes of the diagram. -/
def color (a : Enhancement b) (p : Node b) := a.2 (circleOf a.1 p)

theorem enhancement_ext {a z : Enhancement b} (hs : a.1 = z.1) (hc : color a = color z) :
    a = z := by
  obtain ⟨s, a⟩ := a
  obtain ⟨t, z⟩ := z
  cases hs
  congr 1
  funext c
  induction c using Quot.ind with
  | _ p => exact congrFun hc p

def oriented (b : KnotBraid) (j : Crossing b) := decide (b.word[j] < 0)

/-- The two diagonal corners represent all the incident colors at either smoothing.
Their equality makes both choices of smoothing compatible with the node coloring. -/
def FreeAt (f : Node b → Bool) (j : Crossing b) : Prop :=
  f (j, leftStrand j) = f (nextCrossing j, rightStrand j)

def Isolated (a : Enhancement b) : Prop := ∀ j, ¬FreeAt (color a) j

theorem color_vertical (a : Enhancement b) (j : Crossing b) (k : Fin b.strands)
    (h : a.1 j = oriented b j ∨ ¬ atCrossing j k) :
    color a (j, k) = color a (nextCrossing j, k) :=
  congrArg a.2 (Quot.sound ⟨j, Or.inl ⟨rfl, rfl, rfl, h⟩⟩)

theorem color_horizontal (a : Enhancement b) (j : Crossing b) (h : a.1 j ≠ oriented b j)
    {k : Crossing b} (hk : k = j ∨ k = nextCrossing j) :
    color a (k, leftStrand j) = color a (k, rightStrand j) :=
  congrArg a.2 (Quot.sound ⟨j, Or.inr ⟨h, leftStrand_succ j, rfl,
    hk.elim (fun he => Or.inl ⟨he, he⟩) (fun he => Or.inr ⟨congrArg Fin.val he, congrArg Fin.val he⟩)⟩⟩)

theorem free_of_edge {a z : Enhancement b} {j : Crossing b} (he : cubeEdge j a.1 z.1)
    (hc : color a = color z) : FreeAt (color a) j := by
  have hne : a.1 j ≠ z.1 j := by simp only [he.1, he.2.1]; decide
  unfold FreeAt
  by_cases ha : a.1 j = oriented b j
  · have hz : z.1 j ≠ oriented b j := fun h => hne (ha.trans h.symm)
    rw [color_vertical a j _ (Or.inl ha), hc]
    exact color_horizontal z j hz (Or.inr rfl)
  · by_cases hz : z.1 j = oriented b j
    · rw [color_horizontal a j ha (Or.inl rfl), hc]
      exact color_vertical z j _ (Or.inl hz)
    · exact (hne (by cases h : oriented b j <;> simp [h] at ha hz <;> simp [ha, hz])).elim

private def oddStrand (i : Fin b.strands) : Bool := decide (i.val % 2 = 1)

private theorem oddStrand_ne (j : Crossing b) :
    oddStrand (leftStrand j) ≠ oddStrand (rightStrand j) := by
  have h : (leftStrand j).val + 1 = (rightStrand j).val := leftStrand_succ j
  simp only [oddStrand, ne_eq, decide_eq_decide]
  omega

private theorem xor_eq_of_ne {x y p q : Bool} (h : x ≠ y) (k : p ≠ q) :
    (x ^^ p) = (y ^^ q) := by
  cases x <;> cases y <;> cases p <;> cases q <;> simp_all

/-- Changing the color on alternate columns turns an isolated coloring into
a labeling transported along the strands of the unresolved braid. -/
theorem isolated_colors {a : Enhancement b} (h : Isolated a) :
    ∃ c : Bool, ∀ p : Node b, color a p = (c ^^ oddStrand p.2) := by
  let f (p : Node b) := color a p ^^ oddStrand p.2
  have hf (j : Crossing b) (i : Fin b.strands) :
      f (j, i) = f (nextCrossing j, Equiv.swap (leftStrand j) (rightStrand j) i) := by
    have hdiag := h j
    change color a (j, leftStrand j) ≠ color a (nextCrossing j, rightStrand j) at hdiag
    by_cases hl : i = leftStrand j
    · subst i
      rw [Equiv.swap_apply_left]
      exact xor_eq_of_ne hdiag (oddStrand_ne j)
    by_cases hr : i = rightStrand j
    · subst i
      rw [Equiv.swap_apply_right]
      apply xor_eq_of_ne _ (oddStrand_ne j).symm
      by_cases hv : a.1 j = oriented b j
      · rw [color_vertical a j (rightStrand j) (Or.inl hv), ← color_vertical a j (leftStrand j) (Or.inl hv)]
        exact hdiag.symm
      · rw [← color_horizontal a j hv (Or.inl rfl), color_horizontal a j hv (Or.inr rfl)]
        exact hdiag
    · rw [Equiv.swap_apply_of_ne_of_ne hl hr]
      have hh : ¬atCrossing j i := fun ha => ((atCrossing_iff j i).mp ha).elim hl hr
      exact congrArg (· ^^ oddStrand i) (color_vertical a j i (Or.inr hh))
  refine ⟨f (firstLevel b, firstStrand b), fun p => ?_⟩
  rw [← constant_of_transport f hf p]
  simp [f]

private theorem isolated_oriented {a : Enhancement b} (h : Isolated a) :
    a.1 = oriented b := by
  obtain ⟨c, hc⟩ := isolated_colors h
  funext j
  by_contra hv
  have he := color_horizontal a j hv (Or.inl rfl)
  rw [hc, hc] at he
  exact oddStrand_ne j (by simpa using he)

/-- The checkerboard coloring of the oriented smoothing with initial color c. -/
def canonical (b : KnotBraid) (c : Bool) : Enhancement b :=
  ⟨oriented b, Quot.lift (fun p : Node b => c ^^ oddStrand p.2) (by
    rintro p q ⟨j, hj⟩
    rcases hj with ⟨_, _, he, _⟩ | ⟨hn, _⟩
    · rw [he]
    · exact (hn rfl).elim)⟩

theorem isolated_canonical (b : KnotBraid) (c : Bool) : Isolated (canonical b c) := by
  intro j
  change (c ^^ oddStrand (leftStrand j)) ≠ (c ^^ oddStrand (rightStrand j))
  simpa using oddStrand_ne j

theorem degree_canonical (b : KnotBraid) (c : Bool) : homDegree (canonical b c) = 0 := by
  have hn := List.countP_ofFn (fun i : Crossing b => b.word[i.val]) (fun g => decide (g < 0))
  rw [List.ofFn_getElem] at hn
  change (ones (oriented b) : ℤ) - _ = 0
  rw [sub_eq_zero, Nat.cast_inj, hn]
  classical
  simp [ones, oriented, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_isolated (b : KnotBraid) :
    Nat.card {a : Basis b 0 // Isolated a.val} = 2 := by
  let e : Bool ≃ {a : Basis b 0 // Isolated a.val} := {
    toFun := fun c => ⟨⟨canonical b c, degree_canonical b c⟩, isolated_canonical b c⟩
    invFun := fun a => color a.val.val (firstLevel b, firstStrand b)
    left_inv := fun c => by change (c ^^ decide (0 % 2 = 1)) = c; simp
    right_inv := by
      rintro ⟨⟨a, ha⟩, hi⟩
      apply Subtype.ext
      apply Subtype.ext
      apply enhancement_ext (isolated_oriented hi).symm
      obtain ⟨c, hc⟩ := isolated_colors hi
      funext p
      change (color a (firstLevel b, firstStrand b) ^^ oddStrand p.2) = color a p
      rw [hc, hc p]
      change ((c ^^ decide (0 % 2 = 1)) ^^ _) = _
      simp }
  exact (Nat.card_congr e.symm).trans (by simp)

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
