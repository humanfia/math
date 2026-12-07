import Submission.Obl.Piccirillo__leeTripleRetainedSaddles.TripleFaces

namespace Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank Submission.Lib.RibbonPresentation
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section

theorem row_cases (b : Front) (j : Crossing b.diagram) :
    j = b.pos 0 ∨ j = b.pos 1 ∨ j = b.pos 2 ∨ ∃ i, j = exteriorRow b (some i) := by
  by_cases h₀ : j.val = 0
  · exact Or.inl (Fin.ext h₀)
  by_cases h₁ : j.val = 1
  · exact Or.inr (Or.inl (Fin.ext h₁))
  by_cases h₂ : j.val = 2
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h₂)))
  have hj := j.isLt
  change j.val < (_ :: _ :: _ :: b.exterior).length at hj
  simp only [List.length_cons] at hj
  refine Or.inr (Or.inr (Or.inr ⟨⟨j.val-3, by omega⟩, Fin.ext ?_⟩))
  change j.val = j.val-3+3
  omega

private theorem exterior_cut (b : Front) {j : Crossing b.diagram} (hj : j.val = 0 ∨ 3 ≤ j.val) :
    ∃ k, j = exteriorRow b k := by
  rcases row_cases b j with rfl | rfl | rfl | ⟨k,rfl⟩
  · exact ⟨none, rfl⟩
  · exact False.elim (by change 1 = 0 ∨ 3 ≤ 1 at hj; omega)
  · exact False.elim (by change 2 = 0 ∨ 3 ≤ 2 at hj; omega)
  · exact ⟨some k,rfl⟩

private theorem exterior_bits {b : Front} {a z : Enhancement b.diagram} (h : exteriorData b a = exteriorData b z)
    (k : Fin b.exterior.length) : a.1 (exteriorRow b (some k)) = z.1 (exteriorRow b (some k)) :=
  congrFun (congrArg Prod.fst h) k

theorem exterior_labels {b : Front} {a z : Enhancement b.diagram} (h : exteriorData b a = exteriorData b z)
    (k : Option (Fin b.exterior.length)) (i : Fin b.strands) :
    a.2 (circleOf _ (exteriorRow b k, i)) = z.2 (circleOf _ (exteriorRow b k, i)) :=
  congrFun (congrArg Prod.snd h) (k,i)

theorem sameExterior_iff (b : Front) (a z : Enhancement b.diagram) :
    b.sameExterior a z ↔ exteriorData b a = exteriorData b z := by
  constructor
  · intro h
    refine Prod.ext (funext fun j => h.1 _ (by change 3 ≤ j.val + 3; omega)) (funext fun p => ?_)
    obtain ⟨k,i⟩ := p
    apply h.2
    cases k with
    | none => exact Or.inl rfl
    | some k => exact Or.inr (by change 3 ≤ k.val+3; omega)
  · intro h
    constructor
    · intro j hj
      rcases row_cases b j with rfl | rfl | rfl | ⟨i,rfl⟩
      · exact False.elim (by change 3 ≤ 0 at hj; omega)
      · exact False.elim (by change 3 ≤ 1 at hj; omega)
      · exact False.elim (by change 3 ≤ 2 at hj; omega)
      · exact exterior_bits h i
    · intro ⟨j,i⟩ hj
      obtain ⟨k,rfl⟩ := exterior_cut b hj
      exact exterior_labels h k i

theorem resolution_ext {b : Front} {a z : Enhancement b.diagram}
    (hb : b.bits a = b.bits z) (he : exteriorData b a = exteriorData b z) : a.1 = z.1 := by
  funext j
  rcases row_cases b j with rfl | rfl | rfl | ⟨k,rfl⟩
  · exact congrArg Prod.fst hb
  · exact congrArg (fun v => v.2.1) hb
  · exact congrArg (fun v => v.2.2) hb
  · exact exterior_bits he k

/-- When at most one front crossing is horizontal, all circles have a label
visible at the cut or outside the three-letter block. -/
def SingletonBits (x : Bool × Bool × Bool) : Prop :=
  (x.1 = false ∧ x.2.1 = false) ∨ (x.1 = false ∧ x.2.2 = false) ∨
    (x.2.1 = false ∧ x.2.2 = false)

theorem next₀ (b : Front) : nextRow b.diagram (b.pos 0) = b.pos 1 := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by simp [Front.pos, Front.diagram])

theorem next₁ (b : Front) : nextRow b.diagram (b.pos 1) = b.pos 2 := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by simp [Front.pos, Front.diagram])

theorem next₂ (b : Front) : ∃ k, nextRow b.diagram (b.pos 2) = exteriorRow b k := by
  apply exterior_cut
  change 3 % b.diagram.word.length = 0 ∨ 3 ≤ 3 % b.diagram.word.length
  by_cases he : b.exterior.length = 0
  · simp [Front.diagram, he]
  · exact Or.inr (le_of_eq (Nat.mod_eq_of_lt (by simp [Front.diagram]; omega)).symm)

theorem vertical_circle {b : Front} {s : Resolution b.diagram} {r : Fin 3}
    (hr : s (b.pos r) = false) (i : Fin b.strands) :
    circleOf s (b.pos r,i) = circleOf s (nextRow b.diagram (b.pos r),i) :=
  Quot.sound ⟨b.pos r, Or.inl ⟨rfl,rfl,rfl,Or.inl (hr.trans (vertical_bit b r).symm)⟩⟩

private theorem singleton_circle (b : Front) (a : Enhancement b.diagram) (h : SingletonBits (b.bits a))
    (j : Crossing b.diagram) (i : Fin b.strands) :
    ∃ k, circleOf a.1 (j,i) = circleOf a.1 (exteriorRow b k,i) := by
  obtain ⟨last, hlast⟩ := next₂ b
  have h₀ (ha : a.1 (b.pos 0) = false) : circleOf a.1 (b.pos 1,i) = circleOf a.1 (exteriorRow b none,i) := by
    rw [← next₀ b]
    exact (vertical_circle ha i).symm
  have h₁ (ha : a.1 (b.pos 1) = false) : circleOf a.1 (b.pos 1,i) = circleOf a.1 (b.pos 2,i) := by
    rw [← next₁ b]
    exact vertical_circle ha i
  have h₂ (ha : a.1 (b.pos 2) = false) : circleOf a.1 (b.pos 2,i) = circleOf a.1 (exteriorRow b last,i) := by
    rw [← hlast]
    exact vertical_circle ha i
  rcases row_cases b j with rfl | rfl | rfl | ⟨k,rfl⟩
  · exact ⟨none,rfl⟩
  · rcases h with h | h | h
    · exact ⟨none,h₀ h.1⟩
    · exact ⟨none,h₀ h.1⟩
    · exact ⟨last,(h₁ h.1).trans (h₂ h.2)⟩
  · rcases h with h | h | h
    · exact ⟨none,(h₁ h.2).symm.trans (h₀ h.1)⟩
    · exact ⟨last,h₂ h.2⟩
    · exact ⟨last,h₂ h.2⟩
  · exact ⟨some k,rfl⟩

theorem singleton_ext {b : Front} {a z : Enhancement b.diagram}
    (hb : b.bits a = b.bits z) (hs : SingletonBits (b.bits a))
    (he : exteriorData b a = exteriorData b z) : a = z := by
  obtain ⟨s,x⟩ := a
  obtain ⟨t,y⟩ := z
  have hr := resolution_ext hb he
  change s = t at hr
  subst t
  congr 1
  funext c
  induction c using Quot.ind with
  | _ p =>
    obtain ⟨k,hk⟩ := singleton_circle b ⟨s,x⟩ hs p.1 p.2
    change x (circleOf s (p.1,p.2)) = y (circleOf s (p.1,p.2))
    rw [hk]
    exact exterior_labels he k p.2

end
end Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple
