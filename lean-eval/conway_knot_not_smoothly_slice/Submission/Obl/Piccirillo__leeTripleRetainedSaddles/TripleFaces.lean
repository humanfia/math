import Submission.Lib.LeeTriple
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.EraseDifferential
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SmoothingRows

namespace Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank Submission.Lib.RibbonPresentation
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section

abbrev ZeroFace (b : Front) (j : Fin 3) := {a : Enhancement b.diagram // a.1 (b.pos j) = false}

theorem swap_swap (b : Front) : b.swap.swap = b := rfl

theorem vertical_bit (b : Front) (j : Fin 3) : oriented b.diagram (b.pos j) = false := by
  fin_cases j <;> simp [oriented, Front.diagram, Front.pos, decide_eq_false_iff_not] <;> exact decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))

private theorem front_length (b : Front) : 1 < b.diagram.word.length := by
  simp [Front.diagram]

private abbrev eraseAt (b : Front) (j : Fin 3) :
    ZeroFace b j ≃ Enhancement (eraseCrossing b.diagram (b.pos j)) :=
  (Equiv.subtypeEquivRight (fun a : Enhancement b.diagram => by rw [vertical_bit])).trans
    (eraseEnhancement (b.pos j) (front_length b))

private theorem eraseAt_fst (b : Front) (j : Fin 3) (a : ZeroFace b j)
    (k : Crossing (eraseCrossing b.diagram (b.pos j))) :
    (eraseAt b j a).1 k = a.val.1 (keepRow (b.pos j) k) := rfl

private theorem eraseAt_label (b : Front) (j : Fin 3) (a : ZeroFace b j) (p : Node b.diagram) :
    (eraseAt b j a).2 (circleOf _ (collapseNode (b.pos j) (front_length b) p)) = a.val.2 (circleOf _ p) :=
  eraseEnhancement_label (b.pos j) (front_length b) _ p

/-- Erase the last outer crossing in aba or the first outer crossing in bab.
Both vertical faces are literally the diagram ab followed by the exterior. -/
def slide (b : Front) : ZeroFace b 2 ≃ ZeroFace b.swap 0 :=
  (eraseAt b 2).trans (eraseAt b.swap 0).symm

private theorem erase_slide (b : Front) (a : ZeroFace b 2) :
    eraseAt b.swap 0 (slide b a) = eraseAt b 2 a := by
  exact (eraseAt b.swap 0).apply_symm_apply _

theorem slide_keep (b : Front) (a : ZeroFace b 2)
    (k : Crossing (eraseCrossing b.diagram (b.pos 2))) :
    (slide b a).val.1 (keepRow (b.swap.pos 0) k) = a.val.1 (keepRow (b.pos 2) k) :=
  congrFun (congrArg Sigma.fst (erase_slide b a)) k

theorem slide_bits (b : Front) (a : ZeroFace b 2) :
    b.swap.bits (slide b a).val = (false, a.val.1 (b.pos 0), a.val.1 (b.pos 1)) := by
  let k (j : Fin 2) : Crossing (eraseCrossing b.diagram (b.pos 2)) :=
    ⟨j.val, by have := j.isLt; change j.val < (_ :: _ :: b.exterior).length; simp; omega⟩
  exact Prod.ext (slide b a).property (Prod.ext (slide_keep b a (k 0)) (slide_keep b a (k 1)))

theorem dia_valid {b : Front} (h : b.Valid) : b.diagram.Valid := by
  refine ⟨h.1.1, ?_⟩
  intro g hg
  simp only [Front.diagram, List.mem_cons] at hg
  rcases hg with rfl | rfl | rfl | hg
  · exact ⟨h.2.1, b.outer.isLt⟩
  · exact ⟨h.2.2.1, b.inner.isLt⟩
  · exact ⟨h.2.1, b.outer.isLt⟩
  · exact h.1.2 _ hg

theorem swap_valid {b : Front} (h : b.Valid) : b.swap.Valid :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩

private theorem eraseAt_hom (b : Front) (j : Fin 3) (a : ZeroFace b j) :
    homDegree (eraseAt b j a) = homDegree a.val := erase_homDegree _ _ _

private theorem eraseAt_quantum {b : Front} (h : b.Valid) (j : Fin 3) (a : ZeroFace b j) :
    quantumDegree (eraseAt b j a) = quantumDegree a.val - 1 := by
  have he := erase_quantumDegree (dia_valid h) (b.pos j) (front_length b)
    (⟨a.val, a.property.trans (vertical_bit b j).symm⟩ : Face (b.pos j) _)
  change quantumDegree (eraseAt b j a) = quantumDegree a.val + (if oriented b.diagram (b.pos j) then 1 else -1) at he
  simpa only [vertical_bit, Bool.false_eq_true, ite_false, sub_eq_add_neg] using he

theorem slide_hom (b : Front) (a : ZeroFace b 2) : homDegree (slide b a).val = homDegree a.val := by
  exact (eraseAt_hom b.swap 0 (slide b a)).symm.trans ((congrArg (homDegree (d := eraseCrossing b.diagram (b.pos 2))) (erase_slide b a)).trans (eraseAt_hom b 2 a))

theorem slide_quantum {b : Front} (h : b.Valid) (a : ZeroFace b 2) :
    quantumDegree (slide b a).val = quantumDegree a.val := by
  have h₁ := eraseAt_quantum h 2 a
  have h₂ := eraseAt_quantum (swap_valid h) 0 (slide b a)
  have he := congrArg (quantumDegree (d := eraseCrossing b.diagram (b.pos 2))) (erase_slide b a)
  change quantumDegree (eraseAt b.swap 0 (slide b a)) = quantumDegree (eraseAt b 2 a) at he
  linarith

private theorem eraseAt_coeff (b : Front) (j : Fin 3) (a z : ZeroFace b j) :
    coefficient (eraseAt b j a) (eraseAt b j z) = coefficient a.val z.val := by
  have hf (y : ZeroFace b j) : eraseSign (b.pos j) y.val.1 = 1 := by simp [eraseSign, y.property]
  have he := erase_coefficient (b.pos j) (front_length b)
    (⟨a.val, a.property.trans (vertical_bit b j).symm⟩ : Face (b.pos j) _)
    (⟨z.val, z.property.trans (vertical_bit b j).symm⟩ : Face (b.pos j) _)
  change eraseSign (b.pos j) z.val.1 * coefficient a.val z.val = coefficient (eraseAt b j a) (eraseAt b j z) * eraseSign (b.pos j) a.val.1 at he
  simpa only [hf, mul_one, one_mul] using he.symm

theorem slide_coeff (b : Front) (a z : ZeroFace b 2) :
    coefficient (slide b a).val (slide b z).val = coefficient a.val z.val := by
  rw [← eraseAt_coeff b.swap 0 (slide b a) (slide b z)]
  change coefficient (d := eraseCrossing b.diagram (b.pos 2)) _ _ = _
  rw [erase_slide b a, erase_slide b z]
  exact eraseAt_coeff b 2 a z

/-- The exterior resolution and labels, including the cut even if the exterior is empty. -/
def exteriorRow (b : Front) : Option (Fin b.exterior.length) → Crossing b.diagram
  | none => b.pos 0
  | some j => ⟨j.val + 3, by simp [Front.diagram, Nat.add_assoc]⟩

def exteriorData (b : Front) (a : Enhancement b.diagram) :
    (Fin b.exterior.length → Bool) × ((Option (Fin b.exterior.length) × Fin b.strands) → Bool) :=
  (fun j => a.1 (exteriorRow b (some j)), fun p => a.2 (circleOf _ (exteriorRow b p.1, p.2)))

private def shortRow (b : Front) (j : Fin b.exterior.length) : Crossing (eraseCrossing b.diagram (b.pos 2)) :=
  ⟨j.val + 2, by change _ < (_ :: _ :: b.exterior).length; simp [Nat.add_assoc]⟩

private def shortOutside (b : Front) : Option (Fin b.exterior.length) → Crossing (eraseCrossing b.diagram (b.pos 2))
  | none => ⟨0, by change 0 < (_ :: _ :: b.exterior).length; simp⟩
  | some j => shortRow b j

private theorem keep_shortRow₂ (b : Front) (j : Fin b.exterior.length) :
    keepRow (b.pos 2) (shortRow b j) = exteriorRow b (some j) := by
  apply Fin.ext
  change (if j.val + 2 < 2 then j.val + 2 else j.val + 2 + 1) = j.val + 3
  simp

private theorem keep_shortRow₀ (b : Front) (j : Fin b.exterior.length) :
    keepRow (b.swap.pos 0) (shortRow b j) = exteriorRow b.swap (some j) := by
  apply Fin.ext
  change (if j.val + 2 < 0 then j.val + 2 else j.val + 2 + 1) = j.val + 3
  simp

private theorem collapse_outside₂ (b : Front) (j : Option (Fin b.exterior.length)) :
    collapseRow (b.pos 2) (front_length b) (exteriorRow b j) = shortOutside b j := by
  cases j with
  | none => rfl
  | some j => rw [← keep_shortRow₂, collapse_keep]; rfl

private theorem collapse_outside₀ (b : Front) (j : Option (Fin b.exterior.length)) :
    collapseRow (b.swap.pos 0) (front_length b.swap) (exteriorRow b.swap j) = shortOutside b j := by
  cases j with
  | none => rfl
  | some j => exact (congrArg (collapseRow (b.swap.pos 0) (front_length b.swap)) (keep_shortRow₀ b j).symm).trans (collapse_keep _ _ _)

theorem slide_exterior (b : Front) (a : ZeroFace b 2) :
    exteriorData b.swap (slide b a).val = exteriorData b a.val := by
  refine Prod.ext (funext fun j => ?_) (funext fun p => ?_)
  · change (slide b a).val.1 (exteriorRow b.swap (some j)) = a.val.1 (exteriorRow b (some j))
    exact (congrArg (slide b a).val.1 (keep_shortRow₀ b j)).symm.trans
      ((slide_keep b a _).trans (congrArg a.val.1 (keep_shortRow₂ b j)))
  · obtain ⟨j,k⟩ := p
    change (slide b a).val.2 (circleOf _ (exteriorRow b.swap j,k)) = a.val.2 (circleOf _ (exteriorRow b j,k))
    rw [← eraseAt_label b.swap 0, ← eraseAt_label b 2]
    have h₁ := collapse_outside₀ b j
    have h₂ := collapse_outside₂ b j
    simp only [collapseNode, h₁, h₂]
    exact congrArg (fun x : Enhancement (eraseCrossing b.diagram (b.pos 2)) => x.2 (circleOf _ (shortOutside b j,k))) (erase_slide b a)

end
end Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple
