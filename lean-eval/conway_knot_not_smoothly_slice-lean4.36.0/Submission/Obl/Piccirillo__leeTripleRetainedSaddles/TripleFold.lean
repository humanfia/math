import Submission.Obl.Piccirillo__leeTripleRetainedSaddles.TripleStates
import Submission.Obl.Piccirillo__leeRankCancelFront.LinkComplex

namespace Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank Submission.Lib.RibbonPresentation
open scoped Classical

noncomputable section

attribute [local instance] Front.sourceFintype

abbrev outerFirst : Bits := (true,false,false)
abbrev outerLast : Bits := (false,false,true)

private theorem copy_exists {b : Front} (a : b.Kept) (hf : b.bits a.val = outerFirst) :
    ∃ u : b.Source, b.bits u.val = outerLast ∧ exteriorData b u.val = exteriorData b a.val := by
  let x : ZeroFace b 2 := ⟨a.val,congrArg (fun w : Bits => w.2.2) hf⟩
  let y := slide b x
  let v : ZeroFace b.swap 2 := ⟨y.val,(congrArg (fun w : Bits => w.2.2) (slide_bits b x)).trans
    (congrArg (fun w : Bits => w.2.1) hf)⟩
  let z := slide b.swap v
  have hb : b.bits z.val = outerLast := (slide_bits b.swap v).trans
    (Prod.ext rfl (Prod.ext y.property ((congrArg (fun w : Bits => w.2.1) (slide_bits b x)).trans
      (congrArg Prod.fst hf))))
  exact ⟨⟨z.val, by simp [Front.part, hb, outerLast]⟩, hb, (slide_exterior b.swap v).trans (slide_exterior b x)⟩

private def copyState {b : Front} (a : b.Kept) (h : b.bits a.val = outerFirst) : b.Source := (copy_exists a h).choose

private theorem copy_bits {b : Front} (a : b.Kept) (h : b.bits a.val = outerFirst) :
    b.bits (copyState a h).val = outerLast := (copy_exists a h).choose_spec.1

private theorem copy_data {b : Front} (a : b.Kept) (h : b.bits a.val = outerFirst) :
    exteriorData b (copyState a h).val = exteriorData b a.val := (copy_exists a h).choose_spec.2

private theorem duplicate_iff {b : Front} (a : b.Kept) (u : b.Source) (h : b.bits a.val = outerFirst) :
    b.bits u.val = outerLast ∧ b.bits a.val = outerFirst ∧ b.sameExterior a.val u.val ↔ u = copyState a h := by
  rw [sameExterior_iff]
  constructor
  · rintro ⟨hu,_,he⟩
    apply Subtype.ext
    apply singleton_ext (hu.trans (copy_bits a h).symm) (hu ▸ (Or.inl ⟨rfl,rfl⟩ : SingletonBits outerLast))
    exact he.symm.trans (copy_data a h).symm
  · rintro rfl
    exact ⟨copy_bits a h, h, (copy_data a h).symm⟩

private theorem folded_copy {b : Front} (a z : b.Kept) (h : b.bits a.val = outerFirst) :
    b.folded z a = coefficient a.val z.val + coefficient (copyState a h).val z.val := by
  unfold Front.folded Front.duplicate
  change _ + (∑ u : b.Source, _ * (if b.bits u.val = outerLast ∧ b.bits a.val = outerFirst ∧
    b.sameExterior a.val u.val then 1 else 0)) = _
  simp only [duplicate_iff a _ h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem folded_no_copy {b : Front} (a z : b.Kept) (h : b.bits a.val ≠ outerFirst) :
    b.folded z a = coefficient a.val z.val := by
  simp [Front.folded, Front.duplicate, outerFirst] at h ⊢
  simp [h]

theorem decreasing_zero {d : Diagram} (j : Crossing d) {a z : Enhancement d} (ha : a.1 j = true)
    (hz : z.1 j = false) : coefficient a z = 0 := by
  by_contra hn
  obtain ⟨k,he,_⟩ := Submission.Obl.Piccirillo__leeRankCancelFront.edge_of_ne hn
  by_cases h : j = k
  · subst k
    have := he.1
    simp [ha] at this
  · have := he.2.2 j h
    simp [ha,hz] at this

/-- First or last crossing selected as the zero face. -/
def faceIndex (first : Bool) : Fin 3 := if first then 0 else 2

def faceBit (first : Bool) (x : Bits) : Bool := if first then x.1 else x.2.2

theorem bit_at (b : Front) (a : Enhancement b.diagram) (first : Bool) :
    a.1 (b.pos (faceIndex first)) = faceBit first (b.bits a) := by cases first <;> rfl

def repBits (first : Bool) (x : Bits) : Bits := if first = true ∧ x = outerFirst then outerLast else x

/-- Pick the occurrence of a retained column that contributes to the given face.
The outer singleton occurs twice in the folded differential. -/
def faceRep {b : Front} (first : Bool) (a : b.Kept) : Enhancement b.diagram :=
  if h : first = true ∧ b.bits a.val = outerFirst then (copyState a h.2).val else a.val

theorem faceRep_bits {b : Front} (first : Bool) (a : b.Kept) :
    b.bits (faceRep first a) = repBits first (b.bits a.val) := by
  by_cases h : first = true ∧ b.bits a.val = outerFirst <;> simp [faceRep, repBits, h, copy_bits]

theorem faceRep_data {b : Front} (first : Bool) (a : b.Kept) :
    exteriorData b (faceRep first a) = exteriorData b a.val := by
  unfold faceRep
  split
  · exact copy_data a _
  · rfl

theorem folded_on_face {b : Front} (first : Bool) (z a : b.Kept)
    (hz : z.val.1 (b.pos (faceIndex first)) = false) :
    b.folded z a = coefficient (faceRep first a) z.val := by
  by_cases ha : b.bits a.val = outerFirst
  · rw [folded_copy a z ha]
    cases first with
    | false =>
      have hn := decreasing_zero (b.pos 2) (congrArg (fun x : Bits => x.2.2) (copy_bits a ha)) hz
      simp [faceRep, hn]
    | true =>
      have hn := decreasing_zero (b.pos 0) (congrArg Prod.fst ha) hz
      simp [faceRep, ha, hn]
  · rw [folded_no_copy a z ha]
    simp [faceRep, ha]

end
end Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple
