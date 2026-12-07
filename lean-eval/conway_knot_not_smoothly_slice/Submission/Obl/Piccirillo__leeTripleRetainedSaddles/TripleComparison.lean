import Submission.Obl.Piccirillo__leeTripleRetainedSaddles.TripleFold

namespace Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank
open scoped Classical

noncomputable section

private def rotateBits (first : Bool) (x : Bits) : Bits :=
  if first then (x.2.1,x.2.2,false) else (false,x.1,x.2.1)

private def faceEquiv (b : Front) (first : Bool) :
    ZeroFace b (faceIndex first) ≃ ZeroFace b.swap (faceIndex (!first)) := by
  cases first
  · exact slide b
  · exact unslide b

private theorem equiv_bits (b : Front) (first : Bool) (a : ZeroFace b (faceIndex first)) :
    b.swap.bits (faceEquiv b first a).val = rotateBits first (b.bits a.val) := by
  cases first
  · exact slide_bits b a
  · exact unslide_bits b a

private theorem equiv_exterior (b : Front) (first : Bool) (a : ZeroFace b (faceIndex first)) :
    exteriorData b.swap (faceEquiv b first a).val = exteriorData b a.val := by
  cases first
  · exact slide_exterior b a
  · exact unslide_data b a

private theorem equiv_coeff (b : Front) (first : Bool) (a z : ZeroFace b (faceIndex first)) :
    coefficient (faceEquiv b first a).val (faceEquiv b first z).val = coefficient a.val z.val := by
  cases first
  · exact slide_coeff b a z
  · exact unslide_coeff b a z

private theorem identify {b : Front} (h : b.Valid) (first : Bool) (a : ZeroFace b (faceIndex first))
    (z : Enhancement b.swap.diagram) (hb : b.swap.bits z = rotateBits first (b.bits a.val))
    (he : exteriorData b.swap z = exteriorData b a.val) : z = (faceEquiv b first a).val := by
  symm
  apply outer_face_ext (swap_valid h) _ ((equiv_bits b first a).trans hb.symm)
    ((equiv_exterior b first a).trans he.symm)
  cases first
  · exact Or.inl (faceEquiv b false a).property
  · exact Or.inr (faceEquiv b true a).property

private theorem rep_move_info (first : Bool) (x : Bits) (hx : KeepBits x) :
    faceBit first (repBits first x) = faceBit (!first) (repBits (!first) (movedBits x)) ∧
    (faceBit first (repBits first x) = false →
      repBits (!first) (movedBits x) = rotateBits first (repBits first x)) := by
  obtain ⟨x,y,z⟩ := x
  cases first <;> cases x <;> cases y <;> cases z <;>
    simp_all [faceBit, repBits, movedBits, rotateBits, KeepBits, outerFirst, outerLast]

/-- For a fixed zero face, either the two selected source columns correspond
under its equivalence or both are outside the face and make zero contribution. -/
private theorem compare_source {b : Front} (h : b.Valid) (first : Bool) (a : b.Kept)
    (z : ZeroFace b (faceIndex first)) :
    coefficient (faceRep (!first) (matched h a)) (faceEquiv b first z).val = coefficient (faceRep first a) z.val := by
  let u := faceRep first a
  let v := faceRep (!first) (matched h a)
  have info := rep_move_info first (b.bits a.val) ((kept_iff ..).mp a.property)
  have hb : b.bits u = repBits first (b.bits a.val) := faceRep_bits first a
  have hc : b.swap.bits v = repBits (!first) (movedBits (b.bits a.val)) :=
    (faceRep_bits (!first) (matched h a)).trans (congrArg (repBits (!first)) (matched_bits h a))
  have bit_u : u.1 (b.pos (faceIndex first)) = faceBit first (repBits first (b.bits a.val)) :=
    (bit_at b u first).trans (congrArg (faceBit first) hb)
  have bit_v : v.1 (b.swap.pos (faceIndex (!first))) = u.1 (b.pos (faceIndex first)) :=
    (bit_at b.swap v (!first)).trans ((congrArg (faceBit (!first)) hc).trans (info.1.symm.trans bit_u.symm))
  change coefficient v (faceEquiv b first z).val = coefficient u z.val
  cases hbit : u.1 (b.pos (faceIndex first)) with
  | false =>
    let uf : ZeroFace b (faceIndex first) := ⟨u,hbit⟩
    have hbits := hc.trans ((info.2 (bit_u.symm.trans hbit)).trans (congrArg (rotateBits first) hb.symm))
    have hdata := (faceRep_data (!first) (matched h a)).trans ((matched_data h a).trans (faceRep_data first a).symm)
    have he := identify h first uf v hbits hdata
    rw [he]
    exact equiv_coeff b first uf z
  | true =>
    rw [decreasing_zero _ (bit_v.trans hbit) (faceEquiv b first z).property,
      decreasing_zero _ hbit z.property]

private theorem row_choice (x : Bits) (h : KeepBits x) :
    faceBit (!x.1) x = false ∧ movedBits x = rotateBits (!x.1) x := by
  obtain ⟨x,y,z⟩ := x
  cases x <;> cases y <;> cases z <;> simp_all [KeepBits,faceBit,movedBits,rotateBits]

theorem matched_folded {b : Front} (h : b.Valid) (z a : b.Kept) :
    b.swap.folded (matched h z) (matched h a) = b.folded z a := by
  let first := !(b.bits z.val).1
  have pick := row_choice _ ((kept_iff ..).mp z.property)
  have hz : z.val.1 (b.pos (faceIndex first)) = false := (bit_at b z.val first).trans pick.1
  let zf : ZeroFace b (faceIndex first) := ⟨z.val,hz⟩
  have ht := identify h first zf (matched h z).val ((matched_bits h z).trans pick.2) (matched_data h z)
  have hm : (matched h z).val.1 (b.swap.pos (faceIndex (!first))) = false := ht ▸ (faceEquiv b first zf).property
  rw [folded_on_face _ _ _ hm, folded_on_face _ _ _ hz, ht]
  exact compare_source h first a zf

/-- The five retained resolutions on the two sides of the positive braid relation
have the same signed reduced differential and orientation evaluations. -/
def retainedEquiv (b : Front) (h : b.Valid) : b.RetainedEquiv where
  enh := matchedEquiv h
  hom := matched_hom h
  quantum := matched_quantum h
  coeff := matched_folded h
  oriented_iff := matched_oriented h
  cut := fun a _ k => matched_cut h a k

end
end Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple
