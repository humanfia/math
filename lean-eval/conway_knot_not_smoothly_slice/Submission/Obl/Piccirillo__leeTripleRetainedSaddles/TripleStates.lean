import Submission.Obl.Piccirillo__leeTripleRetainedSaddles.TripleCircles

namespace Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple

open Submission.Lib.LeeTriple Submission.Lib.LeeMovieRank
open scoped Classical

noncomputable section

abbrev Bits := Bool × Bool × Bool

def KeepBits (x : Bits) : Prop := (x.1 = false ∨ x.2.2 = false) ∧ (x.2.2 = true → x.2.1 = true)

theorem kept_iff (b : Front) (a : Enhancement b.diagram) : b.part a = .keep ↔ KeepBits (b.bits a) := by
  unfold Front.part
  generalize b.bits a = bits
  obtain ⟨x,y,z⟩ := bits
  cases x <;> cases y <;> cases z <;> simp [KeepBits]
  split <;> decide

def movedBits (x : Bits) : Bits := if x.1 then (false,x.1,x.2.1) else (x.2.1,x.2.2,false)

private theorem keep_move {x : Bits} (h : KeepBits x) : KeepBits (movedBits x) := by
  obtain ⟨x,y,z⟩ := x
  cases x <;> cases y <;> cases z <;> simp_all [KeepBits,movedBits]

private theorem twice_move {x : Bits} (h : KeepBits x) : movedBits (movedBits x) = x := by
  obtain ⟨x,y,z⟩ := x
  cases x <;> cases y <;> cases z <;> simp_all [KeepBits,movedBits]

abbrev unslide (b : Front) : ZeroFace b 0 ≃ ZeroFace b.swap 2 := (slide b.swap).symm

private theorem slide_unslide (b : Front) (a : ZeroFace b 0) : slide b.swap (unslide b a) = a :=
  (slide b.swap).apply_symm_apply _

theorem unslide_bits (b : Front) (a : ZeroFace b 0) :
    b.swap.bits (unslide b a).val = (a.val.1 (b.pos 1), a.val.1 (b.pos 2),false) := by
  have h := (congrArg (fun t : ZeroFace b 0 => b.bits t.val) (slide_unslide b a)).symm.trans
    (slide_bits b.swap (unslide b a))
  exact Prod.ext (congrArg (fun w : Bits => w.2.1) h).symm
    (Prod.ext (congrArg (fun w : Bits => w.2.2) h).symm (unslide b a).property)

theorem unslide_data (b : Front) (a : ZeroFace b 0) :
    exteriorData b.swap (unslide b a).val = exteriorData b a.val :=
  (slide_exterior b.swap (unslide b a)).symm.trans
    (congrArg (fun t : ZeroFace b 0 => exteriorData b t.val) (slide_unslide b a))

theorem unslide_coeff (b : Front) (a z : ZeroFace b 0) :
    coefficient (unslide b a).val (unslide b z).val = coefficient a.val z.val := by
  have he := (slide_coeff b.swap (unslide b a) (unslide b z)).symm
  exact he.trans (congrArg₂ (fun x y : ZeroFace b 0 => coefficient x.val y.val)
    (slide_unslide b a) (slide_unslide b z))

private theorem unslide_hom (b : Front) (u : ZeroFace b 0) : homDegree (unslide b u).val = homDegree u.val := by
  obtain ⟨x,rfl⟩ := (slide b.swap).surjective u
  change homDegree ((slide b.swap).symm ((slide b.swap) x)).val = _
  rw [(slide b.swap).symm_apply_apply]
  exact (slide_hom b.swap x).symm

private theorem unslide_quantum {b : Front} (h : b.Valid) (u : ZeroFace b 0) :
    quantumDegree (unslide b u).val = quantumDegree u.val := by
  obtain ⟨x,rfl⟩ := (slide b.swap).surjective u
  change quantumDegree ((slide b.swap).symm ((slide b.swap) x)).val = _
  rw [(slide b.swap).symm_apply_apply]
  exact (slide_quantum (swap_valid h) x).symm

private theorem matched_exists {b : Front} (h : b.Valid) (a : b.Kept) :
    ∃ z : b.swap.Kept, b.swap.bits z.val = movedBits (b.bits a.val) ∧
      exteriorData b.swap z.val = exteriorData b a.val ∧ homDegree z.val = homDegree a.val ∧
      quantumDegree z.val = quantumDegree a.val := by
  have hk := (kept_iff b a.val).mp a.property
  by_cases h₀ : a.val.1 (b.pos 0) = true
  · have h₂ : a.val.1 (b.pos 2) = false := hk.1.resolve_left (by change a.val.1 (b.pos 0) ≠ false; simp [h₀])
    let u : ZeroFace b 2 := ⟨a.val,h₂⟩
    have hm : b.swap.bits (slide b u).val = movedBits (b.bits a.val) := by
      rw [slide_bits]
      simp [movedBits, Front.bits, u, h₀]
    refine ⟨⟨(slide b u).val, (kept_iff ..).mpr (hm ▸ keep_move hk)⟩, hm,
      slide_exterior b u, slide_hom b u, slide_quantum h u⟩
  · let u : ZeroFace b 0 := ⟨a.val,Bool.eq_false_iff.mpr h₀⟩
    have hm : b.swap.bits (unslide b u).val = movedBits (b.bits a.val) := by
      rw [unslide_bits]
      simp [movedBits, Front.bits, u, h₀]
    refine ⟨⟨(unslide b u).val, (kept_iff ..).mpr (hm ▸ keep_move hk)⟩, hm, unslide_data b u,
      unslide_hom b u, unslide_quantum h u⟩

def matched {b : Front} (h : b.Valid) (a : b.Kept) : b.swap.Kept := (matched_exists h a).choose

theorem matched_bits {b : Front} (h : b.Valid) (a : b.Kept) :
    b.swap.bits (matched h a).val = movedBits (b.bits a.val) := (matched_exists h a).choose_spec.1

theorem matched_data {b : Front} (h : b.Valid) (a : b.Kept) :
    exteriorData b.swap (matched h a).val = exteriorData b a.val := (matched_exists h a).choose_spec.2.1

theorem matched_hom {b : Front} (h : b.Valid) (a : b.Kept) : homDegree (matched h a).val = homDegree a.val :=
  (matched_exists h a).choose_spec.2.2.1

theorem matched_quantum {b : Front} (h : b.Valid) (a : b.Kept) : quantumDegree (matched h a).val = quantumDegree a.val :=
  (matched_exists h a).choose_spec.2.2.2

private theorem matched_twice {b : Front} (h : b.Valid) (a : b.Kept) :
    matched (swap_valid h) (matched h a) = a := by
  apply Subtype.ext
  have h₁ := matched_bits (swap_valid h) (matched h a)
  have h₂ := matched_data (swap_valid h) (matched h a)
  have hb := h₁.trans ((congrArg movedBits (matched_bits h a)).trans (twice_move ((kept_iff b a.val).mp a.property)))
  exact outer_face_ext h ((kept_iff b _).mp (matched (swap_valid h) (matched h a)).property).1 hb (h₂.trans (matched_data h a))

def matchedEquiv {b : Front} (h : b.Valid) : b.Kept ≃ b.swap.Kept where
  toFun := matched h
  invFun := matched (swap_valid h)
  left_inv := matched_twice h
  right_inv := matched_twice (swap_valid h)

private theorem oriented_exterior (b : Front) (i : Fin b.exterior.length) :
    oriented b.diagram (exteriorRow b (some i)) = decide (b.exterior[i] < 0) := by
  rfl

private theorem oriented_iff_data (b : Front) (a : Enhancement b.diagram) :
    a.1 = oriented b.diagram ↔ b.bits a = (false,false,false) ∧
      ∀ j, a.1 (exteriorRow b (some j)) = decide (b.exterior[j] < 0) := by
  constructor
  · intro hs
    exact ⟨Prod.ext ((congrFun hs _).trans (vertical_bit b 0))
      (Prod.ext ((congrFun hs _).trans (vertical_bit b 1)) ((congrFun hs _).trans (vertical_bit b 2))),
      fun j => (congrFun hs _).trans (oriented_exterior b j)⟩
  · rintro ⟨h, he⟩
    funext j
    rcases row_cases b j with rfl | rfl | rfl | ⟨k,rfl⟩
    · exact (congrArg Prod.fst h).trans (vertical_bit b 0).symm
    · exact (congrArg (fun v : Bits => v.2.1) h).trans (vertical_bit b 1).symm
    · exact (congrArg (fun v : Bits => v.2.2) h).trans (vertical_bit b 2).symm
    · exact (he k).trans (oriented_exterior b k).symm

theorem matched_oriented {b : Front} (h : b.Valid) (a : b.Kept) :
    (matched h a).val.1 = oriented b.swap.diagram ↔ a.val.1 = oriented b.diagram := by
  rw [oriented_iff_data, oriented_iff_data, matched_bits]
  refine and_congr ?_ ?_
  · have hk := (kept_iff ..).mp a.property
    generalize b.bits a.val = bits at hk ⊢
    obtain ⟨x,y,z⟩ := bits
    cases x <;> cases y <;> cases z <;> simp_all [movedBits,KeepBits]
  · have he := congrArg Prod.fst (matched_data h a)
    exact forall_congr' fun j => by
      change ((exteriorData b.swap (matched h a).val).1 j = _) ↔ ((exteriorData b a.val).1 j = _)
      rw [congrFun he j]
      rfl

theorem matched_cut {b : Front} (h : b.Valid) (a : b.Kept) (k : Fin b.strands) :
    (matched h a).val.2 (circleOf _ (b.swap.pos 0,k)) = a.val.2 (circleOf _ (b.pos 0,k)) :=
  congrFun (congrArg Prod.snd (matched_data h a)) (none,k)

end
end Submission.Obl.Piccirillo__leeTripleRetainedSaddles.Triple
