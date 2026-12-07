import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Patches

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.PolygonSubdivision Submission.Lib.PolygonalMoves

noncomputable section

variable {S : Set PLKnot} {a b c d p : R3} {l : List R3}

private theorem Patch.restrict (h : Patch S a b c l) (hd : disk a b d ⊆ disk a b c) :
    Patch S a b d l :=
  ⟨h.nonempty,h.link,h.embedded,fun x hx hmem => h.attached x hx (hd hmem),
    h.diskClear.subset hd,h.arcClear⟩

/-- Add the segment from the cut point to the old endpoint to the beginning
of the complementary arc. The separating plane meets that segment only at
the cut point on the new disk's side. -/
private theorem Patch.prepend (h : Patch S a b c l) (hd : disk a p d ⊆ disk a b c)
    (hs : side p b ⊆ disk a b c) (hap : a ≠ p)
    {L : R3 →ᵃ[ℝ] ℝ} (hLp : L p = 0) (hLb : 0 < L b)
    (hL : ∀ x ∈ disk a p d, L x ≤ 0) : Patch S a p d (b::l) := by
  have hit {x : R3} (hx : x ∈ side p b) (hx' : x ∈ disk a p d) : x = p :=
    endpoint_of_nonpos hLp hLb hx (hL _ hx')
  have ha : a ∉ side p b := fun hx => hap (hit hx (disk_vertices ..).1)
  have hb : b ∉ disk a p d := fun hx => hLb.not_ge (hL _ hx)
  have hpb : p ≠ b := by rintro rfl; linarith
  have et : trace (p::b::l) a = side p b ∪ trace (b::l) a :=
    (trace_append [p] (b::l) a).trans (by rw [List.headD_cons,trace_single])
  refine ⟨by simp,h.link,?_,?_,h.diskClear.subset hd,et ▸ (h.diskClear.subset hs).union h.arcClear⟩
  · apply (embedded_append [p] (b::l) a).2
    refine ⟨embedded_single hpb,h.embedded,?_⟩
    rw [List.headD_cons,trace_single]
    exact fun x hx hr => (h.attached x hr (hs hx)).resolve_left (fun e => ha (e ▸ hx))
  · rw [et]
    rintro x (hx|hx) hx'
    · exact Or.inr (hit hx hx')
    · exact Or.inl ((h.attached x hx (hd hx')).resolve_right (fun e => hb (e ▸ hx')))

private theorem Patch.snoc (h : Patch S a b c l) (hd : disk p b d ⊆ disk a b c)
    (hs : side a p ⊆ disk a b c) (hbp : b ≠ p)
    {L : R3 →ᵃ[ℝ] ℝ} (hLp : L p = 0) (hLa : 0 < L a)
    (hL : ∀ x ∈ disk p b d, L x ≤ 0) : Patch S p b d (l++[a]) := by
  have hit {x : R3} (hx : x ∈ side a p) (hx' : x ∈ disk p b d) : x = p :=
    endpoint_of_nonpos hLp hLa (by simpa only [side,segment_symm ℝ a p] using hx) (hL _ hx')
  have hb : b ∉ side a p := fun hx => hbp (hit hx (disk_vertices ..).2.1)
  have ha : a ∉ disk p b d := fun hx => hLa.not_ge (hL _ hx)
  have hap : a ≠ p := by rintro rfl; linarith
  have et : trace (b::(l++[a])) p = trace (b::l) a ∪ side a p :=
    (trace_append (b::l) [a] p).trans (by rw [List.headD_cons,trace_single])
  refine ⟨by simp,h.link,?_,?_,h.diskClear.subset hd,et ▸ h.arcClear.union (h.diskClear.subset hs)⟩
  · apply (embedded_append (b::l) [a] p).2
    refine ⟨h.embedded,embedded_single hap,?_⟩
    rw [List.headD_cons,trace_single]
    exact fun x hr hx => (h.attached x hr (hs hx)).resolve_right (fun e => hb (e ▸ hx))
  · rw [et]
    rintro x (hx|hx) hx'
    · exact Or.inr ((h.attached x hx (hd hx')).resolve_left (fun e => ha (e ▸ hx')))
    · exact Or.inl (hit hx hx')

variable {f : R3 ≃ₜ R3} {F : Realization f}

private theorem cycle_head (S : Set PLKnot) (v : List R3) (a : R3) :
    F.classes S (a::v) = F.classes S (v++[a]) := F.classes_cycle S [a] v

private def AllOrders (F : Realization f) (V : Set R3) : Prop :=
  ∀ {a b c : R3}, {a,b,c} = V → Independent a b c → SweepsTriangle F a b c

private theorem ordered_halves (hi : Independent a b c) (hp : p ∈ openSegment ℝ a b)
    (hl : AllOrders F {a,p,c}) (hr : AllOrders F {p,b,c}) :
    SweepsTriangle F a b c ∧ SweepsTriangle F a c b ∧ SweepsTriangle F c b a := by
  obtain ⟨L,La,Lb,Lp,Lc,LL,LR⟩ := hi.split_separator hp
  have hv := disk_vertices a b c
  have hvp := (disk_sides a b c).1 (openSegment_subset_segment ℝ a b hp)
  have DL := disk_le (convex_convexHull ..) hv.1 hvp hv.2.2
  have DR := disk_le (convex_convexHull ..) hvp hv.2.1 hv.2.2
  have IL := hi.split_left hp
  have IR := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
  have NLp : (-L) p = 0 := by change -L p = 0; simp [Lp]
  have NLc : (-L) c = 0 := by change -L c = 0; simp [Lc]
  have NLa : 0 < (-L) a := neg_pos.mpr La
  have NR (x : R3) (hx : x ∈ disk p b c) : (-L) x ≤ 0 := neg_nonpos.mpr (LR x hx)
  have ap := ((disk_sides a p c).1).trans DL
  have pb := ((disk_sides p b c).1).trans DR
  have ac := (disk_sides a b c).2.1
  have LD {x y z : R3} (e : ({x,y,z}:Set R3) = {a,p,c}) (i : Independent x y z) := hl e i
  have RD {x y z : R3} (e : ({x,y,z}:Set R3) = {p,b,c}) (i : Independent x y z) := hr e i
  have flip (u v w : R3) : ({w,v,u}:Set R3) = {u,v,w} := by
    ext x
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  have df (u v w : R3) : disk w v u = disk u v w := congrArg (convexHull ℝ) (flip u v w)
  constructor
  · intro S l h
    have left := LD rfl IL S (b::l) (h.prepend DL pb IL.ne Lp Lb LL)
    have rc : Patch S c b p (l++[a]) := by
      refine h.snoc (L := -L) ?_ ac hi.rotate.ne NLc NLa ?_
      · simpa only [disk,insert_comm,pair_comm] using DR
      · simpa only [disk,insert_comm,pair_comm] using NR
    have right := RD (by simp only [insert_comm,pair_comm]) IR.rotate.swap S (l++[a]) rc
    calc
      _ = F.classes S (a::p::b::l) := F.classes_split S l h.nonempty hp
      _ = F.classes S (a::c::p::b::l) := left
      _ = F.classes S (a::c::b::l) := by
        rw [cycle_head S (c::p::b::l) a,cycle_head S (c::b::l) a]
        exact right.symm
  constructor
  · intro S l h
    have hleft : Patch S a c p l := h.restrict (by simpa only [disk,pair_comm,insert_comm] using DL)
    have left := LD (by simp only [pair_comm]) IL.rotate.rotate.swap S l hleft
    have rc : Patch S p c b (l++[a]) := by
      refine h.snoc (L := -L) ?_ ?_ IL.rotate.ne.symm NLp NLa ?_
      · simpa only [disk,insert_comm,pair_comm] using DR
      · simpa only [disk,insert_comm,pair_comm] using ap
      · simpa only [disk,insert_comm,pair_comm] using NR
    have right := RD (by simp only [insert_comm,pair_comm]) IR.rotate.rotate.swap S (l++[a]) rc
    calc
      _ = F.classes S (a::p::c::l) := left
      _ = F.classes S (a::p::b::c::l) := by
        rw [cycle_head S (p::c::l) a,cycle_head S (p::b::c::l) a]
        exact right
      _ = _ := (F.classes_split S (c::l) (by simp) hp).symm
  · intro S l h
    have hright : Patch S c b p l := h.restrict (by rwa [df p b c,df a b c])
    have right := RD (by simp only [insert_comm,pair_comm]) IR.rotate.swap S l hright
    have lc : Patch S c p a (b::l) := by
      refine h.prepend (L := L) ?_ ?_ IL.rotate.ne.symm Lp Lb ?_
      · rwa [df a p c,df a b c]
      · rwa [df a b c]
      · rwa [df a p c]
    have left := LD (flip a p c) IL.rotate.swap S (b::l) lc
    calc
      _ = F.classes S (c::p::b::l) := right
      _ = F.classes S (c::a::p::b::l) := left
      _ = _ := by
        rw [cycle_head S (a::p::b::l) c,cycle_head S (a::b::l) c]
        exact (F.classes_split S (l++[c]) (by simp) hp).symm

private theorem allOrders_split {a b c p : R3} (hp : p ∈ openSegment ℝ a b)
    (hl : AllOrders F {a,p,c}) (hr : AllOrders F {p,b,c}) : AllOrders F {a,b,c} := by
  have dirs (hi : Independent a b c) := ordered_halves hi hp hl hr
  have rev (hi : Independent b a c) := ordered_halves hi (openSegment_symm ℝ a b ▸ hp)
    (show AllOrders F {b,p,c} by rw [insert_comm b p]; exact hr)
    (show AllOrders F {p,a,c} by rw [insert_comm p a]; exact hl)
  intro x y z he hi
  have hx : x ∈ ({a,b,c} : Set R3) := he ▸ mem_insert x _
  have hy : y ∈ ({a,b,c} : Set R3) := he ▸ (by simp : y ∈ ({x,y,z} : Set R3))
  have hz : z ∈ ({a,b,c} : Set R3) := he ▸ (by simp : z ∈ ({x,y,z} : Set R3))
  have hxy := hi.ne
  have hyz := hi.rotate.ne
  have hzx := hi.rotate.rotate.ne
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  all_goals first
    | contradiction
    | exact (dirs hi).1
    | exact (rev hi).1
    | exact (dirs hi.rotate.rotate.swap).2.1
    | exact (rev hi.rotate.rotate.swap).2.1
    | exact (dirs hi.swap.rotate.rotate).2.2
    | exact (rev hi.swap.rotate.rotate).2.2

/-- A finite PL homeomorphism transports an oriented triangle expansion
relative to an arbitrary disjoint family of polygonal components. -/
theorem sweep_triangle (F : Realization f) (hf : FinitePL f) (hi : Independent a b c) :
    SweepsTriangle F a b c := by
  have leaf (x y z : R3) (A : R3 →ᵃ[ℝ] R3) (ha : EqOn f A (convexHull ℝ {x,y,z})) :
      AllOrders F {x,y,z} := by
    intro u v w he hind
    apply affine_sweep F hf (A := A) _ hind
    rwa [disk,he]
  exact finitePL_triangle_induction f hf (AllOrders F) leaf
    (fun _ _ _ _ hp hl hr => allOrders_split hp hl hr) a b c rfl hi

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
