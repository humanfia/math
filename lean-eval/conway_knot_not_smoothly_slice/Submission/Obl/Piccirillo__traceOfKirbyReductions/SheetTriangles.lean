import Submission.Obl.Piccirillo__traceOfKirbyReductions.ArcTriangle
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.FaceCuts

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyPants
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
  (floorMap toPlane pants_triangle_induction)

noncomputable section

private abbrev chord (f : R3 → R3) (x y : R3) := f '' side x y

private theorem chord_symm (f : R3 → R3) (x y : R3) : chord f x y = chord f y x :=
  congrArg (f '' ·) (segment_symm ℝ x y)

private def Sweep (f : R3 → R3) (x y z : R3) : Prop :=
  ∀ Q : Set R3, IsClosed Q → (∀ p ∈ disk x y z, f p ∈ Q → p = x ∨ p = y) →
    ArcExchanges Q (chord f x y) (chord f x z ∪ chord f z y)

private theorem Sweep.rev {f x y z} (h : Sweep f x y z) : Sweep f y x z := by
  intro Q cl clear
  have m := h Q cl fun p hp hq => (clear p (disk_swap x y z ▸ hp) hq).symm
  simpa only [chord_symm f y x,chord_symm f y z,chord_symm f z x,union_comm (chord f z y)] using m

private theorem affine_exchange {f : R3 → R3} {a b c : R3} (ind : Independent a b c)
    (inj : InjOn f (disk a b c)) (A : R3 →ᵃ[ℝ] R3) (af : EqOn f A (disk a b c)) : Sweep f a b c := by
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have eqseg {x y} (hx : x ∈ disk a b c) (hy : y ∈ disk a b c) : chord f x y = side (f x) (f y) := by
    rw [chord,image_congr (af.mono ((convex_convexHull ..).segment_subset hx hy)),
      side,image_segment,af hx,af hy]
  have inh {x y z} (hx : x ∈ disk a b c) (hy : y ∈ disk a b c) (hz : z ∈ disk a b c)
      (L : R3 →ᵃ[ℝ] ℝ) (h₁ : L x = 0) (h₂ : L y = 0) (h₃ : L z = 1) :
      ¬ Wbtw ℝ (f x) (f z) (f y) := by
    intro between
    have mem : f z ∈ side (f x) (f y) := between.mem_segment
    rw [← eqseg hx hy] at mem
    obtain ⟨p,hp,eq⟩ := mem
    have e := inj ((convex_convexHull ..).segment_subset hx hy hp) hz eq
    subst p
    have bad := mem_image_of_mem L hp
    simp [side,image_segment,h₁,h₂,h₃] at bad
  have ij : Independent (f a) (f b) (f c) := by
    rcases independent_or_collinear (ind.ne.imp (inj ha hb)) (c := f c) with h | h
    · exact h
    obtain ⟨L,la,lb,lc⟩ := ind 0 1 0
    obtain ⟨M,ma,mb,mc⟩ := ind 0 0 1
    obtain ⟨N,na,nb,nc⟩ := ind 1 0 0
    exact False.elim (h.wbtw_or_wbtw_or_wbtw.elim (inh ha hc hb L la lc lb) (fun e =>
      e.elim (inh hb ha hc M mb ma mc) (inh hc hb ha N nc nb na)))
  have hull : f '' disk a b c = disk (f a) (f b) (f c) := by
    rw [image_congr af]; simp [disk,A.image_convexHull,af ha,af hb,af hc]
  intro Q cl free
  rw [eqseg ha hb,eqseg ha hc,eqseg hc hb]
  apply arc_triangle _ _ _ ij Q cl
  rintro x ⟨xq,xd⟩
  rw [← hull] at xd
  obtain ⟨p,hp,rfl⟩ := xd
  exact (free p hp xq).imp (congrArg f) (congrArg f)

private def SweepAll (f : R3 → R3) (V : Set R3) : Prop :=
  ∀ a b c, ({a,b,c} : Set R3) = V → Independent a b c → Sweep f a b c

/-- Glue the two sides of a cut. Framing the first exchange with the unused
edge and then contracting the shared edge handles both possible positions of
the subdivided side on the boundary path. -/
private theorem join_sweeps {f : R3 → R3} {a b c p : R3} (ind : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (inj : InjOn f (disk a b c)) (ct : ContinuousOn f (disk a b c))
    (l : SweepAll f {a,p,c}) (r : SweepAll f {p,b,c}) : Sweep f a b c ∧ Sweep f a c b := by
  let D := disk a b c
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  have hp' := openSegment_subset_segment ℝ a b hp
  have pp := (disk_sides a b c).1 hp'
  have dl := disk_le (convex_convexHull ..) ha pp hc
  have dr := disk_le (convex_convexHull ..) pp hb hc
  have il := ind.split_left hp
  have ir := (ind.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
  obtain ⟨L,la,lb,lp,lc,neg,pos⟩ := ind.split_separator hp
  have closed {x y} (hx : x ∈ D) (hy : y ∈ D) : IsClosed (chord f x y) := by
    have comp : IsCompact (side x y) := by rw [side,segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
    exact (comp.image_of_continuousOn (ct.mono ((convex_convexHull ..).segment_subset hx hy))).isClosed
  have member {x y z} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (mem : f x ∈ chord f y z) :
      x ∈ side y z := by
    obtain ⟨w,hw,eq⟩ := mem
    rwa [inj ((convex_convexHull ..).segment_subset hy hz hw) hx eq] at hw
  have split : chord f a b = chord f a p ∪ chord f p b := by
    rw [← image_union,split_side hp']
  have acb : disk a c b = D := by simp only [D,disk,pair_comm c b]
  have cab : disk c b p = disk p b c := by
    apply congrArg (convexHull ℝ); ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have apc : disk a c p = disk a p c := by simp only [disk,pair_comm c p]
  have pcb : disk p c b = disk p b c := by simp only [disk,pair_comm c b]
  have o1 : ({c,b,p} : Set R3) = {p,b,c} := by ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have o2 : ({a,c,p} : Set R3) = {a,p,c} := by rw [pair_comm c p]
  have o3 : ({p,c,b} : Set R3) = {p,b,c} := by rw [pair_comm c b]
  constructor
  · intro Q cq free
    have first := l a p c rfl il (Q ∪ chord f p b) (cq.union (closed pp hb)) (by
      intro x hx hq
      rcases hq with h | h
      · rcases free x (dl hx) h with eq | rfl
        · exact Or.inl eq
        · exact (lb.not_ge (neg _ hx)).elim
      · exact Or.inr (endpoint_of_nonpos lp lb (member (dl hx) pp hb h) (neg _ hx)))
    have last := r c b p o1 ir.rotate.swap (Q ∪ chord f a c) (cq.union (closed ha hc)) (by
      rw [cab]
      intro x hx hq
      rcases hq with h | h
      · rcases free x (dr hx) h with rfl | eq
        · exact (la.not_ge (pos _ hx)).elim
        · exact Or.inr eq
      · exact Or.inl (endpoint_of_nonneg lc la (by simpa only [side,segment_symm ℝ c a] using member (dr hx) ha hc h) (pos _ hx)))
    rw [split]
    apply first.frame.trans
    convert last.symm.frame using 1 <;> ext <;> simp only [mem_union] <;> tauto
  · intro Q cq free
    rw [acb] at free
    have first := l a c p o2 il.rotate.rotate.swap Q cq (by
      rw [apc]; exact fun x hx => free x (dl hx))
    have second := r p c b o3 ir.rotate.rotate.swap (Q ∪ chord f a p) (cq.union (closed ha pp)) (by
      rw [pcb]
      intro x hx hq
      rcases hq with h | h
      · rcases free x (dr hx) h with rfl | e
        · exact (la.not_ge (pos _ hx)).elim
        · exact Or.inr e
      · exact Or.inl (endpoint_of_nonneg lp la (by simpa only [side,segment_symm ℝ p a] using member (dr hx) ha pp h) (pos _ hx)))
    rw [split]
    apply first.trans
    convert second.frame using 1 <;> ext <;> simp only [mem_union] <;> tauto

theorem sheet_triangle_exchanges {D X Y Z : Set R3} (E : EmbeddedPants D X Y Z)
    {a b c : R3} (sub : disk a b c ⊆ floorMap '' realPants) (ind : Independent a b c) :
    Sweep (E.f ∘ toPlane) a b c := by
  let f := E.f ∘ toPlane
  let U := floorMap '' realPants
  have inj : InjOn f U := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ eq
    exact congrArg floorMap ((injOn_iff_injective.mpr E.embedding.injective) hp hq eq)
  have ctf : ContinuousOn f U := (continuousOn_iff_continuous_domRestrict.mpr E.embedding.continuous).comp
    toPlane.continuous_of_finiteDimensional.continuousOn (by rintro _ ⟨p,hp,rfl⟩; exact hp)
  let P (V : Set R3) := convexHull ℝ V ⊆ U → SweepAll f V
  suffices h : P {a,b,c} from h sub _ _ _ rfl ind
  apply pants_triangle_induction E P _ _ sub
  · intro x y z A eq incl a b c e hi
    have de : disk a b c = disk x y z := congrArg (convexHull ℝ) e
    exact affine_exchange hi (inj.mono (de ▸ incl)) A (de ▸ eq)
  · intro a b c p hp hl hr incl
    obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
    have pm := (disk_sides a b c).1 (openSegment_subset_segment ℝ _ _ hp)
    have L := hl ((disk_le (convex_convexHull ..) ha pm hc).trans incl)
    have R := hr ((disk_le (convex_convexHull ..) pm hb hc).trans incl)
    have three (i : Independent a b c) : Sweep f a b c ∧ Sweep f a c b ∧ Sweep f b c a := by
      have two := join_sweeps i hp (inj.mono incl) (ctf.mono incl) L R
      have ib : disk b a c ⊆ U := disk_swap a b c ▸ incl
      have swapped := join_sweeps i.swap (openSegment_symm ℝ a b ▸ hp) (inj.mono ib) (ctf.mono ib)
        (show SweepAll f {b,p,c} by simpa only [insert_comm b p] using R)
        (show SweepAll f {p,a,c} by simpa only [insert_comm p a] using L)
      exact ⟨two.1,two.2,swapped.2⟩
    intro x y z eq hi
    have inV (w) (hw : w ∈ ({x,y,z} : Set R3)) : w=a ∨ w=b ∨ w=c := by
      change w ∈ ({a,b,c} : Set R3); rwa [← eq]
    have mx := inV x (by simp)
    have my := inV y (by simp)
    have mz := inV z (by simp)
    have xy := hi.ne
    have yz := hi.rotate.ne
    have zx := hi.rotate.rotate.ne
    rcases mx with rfl|rfl|rfl <;> rcases my with rfl|rfl|rfl <;> rcases mz with rfl|rfl|rfl
    all_goals first
      | contradiction
      | (have res := three (by first | exact hi | exact hi.rotate | exact hi.rotate.rotate | exact hi.swap
                                     | exact hi.rotate.swap | exact hi.rotate.rotate.swap)
         first | exact res.1 | exact res.2.1 | exact res.2.2
               | exact res.1.rev | exact res.2.1.rev | exact res.2.2.rev)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
