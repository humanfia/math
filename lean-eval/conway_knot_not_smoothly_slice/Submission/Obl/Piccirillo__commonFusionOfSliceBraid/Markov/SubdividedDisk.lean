import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.DiskSweep

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.PolyhedralRegions
open Piccirillo__mapTriangleMoveThroughFinitePL

private abbrev DiskSweeps (f : R3 → R3) (V : Set R3) :=
  ∀ {a b c : R3}, {a,b,c} = V → Independent a b c → SweepsMarkedDisk f a b c

private theorem halves_inside {a b c p : R3} (hp : p ∈ openSegment ℝ a b) :
    disk a p c ⊆ disk a b c ∧ disk p b c ⊆ disk a b c := by
  obtain ⟨av,bv,cv⟩ := disk_vertices a b c
  have pv := (disk_sides a b c).1 (openSegment_subset_segment ℝ _ _ hp)
  exact ⟨disk_le (convex_convexHull ..) av pv cv,disk_le (convex_convexHull ..) pv bv cv⟩

/-- Sweep the two halves of a triangle, keeping the other arc of the
intermediate boundary fixed. This works with either a subdivided source
edge or a subdivided destination edge. -/
private theorem join_disk_halves {f : R3 → R3} {a b c p : R3} (ind : Independent a b c)
    (hp : p ∈ openSegment ℝ a b) (inj : InjOn f (disk a b c)) (disp : ScaledDisplacementOn f (disk a b c))
    (left : DiskSweeps f {a,p,c}) (right : DiskSweeps f {p,b,c}) :
    SweepsMarkedDisk f a b c ∧ SweepsMarkedDisk f a c b := by
  obtain ⟨ld,rd⟩ := halves_inside (c := c) hp
  obtain ⟨L,la,lb,lp,lc,lneg,rpos⟩ := ind.split_separator hp
  have il := ind.split_left hp
  have ir := (ind.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
  have ap := (disk_sides a p c).1.trans ld
  have ac := (disk_sides a p c).2.1.trans ld
  have pb := (disk_sides p b c).1.trans rd
  have sab : f '' side a p ∪ f '' side p b = f '' side a b := by
    rw [←image_union,split_side (openSegment_subset_segment ℝ _ _ hp)]
  have recover {E : Set R3} (sub : E ⊆ disk a b c) {x : R3} (hx : x ∈ disk a b c)
      (mem : f x ∈ f '' E) : x ∈ E := by
    obtain ⟨y,hy,eq⟩ := mem
    exact inj (sub hy) hx eq ▸ hy
  obtain ⟨cap,pap⟩ := disp.segment_image_cuts a p ap
  obtain ⟨cac,pac⟩ := disp.segment_image_cuts a c ac
  obtain ⟨cpb,ppb⟩ := disp.segment_image_cuts p b pb
  have sideRight : disk c b p = disk p b c := by simp only [disk,insert_comm,pair_comm]
  constructor
  · intro C comp poly avoid
    have ml := left rfl il (C ∪ f '' side p b) (comp.union cpb) (poly.union ppb) (by
      rintro x hx (hC|hs)
      · rcases avoid x (ld hx) hC with rfl | rfl
        · exact Or.inl rfl
        · exact (lb.not_ge (lneg _ hx)).elim
      · exact Or.inr (endpoint_of_nonpos lp lb (recover pb (ld hx) hs) (lneg _ hx)))
    have mr := right (a := c) (b := b) (c := p) (by simp only [pair_comm,insert_comm]) ir.rotate.swap
      (C ∪ f '' side a c) (comp.union cac) (poly.union pac) (by
        rintro x hx (hC|hs) <;> rw [sideRight] at hx
        · rcases avoid x (rd hx) hC with rfl | rfl
          · exact (la.not_ge (rpos _ hx)).elim
          · exact Or.inr rfl
        · have hseg := recover ac (rd hx) hs
          exact Or.inl (endpoint_of_nonneg lc la (by simpa only [side,segment_symm ℝ a c] using hseg) (rpos _ hx)))
    have first := ml.adjoin
    rw [sab] at first
    have last := mr.adjoin.symm
    apply first.trans
    simpa only [union_assoc,union_comm,union_left_comm] using last
  · intro C comp poly avoid
    have avoid' {x : R3} (hx : x ∈ disk a b c) (hC : f x ∈ C) : x = a ∨ x = c :=
      avoid x (by simpa only [disk,pair_comm c b] using hx) hC
    have ml := left (a := a) (b := c) (c := p) (by rw [pair_comm c p]) il.rotate.rotate.swap
      C comp poly (fun x hx hC => avoid' (ld (by simpa only [disk,pair_comm p c] using hx)) hC)
    have mr := right (a := p) (b := c) (c := b) (by rw [pair_comm c b]) ir.rotate.rotate.swap
      (C ∪ f '' side a p) (comp.union cap) (poly.union pap) (by
        rintro x hx (hC|hs) <;> rw [show disk p c b = disk p b c by simp [disk,pair_comm]] at hx
        · rcases avoid' (rd hx) hC with rfl|rfl
          · exact (la.not_ge (rpos _ hx)).elim
          · exact Or.inr rfl
        · exact Or.inl (endpoint_of_nonneg lp la (by simpa only [side,segment_symm ℝ a p] using recover ap (rd hx) hs) (rpos _ hx)))
    have last := mr.adjoin
    rw [←sab]
    apply ml.trans
    simpa only [union_assoc,union_comm,union_left_comm] using last

private theorem all_disk_orders {f : R3 → R3} {a b c : R3}
    (ab : Independent a b c → SweepsMarkedDisk f a b c)
    (ac : Independent a c b → SweepsMarkedDisk f a c b)
    (bc : Independent b c a → SweepsMarkedDisk f b c a) : DiskSweeps f {a,b,c} := by
  intro x y z eq hi
  have hx : x ∈ ({a,b,c} : Set R3) := eq.le (mem_insert ..)
  have hy : y ∈ ({a,b,c} : Set R3) := eq.le (by simp)
  have hz : z ∈ ({a,b,c} : Set R3) := eq.le (by simp)
  have xy := hi.ne
  have yz := hi.rotate.ne
  have zx := hi.rotate.rotate.ne
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  all_goals first | contradiction | exact ab hi | exact ac hi | exact bc hi | exact (ab hi.swap).swap | exact (ac hi.swap).swap | exact (bc hi.swap).swap

/-- An arbitrary embedded triangulated parametrized disk admits a finite PL
ambient slide of one boundary arc across the other, fixing any compact
polyhedral obstacle meeting the disk only at the marked ends. -/
theorem sweep_embedded_disk {f : R3 → R3} {a b c : R3} (ind : Independent a b c)
    (inj : InjOn f (disk a b c)) (disp : ScaledDisplacementOn f (disk a b c)) : SweepsMarkedDisk f a b c := by
  let D := disk a b c
  let R (V : Set R3) := convexHull ℝ V ⊆ D → DiskSweeps f V
  have all := disp.triangle_induction R (by
    intro u v w _ A aff sub x y z eq hi
    have inc : disk x y z ⊆ D := by simpa only [disk,eq] using sub
    exact sweep_affine_disk hi (inj.mono inc) (by simpa only [disk,eq] using aff)) (by
    intro u v w p hp left right sub
    obtain ⟨ld,rd⟩ := halves_inside (c := w) hp
    have l : DiskSweeps f {u,p,w} := left (ld.trans sub)
    have r : DiskSweeps f {p,v,w} := right (rd.trans sub)
    have iv : InjOn f (disk u v w) := inj.mono sub
    have dp : ScaledDisplacementOn f (disk u v w) := disp.mono sub
    apply all_disk_orders
    · intro hi
      exact (join_disk_halves hi hp iv dp l r).1
    · intro hi
      exact (join_disk_halves hi.rotate.rotate.swap hp iv dp l r).2
    · intro hi
      have sw := disk_swap u v w
      apply (join_disk_halves (f := f) hi.rotate.rotate.swap (openSegment_symm ℝ u v ▸ hp)
        (sw ▸ iv) (sw ▸ dp) ?_ ?_).2
      · rw [insert_comm v p]; exact r
      · rw [insert_comm p u]; exact l) a b c Subset.rfl
  exact all Subset.rfl rfl ind

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
