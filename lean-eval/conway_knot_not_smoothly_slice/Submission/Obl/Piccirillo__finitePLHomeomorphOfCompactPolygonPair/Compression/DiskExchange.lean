-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/DiskExchange.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SweptFaces

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Set
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

/-- Sweeping through a disk when the complementary arc lies in a prescribed
two-dimensional carrier. No value of the map outside that carrier is used. -/
def DiskExchange (f : R3 → R3) (K : Set R3) (a b c : R3) : Prop :=
  ∀ (C : Set R3), C ⊆ K → PolyArc b a C → Attached C a b c →
    Relation.EqvGen TriangleMove (f '' (side a b ∪ C)) (f '' ((side a c ∪ side c b) ∪ C))

private theorem side_comm (a b : R3) : side a b = side b a := segment_symm ..

private theorem DiskExchange.reverse {f K a b c} (h : DiskExchange f K a b c) :
    DiskExchange f K b a c := by
  intro C hCK hC hA
  rw [side_comm b a, side_comm b c, side_comm c a, union_comm (side c b)]
  exact h C hCK hC.symm hA.swap

/-- Sweep a disk with one edge subdivided at p. The two possible positions
of the original moving edge give the two conclusions. -/
private theorem exchange_halves {f : R3 → R3} {K : Set R3} {a b c p : R3}
    (hi : Independent a b c) (hp : p ∈ openSegment ℝ a b) (hK : disk a b c ⊆ K)
    (leftBase : DiskExchange f K a p c) (rightBase : DiskExchange f K c b p)
    (leftSide : DiskExchange f K a c p) (rightSide : DiskExchange f K p c b) :
    DiskExchange f K a b c ∧ DiskExchange f K a c b := by
  have hab := openSegment_subset_segment ℝ _ _ hp
  obtain ⟨ha,hb,hc⟩ := disk_vertices a b c
  obtain ⟨hAB,hAC,_⟩ := disk_sides a b c
  have hLeft : disk a p c ⊆ disk a b c := disk_le (convex_convexHull ..) ha (hAB hab) hc
  have hRight : disk p b c ⊆ disk a b c := disk_le (convex_convexHull ..) (hAB hab) hb hc
  have leftCut := hi.split_left hp
  have rightCut := hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)
  obtain ⟨L,La,Lb,Lp,Lc,neg,pos⟩ := hi.split_separator hp
  have noA : a ∉ disk p b c := fun h => La.not_ge (pos a h)
  have noB : b ∉ disk a p c := fun h => Lb.not_ge (neg b h)
  have pb := (disk_sides p b c).1
  have ap := (disk_sides a p c).1
  have ac := (disk_sides a p c).2.1
  have pbMeets {x} (hx : x ∈ side p b) (hl : x ∈ disk a p c) : x = p :=
    endpoint_of_nonpos Lp Lb hx (neg x hl)
  have apMeets {x} (hx : x ∈ side a p) (hr : x ∈ disk p b c) : x = p :=
    endpoint_of_nonneg Lp La (side_comm a p ▸ hx) (pos x hr)
  have acMeets {x} (hx : x ∈ side a c) (hr : x ∈ disk p b c) : x = c :=
    endpoint_of_nonneg Lc La (side_comm a c ▸ hx) (pos x hr)
  have hpR : disk c b p = disk p b c := by simp only [disk,insert_comm,pair_comm]
  have hpL : disk a c p = disk a p c := by rw [disk, pair_comm c p]; rfl
  have hpC : disk p c b = disk p b c := by rw [disk, pair_comm c b]; rfl
  constructor
  · intro C hCK hC hclear
    have touchLeft {x} (hx : x ∈ C) (hd : x ∈ disk a p c) : x = a :=
      (hclear x hx (hLeft hd)).resolve_right fun e => noB (e ▸ hd)
    have touchRight {x} (hx : x ∈ C) (hd : x ∈ disk p b c) : x = b :=
      (hclear x hx (hRight hd)).resolve_left fun e => noA (e ▸ hd)
    have step₁ := leftBase (side p b ∪ C) (union_subset (pb.trans (hRight.trans hK)) hCK)
      ((PolyArc.edge rightCut.ne.symm).join hC (fun _ hx h => touchRight h (pb hx)))
      (by rintro x (hs|hs) hd; exact Or.inr (pbMeets hs hd); exact Or.inl (touchLeft hs hd))
    have step₂ := rightBase (C ∪ side a c) (union_subset hCK (hAC.trans hK))
      (hC.join (PolyArc.edge hi.rotate.rotate.ne.symm) (fun _ h hx => touchLeft h (ac hx)))
      (by
        rintro x (h|h) hd <;> rw [hpR] at hd
        · exact Or.inr (touchRight h hd)
        · exact Or.inl (acMeets h hd))
    rw [← union_assoc,split_side hab] at step₁
    exact .trans _ _ _ step₁ (.symm _ _ (by simpa only [union_assoc,union_left_comm,union_comm] using step₂))
  · intro C hCK hC hclear
    have touches {x} (hx : x ∈ C) (hd : x ∈ disk a b c) : x = a ∨ x = c :=
      hclear x hx (show x ∈ disk a c b by simpa only [disk,pair_comm c b] using hd)
    have tip : c ∉ side a p := by
      obtain ⟨J,ja,jp,jc⟩ := leftCut 0 0 1
      intro hcIn
      have hle := ((convex_Iic (𝕜 := ℝ) 0).affine_preimage J).segment_subset ja.le jp.le hcIn
      change J c ≤ 0 at hle
      linarith
    have step₁ := leftSide C hCK hC (fun x h hd => touches h (hLeft (hpL ▸ hd)))
    have step₂ := rightSide (C ∪ side a p) (union_subset hCK (ap.trans (hLeft.trans hK)))
      (hC.join (.edge leftCut.ne) (fun _ h hx =>
        (touches h (hLeft (ap hx))).resolve_right (fun eq => tip (eq ▸ hx))))
      (by
        rintro x (h|h) hd <;> rw [hpC] at hd
        · exact Or.inr ((touches h (hRight hd)).resolve_left (fun eq => noA (eq ▸ hd)))
        · exact Or.inl (apMeets h hd))
    rw [← split_side hab]
    exact .trans _ _ _ step₁ (by simpa only [union_assoc,union_left_comm,union_comm] using step₂)

/-- An unordered triangular face is sweepable along any of its sides. -/
def FaceExchange (f : R3 → R3) (K V : Set R3) : Prop :=
  ∀ a b c : R3, ({a,b,c} : Set R3) = V → Independent a b c → DiskExchange f K a b c

private theorem exchange_permutations {f K a b c}
    (h₁ : Independent a b c → DiskExchange f K a b c)
    (h₂ : Independent a c b → DiskExchange f K a c b)
    (h₃ : Independent b c a → DiskExchange f K b c a) :
    FaceExchange f K {a,b,c} := by
  intro x y z he hi
  have mem (v : R3) (hv : v ∈ ({x,y,z} : Set R3)) : v = a ∨ v = b ∨ v = c := by
    have h : v ∈ ({a,b,c} : Set R3) := he ▸ hv
    simpa only [mem_insert_iff,mem_singleton_iff] using h
  have hx := mem x (by simp)
  have hy := mem y (by simp)
  have hz := mem z (by simp)
  have hxy := hi.ne
  have hyz := hi.rotate.ne
  have hzx := hi.rotate.rotate.ne
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
  all_goals first
    | contradiction
    | exact h₁ hi
    | exact h₂ hi
    | exact h₃ hi
    | exact (h₁ hi.swap).reverse
    | exact (h₂ hi.swap).reverse
    | exact (h₃ hi.swap).reverse

theorem FaceExchange.cut {f K a b c p} (hp : p ∈ openSegment ℝ a b)
    (hK : disk a b c ⊆ K) (hl : FaceExchange f K {a,p,c}) (hr : FaceExchange f K {p,b,c}) :
    FaceExchange f K {a,b,c} := by
  have cutSide {a b c p : R3} (hi : Independent a b c) (hp : p ∈ openSegment ℝ a b)
      (hK : disk a b c ⊆ K) (hl : FaceExchange f K {a,p,c}) (hr : FaceExchange f K {p,b,c}) :
      DiskExchange f K a b c ∧ DiskExchange f K a c b := by
    have l := hi.split_left hp
    have r := (hi.swap.split_left (openSegment_symm ℝ a b ▸ hp)).swap
    apply exchange_halves hi hp hK (hl _ _ _ rfl l)
      (hr _ _ _ (by simp only [insert_comm,pair_comm]) r.rotate.swap)
      (hl _ _ _ (by simp only [pair_comm]) l.rotate.rotate.swap)
      (hr _ _ _ (by simp only [insert_comm,pair_comm]) r.rotate.rotate.swap)
  apply exchange_permutations
  · exact fun hi => (cutSide hi hp hK hl hr).1
  · exact fun hi => (cutSide hi.rotate.rotate.swap hp hK hl hr).2
  · intro hi
    exact (cutSide hi.rotate.rotate.swap (openSegment_symm ℝ a b ▸ hp)
      (disk_swap a b c ▸ hK)
      (by rw [insert_comm b p]; exact hr) (by rw [insert_comm p a]; exact hl)).2

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
