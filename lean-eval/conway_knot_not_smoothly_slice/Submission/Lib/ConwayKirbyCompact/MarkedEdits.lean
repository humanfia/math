-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.ArcMovie
import Submission.Lib.KirbyPictures

namespace Submission.Lib.ConwayKirbyCompact

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks

/-- The move relation with validity at each arriving diagram. -/
abbrev MarkedMovie := Relation.ReflTransGen (fun d e : Diagram => Move d e ∧ e.Valid)

theorem edge_carrier_union (r g : Loop) : carrier (edges r ++ edges g) = locus r ∪ locus g := by
  delta locus carrier
  ext x
  simp only [mem_union, mem_ofPred_eq, List.mem_append, or_and_right, exists_or]

private theorem expands_disjoint {p q : Loop} {avoid : Set Point} (h : Expands p q avoid) :
    Disjoint (locus p) avoid ↔ Disjoint (locus q) avoid := by
  obtain ⟨a,b,c,rest,_,hclear,_,hp,hq⟩ := h
  let t := ({a,b,c} : Set Point)
  have edge {x y : Point} (hx : x ∈ t) (hy : y ∈ t) : Disjoint (segment ℚ x y) avoid :=
    hclear.mono_left ((convex_convexHull ℚ t).segment_subset
      (subset_convexHull ℚ t hx) (subset_convexHull ℚ t hy))
  have hab := edge (x := a) (y := b) (by simp [t]) (by simp [t])
  have hac := edge (x := a) (y := c) (by simp [t]) (by simp [t])
  have hcb := edge (x := c) (y := b) (by simp [t]) (by simp [t])
  rw [hp,hq]
  simp only [Set.disjoint_union_left, hab, hac, hcb, and_true]

private theorem step_disjoint {p q : Loop} {avoid : Set Point} (h : IsotopyStep p q avoid) :
    Disjoint (locus p) avoid ↔ Disjoint (locus q) avoid := by
  rcases h with h | h | h
  · rw [h]
  · exact expands_disjoint h
  · exact (expands_disjoint h).symm

private theorem step_symm {p q : Loop} {avoid : Set Point} (h : IsotopyStep p q avoid) :
    IsotopyStep q p avoid := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

private theorem blue_valid {r p q g : Loop} (hv : (Diagram.mk r p g).Valid)
    (h : IsotopyStep p q (locus r ∪ locus g)) (hs : Simple q) : (Diagram.mk r q g).Valid := by
  obtain ⟨hr,_,hg,hrp,hrg,hpg⟩ := hv
  have hd := (step_disjoint h).mp (Set.disjoint_union_right.mpr ⟨hrp.symm,hpg⟩)
  obtain ⟨hqr,hqg⟩ := Set.disjoint_union_right.mp hd
  exact ⟨hr,hs,hg,hqr.symm,hrg,hqg⟩

/-- Lift a relative arc movie in either direction, retaining the red and green marks. -/
theorem marked_blue_movie {r p q g : Loop} (hv : (Diagram.mk r p g).Valid)
    (movie : MovieSection (edges r ++ edges g) p q) :
    (Diagram.mk r q g).Valid ∧ MarkedMovie ⟨r,p,g⟩ ⟨r,q,g⟩ ∧
      MarkedMovie ⟨r,q,g⟩ ⟨r,p,g⟩ := by
  have hm := movie hv.2.1
  clear movie
  rw [edge_carrier_union] at hm
  induction hm with
  | refl => exact ⟨hv, .refl, .refl⟩
  | tail _ h ih =>
    have hvalid := blue_valid ih.1 h.1 h.2
    exact ⟨hvalid, .tail ih.2.1 ⟨.blue h.1,hvalid⟩,
      .head ⟨.blue (step_symm h.1),ih.1⟩ ih.2.2⟩

theorem reduces_of_movie {d e : Diagram} {P : LeanEval.KnotTheory.PLKnot}
    (hd : d.Valid) (hm : MarkedMovie d e) (h : Reduces e P) : Reduces d P := by
  obtain ⟨_,l,s,f,m,c,i,v⟩ := h
  exact ⟨hd,l,s,f,hm.trans m,c,i,v⟩

end Submission.Lib.ConwayKirbyCompact
