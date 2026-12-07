import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Frame
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Paths
import Submission.Lib.KirbyRealization.RationalEdges

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap Filter Submission.Lib.KirbyRealization
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
open scoped Topology

noncomputable section

def closedLoop (a b : Point) (l : Loop) := b :: (l++[a])

theorem closed_edges (a b : Point) (l : Loop) :
    edges (closedLoop a b l) = chain b l a ++ [(a,b)] := by
  rw [closedLoop,edges_cons,chain_join b a b l []]
  rfl

theorem closed_locus (a b : Point) (l : Loop) :
    locus (closedLoop a b l) = carrier (chain b l a) ∪ segment ℚ a b := by
  rw [locus,closed_edges,carrier_append,carrier_single]

def closingIx (a b : Point) (l : Loop) : Ix (closedLoop a b l) :=
  ⟨(chain b l a).length, by simp [closed_edges]⟩

theorem closing_edge (a b : Point) (l : Loop) : edge (closingIx a b l) = (a,b) := by
  simp [edge,closingIx,closed_edges]

theorem return_clear {a b : Point} {l : Loop} (hp : Simple (closedLoop a b l))
    {s : ℚ} (hs : s ∈ Ioo 0 1) : lineMap a b s ∉ carrier (chain b l a) := by
  rintro ⟨f,hf,hz⟩
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hf
  let i := closingIx a b l
  let k : Ix (closedLoop a b l) := ⟨j,by rw [closed_edges]; simp; omega⟩
  have hk : edge k = (chain b l a)[j] := by
    simp [k,edge,closed_edges,List.getElem_append_left hj]
  have hi : posn i s = lineMap a b s := by
    simp [posn,i,closing_edge,mix,lineMap_apply_module]
  rw [← hk,edge_params] at hz
  obtain ⟨t,ht,he⟩ := hz
  rw [← hi] at he
  rcases ht.2.lt_or_eq with hlt|rfl
  · have eq := (posn_inj hp ⟨ht.1,hlt⟩ ⟨hs.1.le,hs.2⟩ he).1
    exact hj.ne (congrArg Fin.val eq)
  · rw [posn_end] at he
    exact hs.1.ne (posn_inj hp ⟨le_rfl,zero_lt_one⟩ ⟨hs.1.le,hs.2⟩ he).2

theorem finite_hull_closed {S : Set Point} (h : S.Finite) : IsClosed (convexHull ℚ S) := by
  have eq : convexHull ℚ S = castCoordinates ⁻¹' convexHull ℝ (castCoordinates '' S) := by
    ext z
    constructor
    · exact cast_mem_convexHull
    · intro hz
      by_contra hq
      have hd : Disjoint (convexHull ℚ {z}) (convexHull ℚ S) := by simpa using hq
      have hr := (disjoint_cast_convexHulls_iff {z} S).2 hd
      simpa using (disjoint_singleton_left.mp (by simpa using hr) hz : False)
  rw [eq]
  apply ((h.image _).isCompact_convexHull ℝ).isClosed.preimage
  apply continuous_pi
  intro i
  change Continuous (fun z : Point => (z i : ℝ))
  fun_prop

theorem carrier_closed (es : List Edge) : IsClosed (carrier es) := by
  induction es with
  | nil => simp [carrier]
  | cons e es ih =>
    rw [Submission.Obl.Piccirillo__reducesOfPolygonalPictures.carrier_cons,← convexHull_pair]
    exact (finite_hull_closed (by simp)).union ih

theorem swept_closed (w : Point) (es : List Edge) :
    IsClosed (sweep w '' (carrier es ×ˢ I)) := by
  induction es with
  | nil => simp [carrier]
  | cons e es ih =>
    rw [Submission.Obl.Piccirillo__reducesOfPolygonalPictures.carrier_cons,union_prod,image_union]
    apply IsClosed.union _ ih
    change IsClosed (sweepAffine w '' (segment ℚ e.1 e.2 ×ˢ Icc (0:ℚ) 1))
    rw [← segment_eq_Icc zero_le_one,← convexHull_pair,← convexHull_pair,← convexHull_prod,
      (sweepAffine w).image_convexHull]
    apply finite_hull_closed
    exact ((Set.toFinite ({e.1,e.2} : Set Point)).prod (Set.toFinite ({0,1} : Set ℚ))).image _

def walls (ts : List Triangle) : Set Point := ⋃ t ∈ ts, convexHull ℚ (range t)

theorem walls_closed (ts : List Triangle) : IsClosed (walls ts) :=
  ts.finite_toSet.isClosed_biUnion (fun t _ => finite_hull_closed (finite_range t))

theorem misses_iff {ts : List Triangle} {S : Set Point} : Misses ts S ↔ Disjoint (walls ts) S := by
  simp [Misses,walls,Set.disjoint_iUnion_left]

/-- Open room for the modified panels, including clearance from the unmodified
part of the moving collar. -/
structure Room {r k p q : Loop} (D : Site r k p q) (w : Point) (ts : List Triangle)
    (a b : Point) (l : Loop) (U : Set Point) : Prop where
  cv : Convex ℚ U
  op : IsOpen U
  center : lineMap a b (1/2 : ℚ) ∈ U
  fixed : Disjoint U (locus r ∪ locus k)
  strip : Disjoint U (sweep D.v '' cylinder k)
  remote : Disjoint U (sweep w '' (carrier (chain b l a) ×ˢ I))
  obstacles : Misses ts U
  axisOnly : ∀ z ∈ U, z ∈ locus q → z ∈ axis (lineMap a b (1/2 : ℚ)) (b-a)

theorem choose_room {r k p q : Loop} (D : Site r k p q) {w : Point} {ts : List Triangle}
    {a b : Point} {l m : Loop}
    (hp : Simple (closedLoop a b l)) (hq : Simple (closedLoop a b m))
    (old : locus (closedLoop a b l) = locus p) (newRim : locus (closedLoop a b m) = locus q)
    (seam : arc D.x D.y D.shared ⊆ carrier (chain b l a))
    (emb : InjOn (sweep w) (cylinder p)) (fit : D.Fits (sweep w))
    (miss : Misses ts (sweep w '' cylinder p)) :
    ∃ U, Room D w ts a b l U := by
  let c := lineMap a b (1/2 : ℚ)
  let S := locus r ∪ locus k
  let K := sweep D.v '' cylinder k
  let R := sweep w '' (carrier (chain b l a) ×ˢ I)
  let Q := carrier (chain b m a)
  let bad := S ∪ K ∪ R ∪ walls ts ∪ Q
  have hs : (1/2 : ℚ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have cseg : c ∈ segment ℚ a b := segment_eq_image_lineMap (𝕜 := ℚ) a b ▸
    ⟨_,⟨hs.1.le,hs.2.le⟩,rfl⟩
  rw [closed_locus] at old newRim
  have cp : c ∈ locus p := old ▸ Or.inr cseg
  have cw := base_mem_sweep w cp
  have offS : c ∉ S := disjoint_left.mp fit.1 cw
  have offK : c ∉ K := fun h => return_clear hp hs (seam (fit.2 ⟨cw,h⟩))
  have offR : c ∉ R := by
    rintro ⟨⟨u,t⟩,⟨hu,ht⟩,he⟩
    have eq := emb (x₁ := (u,t)) (x₂ := (c,0)) ⟨old ▸ Or.inl hu,ht⟩ ⟨cp,le_rfl,zero_le_one⟩
      (by simpa [sweep] using he)
    have heq : u = c := congrArg Prod.fst eq
    rw [heq] at hu
    exact return_clear hp hs hu
  have offT := disjoint_right.mp (misses_iff.mp miss) cw
  have offQ : c ∉ Q := return_clear hq hs
  have cbad : c ∈ badᶜ := by simp [bad,offS,offK,offR,offQ,offT]
  have closed : IsClosed bad := (((((carrier_closed _).union (carrier_closed _)).union
    (swept_closed _ _)).union (swept_closed _ _)).union (walls_closed _)).union (carrier_closed _)
  obtain ⟨V,⟨hn,cv⟩,hV⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℚ) c).mem_iff.mp
    (closed.isOpen_compl.mem_nhds cbad)
  let U := interior V
  have clear : ∀ {z}, z ∈ U → z ∉ bad := fun hz => hV (interior_subset hz)
  refine ⟨U,cv.interior,isOpen_interior,mem_interior_iff_mem_nhds.mpr hn,
    disjoint_left.mpr (fun z hz h => clear hz (Or.inl (Or.inl (Or.inl (Or.inl h))))),
    disjoint_left.mpr (fun z hz h => clear hz (Or.inl (Or.inl (Or.inl (Or.inr h))))),
    disjoint_left.mpr (fun z hz h => clear hz (Or.inl (Or.inl (Or.inr h)))),
    misses_iff.mpr (disjoint_right.mpr fun z hz h => clear hz (Or.inl (Or.inr h))),?_⟩
  intro z hz hqz
  rw [← newRim] at hqz
  have seg := hqz.resolve_left fun h => clear hz (Or.inr h)
  obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap (𝕜 := ℚ) a b ▸ seg
  refine ⟨t-1/2,?_⟩
  simp only [lineMap_apply_module]
  module

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
