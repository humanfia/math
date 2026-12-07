import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SampleRange

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open LeanEval.KnotTheory Set
open Submission.Lib.OrientedPolygonMoves Submission.Lib.RectangularDiagrams
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

namespace PolygonStages

variable {I J : Type*} (M : PolygonStages I) (K : PolygonStages J)

theorem sample_visit (r : HeightRuler M.cycles) (t : unitInterval) (p : r.cycle.Node) :
    NextVisit (range (M.poly t)) (range (r.sample t)) (r.sample t p) (r.sample t (r.cycle.perm p)) := by
  let v := p.1
  let P := M.poly t v.1
  let n := (P.vertices.length : ℝ)
  have hn : 0 < n := length_pos P
  let a := r.cut v p.2.val
  let b := r.cut v (p.2.val+1)
  have ab : a<b := (r.cut_pos_order v (Nat.lt_succ_self _)).mpr p.2.isLt
  have clock {s : ℝ} (hs : s ∈ Icc 0 1) :
      loop P ((v.2.val+s)/n) = M.cycles.edge t v s := by
    change plCurve P.vertices (((v.2.val+s)/n)*n) = M.edge t v s
    rw [div_mul_cancel₀ _ hn.ne']
    exact (M.edge_poly t v hs).symm
  refine ⟨P,⟨v.1,rfl⟩,(v.2.val+a)/n,(v.2.val+b)/n,
    (div_lt_div_iff_of_pos_right hn).mpr (add_lt_add_right ab _),
    (clock (r.cut_mem _ _)).trans (r.edge_cut t p),
    (clock (r.cut_mem _ _)).trans (r.edge_next_cut t p),?_⟩
  intro z hz
  let s := z*n-v.2.val
  have hs : s ∈ Ioo a b := by
    have lo := (div_lt_iff₀ hn).mp hz.1
    have hi := (lt_div_iff₀ hn).mp hz.2
    exact ⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩
  have mem : s ∈ Icc (0:ℝ) 1 :=
    ⟨(r.cut_mem _ _).1.trans hs.1.le,hs.2.le.trans (r.cut_mem _ _).2⟩
  have ez : (v.2.val+s)/n=z := by
    rw [div_eq_iff hn.ne']
    dsimp [s]
    ring
  rw [← ez,clock mem]
  exact r.no_sample_between t p hs

theorem is_link [Finite I] (t : unitInterval) : IsLink (range (M.poly t)) := by
  refine ⟨finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact M.simple t i
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact M.disjoint t i j (ne ∘ congrArg (M.poly t))

private theorem carrier_carries {t u : unitInterval}
    (c : CarriesLink id (range (M.poly t)) (range (K.poly u))) :
    M.cycles.carrier t = K.cycles.carrier u := by
  rw [M.carrier,K.carrier]
  apply le_antisymm
  · apply iUnion_subset
    intro i
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := c.1 _ (mem_range_self i)
    have eq : (M.poly t i).image = (K.poly u j).image := by simpa using image_carries hj
    exact eq ▸ subset_iUnion (fun j => (K.poly u j).image) j
  · apply iUnion_subset
    intro j
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := c.2 _ (mem_range_self j)
    have eq : (M.poly t i).image = (K.poly u j).image := by simpa using image_carries hi
    exact eq.symm ▸ subset_iUnion (fun i => (M.poly t i).image) i

/-- Two presentations of the same oriented polygons have identical section
points and directed neighbors when cut by the same physical ruler. -/
noncomputable def sectionMatch [Finite J] (r : HeightRuler M.cycles) (q : HeightRuler K.cycles)
    (t u : unitInterval) (c : CarriesLink id (range (M.poly t)) (range (K.poly u)))
    (height : M.height=K.height) (ruler : r.height=q.height) : SectionMatch r q t u := by
  have ranges : range (r.sample t) = range (q.sample u) := by
    rw [r.range_sample,q.range_sample,M.carrier_carries K c]
    change _ ∩ M.height ⁻¹' range r.height = _ ∩ K.height ⁻¹' range q.height
    rw [height,ruler]
  let er := Equiv.ofInjective (r.sample t) (r.sample_injective t)
  let eq := Equiv.ofInjective (q.sample u) (q.sample_injective u)
  let mid := Equiv.subtypeEquivRight (Set.ext_iff.mp ranges)
  let e := (er.trans mid).trans eq.symm
  have pos (p : r.cycle.Node) : q.sample u (e p) = r.sample t p := by
    exact congrArg Subtype.val (eq.apply_symm_apply (mid (er p)))
  refine ⟨e,?_,?_,fun p => congrArg screen (pos p)⟩
  · intro p
    apply q.sample_injective u
    have a := (M.sample_visit r t p).carries c
    rw [ranges,← pos p,← pos (r.cycle.perm p)] at a
    exact NextVisit.unique (K.is_link u) (mem_range_self _) (mem_range_self _)
      (K.sample_visit q u (e p)) a
  · intro p
    apply q.increasing.injective
    rw [← q.height_sample,← ruler,← r.height_sample]
    change K.height (q.sample u (e p)) = M.height (r.sample t p)
    rw [pos,height]

theorem fine_grids_of_reparam [Fintype I] [Nonempty M.Vertex] [Fintype J] [Nonempty K.Vertex]
    (r : HeightRuler M.cycles) (q : HeightRuler K.cycles)
    (t u : unitInterval) (c : CarriesLink id (range (M.poly t)) (range (K.poly u)))
    (height : M.height=K.height) (ruler : r.height=q.height) :
    ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ s, Relation.EqvGen Move (r.grid N t s) (q.grid N u s) := by
  exact (M.sectionMatch K r q t u c height ruler).fine_grids

/-- Join two whole polygon motions whose touching endpoints are related by an
arbitrary increasing clock. One physical ruler and one fine mesh work for
every pair of times on opposite sides of the join. -/
theorem join_at_reparam [Fintype I] [Nonempty M.Vertex] [Fintype J] [Nonempty K.Vertex]
    (c : CarriesLink id (range (M.poly 1)) (range (K.poly 0))) (height : M.height=K.height) :
    ∃ (r : HeightRuler M.cycles) (q : HeightRuler K.cycles), r.height=q.height ∧
      ∃ ε > (0:ℝ), ∀ N : ℕ+, 1/(N.val:ℝ)<ε → ∀ t u b,
        Relation.EqvGen Move (r.grid N t b) (q.grid N u b) := by
  obtain ⟨r,q,planes⟩ := exists_common_rulers M.cycles K.cycles
  obtain ⟨a,apos,first⟩ := r.fine_grids_equivalent
  obtain ⟨b,bpos,mid⟩ := M.fine_grids_of_reparam K r q 1 0 c height planes
  obtain ⟨d,dpos,last⟩ := q.fine_grids_equivalent
  refine ⟨r,q,planes,min a (min b d),lt_min apos (lt_min bpos dpos),fun N fine t u s => ?_⟩
  exact .trans _ _ _ (first N (lt_min_iff.mp fine).1 t 1 s) (.trans _ _ _
    (mid N (lt_min_iff.mp (lt_min_iff.mp fine).2).1 s)
    (last N (lt_min_iff.mp (lt_min_iff.mp fine).2).2 0 u s))

end PolygonStages

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
