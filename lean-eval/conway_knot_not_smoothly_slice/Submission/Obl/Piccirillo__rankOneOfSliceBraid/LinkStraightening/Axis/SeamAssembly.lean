-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamAssembly.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamTree
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TreeTiles

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set SimpleGraph LeanEval.KnotTheory TileExchange

variable {P E : Type*}

theorem seamPair_adj_iff {side : E → Bool → P} (different : ∀ e, side e false ≠ side e true)
    (p q : P) : (seamPairGraph side).Adj p q ↔ ∃ e, s(side e false,side e true) = s(p,q) := by
  refine ⟨fun h => h.1,fun ⟨e,eq⟩ => ⟨⟨e,eq⟩,?_⟩⟩
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact different e
  · exact (different e).symm

/-- The part that is removed from the common rim of an adjacent pair. -/
def seamOpening (side : E → Bool → P) (opened : E → Set R3) (p q : P) : Set R3 :=
  ⋃ (e : E) (_ : s(side e false,side e true) = s(p,q)), opened e

theorem seamOpening_of_pair {side : E → Bool → P} {opened : E → Set R3}
    (unique : Function.Injective (fun e => s(side e false,side e true))) {p q : P} {e : E}
    (eq : s(side e false,side e true) = s(p,q)) : seamOpening side opened p q = opened e := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨f,hf,hit⟩ := mem_iUnion₂.mp hx
    exact unique (hf.trans eq.symm) ▸ hit
  · exact fun _ h => mem_iUnion₂.mpr ⟨e,eq,h⟩

/-- Assemble planar tiles once every intersection of two distinct bodies has
been assigned to a common seam. The converse inclusions follow from HasSide. -/
noncomputable def assembleSeams (side : E → Bool → P) (tile : P → TileExchange.Tile)
    (closed opened : E → Set R3) (different : ∀ e, side e false ≠ side e true)
    (unique : Function.Injective (fun e => s(side e false,side e true)))
    (hasSide : ∀ e b, (tile (side e b)).HasSide (closed e) (opened e))
    (common : ∀ p q, p ≠ q → ∀ x ∈ (tile p).body ∩ (tile q).body,
      ∃ e, s(side e false,side e true) = s(p,q) ∧ x ∈ closed e) : Assembly P where
  graph := seamPairGraph side
  tile := tile
  opening := seamOpening side opened
  swap := by intro p q; simp only [seamOpening,Sym2.eq_swap (a := p) (b := q)]
  sides := by
    intro p q adj
    obtain ⟨e,eq⟩ := (seamPair_adj_iff different p q).mp adj
    have inside (b : Bool) : closed e ⊆ (tile (side e b)).body :=
      (Tile.side_geometry (hasSide e b)).1.trans (tile _).rim_subset
    have meet : (tile p).body ∩ (tile q).body = closed e := by
      refine subset_antisymm (fun x hx => ?_) ?_
      · obtain ⟨f,hf,hit⟩ := common p q adj.ne x hx
        exact unique (hf.trans eq.symm) ▸ hit
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact subset_inter (inside false) (inside true)
        · exact subset_inter (inside true) (inside false)
    rw [meet,seamOpening_of_pair unique eq]
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hasSide e false
    · exact hasSide e true
  separate := by
    intro p q diff missing
    apply Set.disjoint_left.mpr
    intro x hp hq
    obtain ⟨e,eq,_⟩ := common p q diff x ⟨hp,hq⟩
    exact missing ((seamPair_adj_iff different p q).mpr ⟨e,eq⟩)

/-- A point survives on the assembled rim precisely when it is on one tile
boundary away from the open portions of all seams incident to that tile. -/
theorem assembleSeams_rim_univ (side : E → Bool → P) (tile : P → TileExchange.Tile)
    (closed opened : E → Set R3) (different : ∀ e, side e false ≠ side e true)
    (unique : Function.Injective (fun e => s(side e false,side e true)))
    (hasSide : ∀ e b, (tile (side e b)).HasSide (closed e) (opened e))
    (common : ∀ p q, p ≠ q → ∀ x ∈ (tile p).body ∩ (tile q).body,
      ∃ e, s(side e false,side e true) = s(p,q) ∧ x ∈ closed e) :
    (assembleSeams side tile closed opened different unique hasSide common).rim univ =
      {x | ∃ p, x ∈ (tile p).rim ∧ ∀ e b, side e b = p → x ∉ opened e} := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hx
    refine ⟨p,hp.1,fun e b eb => ?_⟩
    subst p
    have adj : (seamPairGraph side).Adj (side e false) (side e true) :=
      (seamPair_adj_iff different _ _).mpr ⟨e,rfl⟩
    cases b with
    | false =>
      have h := hp.2 (side e true) (mem_univ _) adj
      rwa [show (assembleSeams side tile closed opened different unique hasSide common).opening _ _ =
        opened e from seamOpening_of_pair unique rfl] at h
    | true =>
      have h := hp.2 (side e false) (mem_univ _) adj.symm
      rwa [show (assembleSeams side tile closed opened different unique hasSide common).opening _ _ =
        opened e from seamOpening_of_pair unique (Sym2.eq_swap ..)] at h
  · rintro ⟨p,hp,keep⟩
    refine mem_iUnion₂.mpr ⟨p,mem_univ _,hp,?_⟩
    intro q _ adj
    obtain ⟨e,eq⟩ := (seamPair_adj_iff different p q).mp adj
    change x ∉ seamOpening side opened p q
    rw [seamOpening_of_pair unique eq]
    rcases Sym2.eq_iff.mp eq with h | h
    · exact keep e false h.1
    · exact keep e true h.2

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
