-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamCrossing.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanPieces
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.MatchedArc

open Set Filter Topology Classical
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanPieces

private theorem complementary_arc {J P : Set Plane} {p q : Plane} (j : IsJordanCurve J)
    (arc : IsArcBetween P p q) (sub : P ⊆ J) : ∃ Q, IsCutPair J p q P Q := by
  obtain ⟨A,B,h⟩ := exists_isCutPair j (sub arc.left_mem) (sub arc.right_mem) arc.ne
  let U := P \ {p,q}
  have cover : U ⊆ A ∪ B := h.union_eq.symm ▸ sdiff_subset.trans sub
  have choose : U ⊆ A ∨ U ⊆ B := by
    by_contra! bad
    obtain ⟨x,hx,nA⟩ := not_subset.mp bad.1
    obtain ⟨y,hy,nB⟩ := not_subset.mp bad.2
    obtain ⟨z,hz,za,zb⟩ := isPreconnected_closed_iff.mp arc.isPreconnected_diff
      A B h.fst.isArc.isCompact.isClosed h.snd.isArc.isCompact.isClosed cover
      ⟨y,hy,(cover hy).resolve_right nB⟩ ⟨x,hx,(cover hx).resolve_left nA⟩
    exact hz.2 (h.inter_eq ▸ (show z ∈ A ∩ B from ⟨za,zb⟩))
  have entire (S : Set Plane) (hs : IsArcBetween S p q) (inc : U ⊆ S) : P = S := by
    have inc' := closure_minimal inc hs.isArc.isCompact.isClosed
    change closure (P \ {p,q}) ⊆ S at inc'
    rw [arc.closure_diff] at inc'
    exact IsArcBetween.eq_of_subset_arc arc hs hs inc' Subset.rfl
  rcases choose with ha | hb
  · exact ⟨B,(entire A h.fst ha).symm ▸ h⟩
  · exact ⟨A,(entire B h.snd hb).symm ▸ h.symm⟩

/-- Each disk on a cut has a genuine boundary arc leading into each of the
cut's two endpoints on the original polygon rim. -/
theorem Partition.cut_meets_rim {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)
    {P : Set Plane} {p q : Plane} (a : IsCrosscut C P p q)
    (proper : ∀ Q ∈ cuts, ∃ u v, IsCrosscut C Q u v)
    (apart : ∀ Q ∈ cuts, Q ≠ P → Disjoint P Q) {J : Set Plane} (hJ : J ∈ d.rims) (pj : P ⊆ J)
    {z : Plane} (hz : z = p ∨ z = q) : z ∈ closure ((C ∩ J) \ {p,q}) := by
  obtain ⟨A,comp⟩ := complementary_arc (d.jordan J hJ) a.arc pj
  let bad := ⋃ Q ∈ cuts.erase P, Q
  have cB : IsClosed bad := by
    apply (cuts.erase P).finite_toSet.isClosed_biUnion
    intro Q hQ
    obtain ⟨u,v,hq⟩ := proper Q (Finset.mem_of_mem_erase hQ)
    exact hq.arc.isArc.isCompact.isClosed
  have base : z ∉ bad := by
    intro mem
    obtain ⟨Q,hQ,zQ⟩ := mem_iUnion₂.mp mem
    have pin : z ∈ P := hz.elim (fun e => e ▸ a.arc.left_mem) (fun e => e ▸ a.arc.right_mem)
    exact Set.disjoint_left.mp (apart Q (Finset.mem_erase.mp hQ).2 (Finset.mem_erase.mp hQ).1) pin zQ
  have lim : z ∈ closure (A \ {p,q}) := hz.elim (fun e => e ▸ comp.snd.left_mem_closure_diff)
    (fun e => e ▸ comp.snd.right_mem_closure_diff)
  apply closure_mono (s := badᶜ ∩ (A \ {p,q})) _ (cB.isOpen_compl.inter_closure ⟨base,lim⟩)
  rintro x ⟨nb,xA,off⟩
  have xJ := comp.snd_subset xA
  have xP : x ∉ P := fun hp => off (comp.inter_eq ▸ (show x ∈ P ∩ A from ⟨hp,xA⟩))
  have avail : multiplicity cuts x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro Q hQ xQ
    by_cases eq : Q = P
    · exact xP (eq ▸ xQ)
    · exact nb (mem_iUnion₂.mpr ⟨Q,Finset.mem_erase.mpr ⟨eq,hQ⟩,xQ⟩)
  have counted : 0 < multiplicity d.rims x :=
    Finset.card_pos.mpr ⟨J,Finset.mem_filter.mpr ⟨hJ,xJ⟩⟩
  have xC : x ∈ C := by
    by_contra no
    simp [d.boundary x,no,avail] at counted
  exact ⟨⟨xC,xJ⟩,off⟩

/-- At a crossing of a coarse seam, the two polygons incident on the cut are
exactly the two polygons on the adjacent boundary intervals. The two incident
polygons are always different within this coarse face. -/
theorem Partition.seam_crossing {C : Set Plane} {cuts : Finset (Set Plane)}
    (d : Partition C cuts) {P : Set Plane} {p q z : Plane} (a : IsCrosscut C P p q)
    (hP : P ∈ cuts) (zEnd : z = p ∨ z = q)
    (proper : ∀ Q ∈ cuts, ∃ u v, IsCrosscut C Q u v)
    (apart : ∀ Q ∈ cuts, Q ≠ P → Disjoint P Q)
    {S T : Set Plane} (cS : IsConnected S) (cT : IsConnected T) (sC : S ⊆ C) (tC : T ⊆ C)
    (sClear : ∀ Q ∈ cuts, Disjoint S Q) (tClear : ∀ Q ∈ cuts, Disjoint T Q)
    (near : ∀ᶠ x in 𝓝 z, x ∈ C → x ≠ z → x ∈ S ∪ T) :
    ∃ L ∈ d.rims, ∃ R ∈ d.rims, L ≠ R ∧ closure S ⊆ L ∧ closure T ⊆ R ∧ P ⊆ L ∧ P ⊆ R ∧
      (∀ x ∈ S, d.rims.filter (x ∈ ·) = {L}) ∧ (∀ x ∈ T, d.rims.filter (x ∈ ·) = {R}) ∧
      ∀ x ∈ P \ {p,q}, d.rims.filter (x ∈ ·) = {L,R} := by
  classical
  obtain ⟨L,hL,sL,onS⟩ := d.seam cS sC sClear
  obtain ⟨R,hR,tR,onT⟩ := d.seam cT tC tClear
  obtain ⟨A,hA,B,hB,ne,pA,pB,cut⟩ := d.cut_sides a hP apart
  have pick {J : Set Plane} (hJ : J ∈ d.rims) (sub : P ⊆ J) : J = L ∨ J = R := by
    have cl := d.cut_meets_rim a proper apart hJ sub zEnd
    obtain ⟨x,hx,valid⟩ := Filter.Frequently.exists (frequently_mem_iff_neBot.mpr
      (mem_closure_iff_nhdsWithin_neBot.mp cl) |>.and_eventually near)
    have xne : x ≠ z := fun eq => hx.2 (eq.symm ▸ (by simpa using zEnd))
    have member : J ∈ d.rims.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hJ,hx.1.2⟩
    rcases valid hx.1.1 xne with hs | ht
    · exact Or.inl (Finset.mem_singleton.mp (onS x hs ▸ member))
    · exact Or.inr (Finset.mem_singleton.mp (onT x ht ▸ member))
  have aa := pick hA pA
  have bb := pick hB pB
  have choices : A = L ∧ B = R ∨ A = R ∧ B = L := by grind only
  refine ⟨L,hL,R,hR,?_,sL,tR,?_,?_,onS,onT,?_⟩
  · grind
  · grind
  · grind
  · intro x hx
    rcases choices with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cut x hx
    · simpa [Finset.pair_comm] using cut x hx

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanPieces
