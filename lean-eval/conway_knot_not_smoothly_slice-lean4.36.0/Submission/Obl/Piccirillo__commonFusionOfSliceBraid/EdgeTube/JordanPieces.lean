-- Adapted from this LOT tree, o154/x0408 at 61b884a, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/JordanPieces.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.JordanClosed
import LeanPool.Schoenflies.Subarc
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.PolygonalCutPair

open Set Classical
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube

namespace JordanPieces

noncomputable def multiplicity (curves : Finset (Set Plane)) (x : Plane) : ℕ :=
  (curves.filter (fun J => x ∈ J)).card

private theorem multiplicity_insert (F : Finset (Set Plane)) (J : Set Plane) (h : J ∉ F)
    (x : Plane) : multiplicity (insert J F) x = multiplicity F x + (if x ∈ J then 1 else 0) := by
  by_cases hx : x ∈ J <;> simp [multiplicity,Finset.filter_insert,hx,h]

private theorem multiplicity_erase (F : Finset (Set Plane)) (J : Set Plane) (h : J ∈ F)
    (x : Plane) : multiplicity (F.erase J) x + (if x ∈ J then 1 else 0) = multiplicity F x := by
  rw [← multiplicity_insert _ _ (Finset.notMem_erase J F), Finset.insert_erase h]

/-- The disks remaining after a finite collection of disjoint crosscuts. The
multiplicity records which sides are doubled and which boundary portions remain single. -/
structure Partition (C : Set Plane) (cuts : Finset (Set Plane)) where
  rims : Finset (Set Plane)
  count : rims.card = cuts.card + 1
  jordan : ∀ J ∈ rims, IsJordanCurve J
  disjoint : ∀ J ∈ rims, ∀ K ∈ rims, J ≠ K → Disjoint (inside J) (inside K)
  cover : (⋃ J ∈ rims, inside J) = inside C \ ⋃ P ∈ cuts, P
  boundary : ∀ x, multiplicity rims x =
    (if x ∈ C then 1 else 0) + (if x ∈ C then 1 else 2) * multiplicity cuts x
  polygonal : _root_.Schoenflies.IsPolygonal C → ∀ J ∈ rims, _root_.Schoenflies.IsPolygonal J

private theorem locate {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)
    {P : Set Plane} {p q : Plane} (a : IsCrosscut C P p q)
    (apart : ∀ Q ∈ cuts, Disjoint P Q) :
    ∃ J ∈ d.rims, IsCrosscut J P p q := by
  let U := P \ {p,q}
  have conn : IsConnected U := a.arc.isConnected_diff
  have sub : U ⊆ ⋃ J ∈ d.rims, inside J := by
    rw [d.cover]
    intro x hx
    refine ⟨a.sdiff_subset hx,?_⟩
    intro hit
    obtain ⟨Q,hQ,hxQ⟩ := mem_iUnion₂.mp hit
    exact Set.disjoint_left.mp (apart Q hQ) hx.1 hxQ
  obtain ⟨x,hx⟩ := conn.nonempty
  obtain ⟨J,hJ,xJ⟩ := mem_iUnion₂.mp (sub hx)
  let V := ⋃ K ∈ d.rims.erase J, inside K
  have sep : Disjoint (inside J) V := by
    refine Set.disjoint_iUnion_right.mpr (fun K => Set.disjoint_iUnion_right.mpr (fun hk => ?_))
    exact d.disjoint J hJ K (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1.symm
  have split : U ⊆ inside J ∪ V := by
    intro y hy
    obtain ⟨K,hK,hyK⟩ := mem_iUnion₂.mp (sub hy)
    by_cases eq : K = J
    · exact Or.inl (eq ▸ hyK)
    · exact Or.inr (mem_iUnion₂.mpr ⟨K,Finset.mem_erase.mpr ⟨eq,hK⟩,hyK⟩)
  have op (K : Set Plane) (hk : K ∈ d.rims) := (jordan_curve_theorem (d.jordan K hk)).isOpen_inside
  have inJ := conn.isPreconnected.subset_left_of_subset_union (op J hJ)
    (isOpen_biUnion (fun K hk => op K (Finset.mem_of_mem_erase hk))) sep split ⟨x,hx,xJ⟩
  have subJ : inside J ⊆ inside C := by
    intro z hz
    exact (d.cover.subset (mem_iUnion₂.mpr ⟨J,hJ,hz⟩)).1
  have endmem {z : Plane} (orig : z ∈ C) (lim : z ∈ closure U) : z ∈ J := by
    have reach := (closure_mono inJ) lim
    rw [(IsRegionOf.inside J).closure_eq (jordan_curve_theorem (d.jordan J hJ))] at reach
    exact reach.resolve_left (fun hz => (inside_subset_compl (subJ hz)) orig)
  exact ⟨J,hJ,⟨d.jordan J hJ,a.arc,a.polygonal,
    endmem a.left_mem a.arc.left_mem_closure_diff,endmem a.right_mem a.arc.right_mem_closure_diff,inJ⟩⟩

/-- Adding one cut replaces the one disk it enters by exactly two Jordan disks. -/
theorem split {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)
    {P : Set Plane} {p q : Plane} (a : IsCrosscut C P p q) (fresh : P ∉ cuts)
    (apart : ∀ Q ∈ cuts, Disjoint P Q) : Nonempty (Partition C (insert P cuts)) := by
  obtain ⟨J,hJ,jcut⟩ := locate d a apart
  obtain ⟨A,B,h⟩ := exists_isCutPair jcut.curve jcut.left_mem jcut.right_mem (_root_.Schoenflies.IsArcBetween.ne jcut.arc)
  let L := A ∪ P
  let R := B ∪ P
  have jl : IsJordanCurve L := jcut.isJordanCurve_union h
  have jr : IsJordanCurve R := jcut.isJordanCurve_union h.symm
  obtain ⟨parts,lr,_,_,diff,_⟩ := crosscut_theorem jcut h
  change inside J \ P = inside L ∪ inside R at parts
  change Disjoint (inside L) (inside R) at lr
  have dne : L ≠ R := fun eq => diff (congrArg inside eq)
  have li : inside L ⊆ inside J := (subset_union_left.trans parts.symm.subset).trans sdiff_subset
  have ri : inside R ⊆ inside J := (subset_union_right.trans parts.symm.subset).trans sdiff_subset
  let E := d.rims.erase J
  have away (K : Set Plane) (hk : K ∈ E) : Disjoint (inside J) (inside K) :=
    d.disjoint J hJ K (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1.symm
  have freshR : R ∉ E := by
    intro hR
    obtain ⟨x,hx⟩ := (jordan_curve_theorem jr).isConnected_inside.nonempty
    exact Set.disjoint_left.mp (away R hR) (ri hx) hx
  have freshL : L ∉ E := by
    intro hL
    obtain ⟨x,hx⟩ := (jordan_curve_theorem jl).isConnected_inside.nonempty
    exact Set.disjoint_left.mp (away L hL) (li hx) hx
  let E' := insert L (insert R E)
  have fl : L ∉ insert R E := by simpa using And.intro dne freshL
  refine ⟨⟨E',?_,?_,?_,?_,?_,?_⟩⟩
  · simp only [E',Finset.card_insert_of_notMem fl,Finset.card_insert_of_notMem freshR,
      E,Finset.card_erase_of_mem hJ,Finset.card_insert_of_notMem fresh]
    have := d.count
    omega
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact jl
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact jr
    exact d.jordan K (Finset.mem_of_mem_erase hK)
  · intro K hK H hH ne
    have new_or (S : Set Plane) (hs : S ∈ E') : S = L ∨ S = R ∨ S ∈ E := by simpa [E'] using hs
    rcases new_or K hK with rfl | rfl | hK <;> rcases new_or H hH with rfl | rfl | hH
    · exact (ne rfl).elim
    · exact lr
    · exact (away _ hH).mono_left li
    · exact lr.symm
    · exact (ne rfl).elim
    · exact (away _ hH).mono_left ri
    · exact ((away _ hK).mono_left li).symm
    · exact ((away _ hK).mono_left ri).symm
    · exact d.disjoint _ (Finset.mem_of_mem_erase hK) _ (Finset.mem_of_mem_erase hH) ne
  · ext x
    have old := Set.ext_iff.mp d.cover x
    have new := Set.ext_iff.mp parts x
    have inOld : (⋃ K ∈ d.rims, inside K) = inside J ∪ ⋃ K ∈ E, inside K := by
      ext y
      simp only [mem_iUnion,exists_prop,mem_union]
      constructor
      · rintro ⟨K,hK,hy⟩
        by_cases e : K = J
        · exact Or.inl (e ▸ hy)
        · exact Or.inr ⟨K,Finset.mem_erase.mpr ⟨e,hK⟩,hy⟩
      · rintro (hy | ⟨K,hK,hy⟩)
        · exact ⟨J,hJ,hy⟩
        · exact ⟨K,Finset.mem_of_mem_erase hK,hy⟩
    rw [inOld] at old
    have hp : x ∈ P → ∀ K ∈ E, x ∉ inside K := by
      intro xp K hK xK
      by_cases orig : x ∈ C
      · exact (inside_subset_compl ((d.cover.subset
          (mem_iUnion₂.mpr ⟨K,Finset.mem_of_mem_erase hK,xK⟩)).1)) orig
      · have xin : x ∈ inside J := jcut.sdiff_subset ⟨xp,fun ends => by
          rcases (show x = p ∨ x = q by simpa using ends) with rfl | rfl
          · exact orig a.left_mem
          · exact orig a.right_mem⟩
        exact Set.disjoint_left.mp (away K hK) xin xK
    simp only [E',Finset.mem_insert,mem_iUnion,exists_prop,mem_sdiff,mem_union] at old new ⊢
    grind
  · intro x
    change multiplicity (insert L (insert R E)) x = _
    rw [multiplicity_insert _ _ fl,multiplicity_insert _ _ freshR,multiplicity_insert _ _ fresh]
    have erase := multiplicity_erase d.rims J hJ x
    change multiplicity E x + _ = _ at erase
    have bc := d.boundary x
    have un : x ∈ A ∨ x ∈ B ↔ x ∈ J := Set.ext_iff.mp h.union_eq x
    have inter : x ∈ A ∧ x ∈ B ↔ x ∈ ({p,q} : Set Plane) := Set.ext_iff.mp h.inter_eq x
    have pJ : x ∈ P ∧ x ∈ J ↔ x ∈ ({p,q} : Set Plane) := Set.ext_iff.mp jcut.inter_eq x
    have pC : x ∈ P ∧ x ∈ C ↔ x ∈ ({p,q} : Set Plane) := Set.ext_iff.mp a.inter_eq x
    have delta : @ite ℕ (x ∈ R) (Classical.propDecidable _) 1 0 +
        @ite ℕ (x ∈ L) (Classical.propDecidable _) 1 0 =
        (if x ∈ J then 1 else 0) + (if x ∈ C then 1 else 2) * (if x ∈ P then 1 else 0) := by
      clear * - un inter pJ pC
      simp only [R,L,mem_union]
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> by_cases hp : x ∈ P <;>
        by_cases hc : x ∈ C <;> by_cases hj : x ∈ J <;> simp_all
    rw [Nat.add_assoc,delta,← Nat.add_assoc,erase,bc,Nat.mul_add,Nat.add_assoc]
  · intro poly K hK
    obtain ⟨pA,pB⟩ := polygonal_cut_pair jcut.curve (d.polygonal poly J hJ) h
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact pA.union jcut.polygonal ⟨p,h.fst.left_mem,jcut.arc.left_mem⟩
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact pB.union jcut.polygonal ⟨p,h.snd.left_mem,jcut.arc.left_mem⟩
    exact d.polygonal poly K (Finset.mem_of_mem_erase hK)

/-- Any finite disjoint family of polygonal crosscuts of a Jordan disk has one
more complementary Jordan disk than there are cuts. -/
theorem cut_jordan_disk (C : Set Plane) (jordan : IsJordanCurve C) (cuts : Finset (Set Plane))
    (proper : ∀ P ∈ cuts, ∃ p q, IsCrosscut C P p q)
    (apart : ∀ P ∈ cuts, ∀ Q ∈ cuts, P ≠ Q → Disjoint P Q) :
    Nonempty (Partition C cuts) := by
  induction cuts using Finset.induction_on with
  | empty =>
    refine ⟨⟨{C},by simp,by simpa using jordan,by simp,by simp,?_,by simp⟩⟩
    intro x
    rw [show ({C} : Finset (Set Plane)) = insert C ∅ by rfl,multiplicity_insert _ _ (by simp)]
    simp [multiplicity]
  | @insert P cuts fresh ih =>
    obtain ⟨d⟩ := ih (fun Q h => proper Q (Finset.mem_insert_of_mem h))
      (fun Q h R hr => apart Q (Finset.mem_insert_of_mem h) R (Finset.mem_insert_of_mem hr))
    obtain ⟨p,q,a⟩ := proper P (Finset.mem_insert_self ..)
    exact split d a fresh (fun Q hQ => apart P (Finset.mem_insert_self ..) Q
      (Finset.mem_insert_of_mem hQ) (fun eq => fresh (eq ▸ hQ)))

open Filter Topology

/-- Along a connected mark where the multiplicity of a finite closed cover is
constant, the same members of the cover contain the entire mark. -/
theorem fixed_incident_sets {X : Type*} [TopologicalSpace X] {F : Finset (Set X)}
    (closed : ∀ J ∈ F, IsClosed J) {S : Set X} (cs : IsConnected S) {k : ℕ}
    (cnt : ∀ x ∈ S, (F.filter (x ∈ ·)).card = k) :
    ∃ A : Finset (Set X), A.card = k ∧ A ⊆ F ∧
      (∀ x ∈ S, F.filter (x ∈ ·) = A) ∧ ∀ J ∈ A, closure S ⊆ J := by
  let which (x : S) := F.filter (x.val ∈ ·)
  have lc : IsLocallyConstant which := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have exclude : ∀ᶠ y : S in 𝓝 x, ∀ J ∈ F, x.val ∉ J → y.val ∉ J := by
      rw [Filter.eventually_all_finset]
      intro J hJ
      by_cases inJ : x.val ∈ J
      · exact Filter.Eventually.of_forall fun y hn => (hn inJ).elim
      · have ev := (((closed J hJ).preimage continuous_subtype_val).isOpen_compl).mem_nhds inJ
        exact Filter.mem_of_superset ev fun _ hy _ => hy
    filter_upwards [exclude] with y exc
    apply Finset.eq_of_subset_of_card_le
    · intro J hJ
      obtain ⟨hF,yJ⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_filter.mpr ⟨hF,by_contra (fun nh => exc J hF nh yJ)⟩
    · exact (cnt _ x.property).trans (cnt _ y.property).symm |>.le
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp cs.isPreconnected
  obtain ⟨z,hz⟩ := cs.nonempty
  let A := which ⟨z,hz⟩
  have same (x : X) (hx : x ∈ S) : F.filter (x ∈ ·) = A :=
    lc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨z,hz⟩
  refine ⟨A,cnt z hz,Finset.filter_subset ..,same,fun J hJ => ?_⟩
  have mem := Finset.mem_filter.mp (show J ∈ F.filter (z ∈ ·) from hJ)
  apply closure_minimal _ (closed J mem.1)
  intro x hx
  have hh : J ∈ F.filter (x ∈ ·) := (same x hx).symm ▸ hJ
  exact (Finset.mem_filter.mp hh).2

/-- Every open seam interval disjoint from the cuts, with endpoints possibly
on cuts, has exactly one incident disk on this side. -/
theorem Partition.seam {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)
    {S : Set Plane} (conn : IsConnected S) (rim : S ⊆ C)
    (clear : ∀ P ∈ cuts, Disjoint S P) :
    ∃ J ∈ d.rims, closure S ⊆ J ∧ ∀ x ∈ S, d.rims.filter (x ∈ ·) = {J} := by
  have cnt (x : Plane) (hx : x ∈ S) : multiplicity d.rims x = 1 := by
    have dis : multiplicity cuts x = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.filter_eq_empty_iff.mpr fun P hp => Set.disjoint_left.mp (clear P hp) hx
    simp [d.boundary,rim hx,dis]
  obtain ⟨A,ca,sub,eq,cl⟩ := fixed_incident_sets (fun J hJ => (d.jordan J hJ).isClosed) conn cnt
  obtain ⟨J,rfl⟩ := Finset.card_eq_one.mp ca
  exact ⟨J,sub (Finset.mem_singleton_self _),cl _ (Finset.mem_singleton_self _),eq⟩

/-- Each proper crosscut is on exactly two disk rims, and both rims contain
the entire crosscut, including its endpoints. -/
theorem Partition.cut_sides {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)
    {P : Set Plane} {p q : Plane} (a : IsCrosscut C P p q) (hP : P ∈ cuts)
    (clear : ∀ Q ∈ cuts, Q ≠ P → Disjoint P Q) :
    ∃ L ∈ d.rims, ∃ R ∈ d.rims, L ≠ R ∧ P ⊆ L ∧ P ⊆ R ∧
      ∀ x ∈ P \ {p,q}, d.rims.filter (x ∈ ·) = {L,R} := by
  have cnt (x : Plane) (hx : x ∈ P \ {p,q}) : multiplicity d.rims x = 2 := by
    have only : cuts.filter (x ∈ ·) = {P} := by
      ext Q
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h => by_contra (fun ne => Set.disjoint_left.mp (clear Q h.1 ne) hx.1 h.2),
        fun e => e ▸ ⟨hP,hx.1⟩⟩
    have off : x ∉ C := inside_subset_compl (a.sdiff_subset hx)
    rw [d.boundary]
    simp [off,multiplicity,only]
  obtain ⟨A,ca,sub,eq,cl⟩ := fixed_incident_sets (fun J hJ => (d.jordan J hJ).isClosed)
    a.arc.isConnected_diff cnt
  obtain ⟨L,R,ne,rfl⟩ := Finset.card_eq_two.mp ca
  rw [a.arc.closure_diff] at cl
  exact ⟨L,sub (by simp),R,sub (by simp),ne,cl _ (by simp),cl _ (by simp),eq⟩

end JordanPieces
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube
